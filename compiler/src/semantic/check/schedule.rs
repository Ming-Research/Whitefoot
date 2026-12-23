//! The schedule of one inventory's entailment analyses: receipts, renamed
//! symbolic summaries, and concurrent analysis of independent postcondition
//! components, level by level [FN-9, MOD-8].

use std::collections::HashMap;

use super::generics::{RenamingClass, summary_entailment, symbolic_renaming_class};
use super::{CheckStop, CheckedFunctionInventory, Checker};
use crate::semantic::SemanticCompilerFailure;
use crate::semantic::analysis_form::{AnalysisInputs, Declared, SourceNames, check_form};
use crate::semantic::entailment::{
    ComponentPostconditions, EntailmentCallee, EntailmentContext, PostconditionSchedule,
    VerifiedPostconditionSummary, analyze_function, analyze_function_candidate,
    postcondition_schedule,
};
use crate::semantic::tree::TreeView;
use crate::{DeclarationClass, DeclarationId, DeclarationRole, Production};

impl Checker<'_, '_> {
    /// Opens the new checker's permission group of this inventory where a
    /// compiler test records: its callee rows, types and each function's
    /// boundary.
    #[cfg(test)]
    fn open_permission_group(&self, functions: &[CheckedFunctionInventory], callees: &[EntailmentCallee]) {
        use super::super::kernel::permission::{Boundary, recording};
        if !recording::active() {
            return;
        }
        let boundaries = functions
            .iter()
            .map(|checked| Boundary {
                one_word: self.types.one_word_boundary(checked.function.id).unwrap_or(true),
            })
            .collect();
        recording::open_group(
            callees,
            super::super::kernel::state::Types {
                nominals: &self.types.nominals,
                elements: &self.types.elements,
                derived_consts: &self.types.derived_consts,
                constants: &self.types.checked_constants,
            },
            boundaries,
        );
    }

    /// Analyzes every function of the inventory, or only those `analyzed`
    /// marks. A caller that restricts the set must include every component
    /// that can publish a postcondition summary an analyzed body reads.
    ///
    /// Symbolic validation passes `judged`, the canonical instances whose own
    /// analysis is judged. Every other symbolic instance is analyzed only for
    /// the summaries its callers read, so one that renames an instance of the
    /// same declaration already analyzed in an earlier component takes that
    /// analysis's summary instead of analyzing the same body again [FN-2].
    pub(super) fn analyze_function_inventory(
        &mut self,
        functions: &mut [CheckedFunctionInventory],
        callees: &[EntailmentCallee],
        optimistic_batch: bool,
        analyzed: Option<&[bool]>,
        allow_receipts: bool,
        judged: Option<&[bool]>,
    ) -> Result<PostconditionSchedule, CheckStop> {
        #[cfg(test)]
        self.open_permission_group(functions, callees);
        let selected = |index: usize| analyzed.is_none_or(|analyzed| analyzed[index]);
        // [OP-5, FN-2] condition redundancy is a source judgment: symbolic
        // validation judges each canonical generic body under its written
        // bounds, and the concrete inventory judges every function that is
        // not an instance of a generic body, whose concrete arguments may
        // decide a test the body needs for others.
        let judge_conditions = match judged {
            Some(judged) => judged.to_vec(),
            None => functions
                .iter()
                .map(|checked| !self.types.is_generic_instance(&checked.function))
                .collect::<Vec<_>>(),
        };
        let const_parameter_types: HashMap<_, _> = self.types.const_generic_types().collect();
        let type_spellings = self.types.diagnostic_constant_type_spellings();
        let copy_type_parameters = self.types.copy_type_parameters();
        #[cfg(test)]
        let cancel_state = if records_states() { standard_cancel_state(self.types) } else { None };
        let draft = self.types.declarations.rule_set() == crate::RuleSet::Draft;
        let supplied_definitions = if draft || records_states() {
            self.types
                .signatures
                .iter()
                .map(|signature| self.types.supplied_definition(signature))
                .collect::<Result<Vec<_>, _>>()?
        } else {
            Vec::new()
        };
        let renaming_classes = (0..functions.len())
            .map(|index| {
                judged
                    .filter(|judged| !judged[index])
                    .and_then(|_| self.types.signatures.get(index))
                    .and_then(|signature| {
                        symbolic_renaming_class(signature, &const_parameter_types)
                    })
            })
            .collect::<Vec<_>>();
        let mut renamed_analyses: HashMap<RenamingClass, (usize, usize)> = HashMap::new();
        // Every contract the inventory's calls read was formed before its
        // first analysis: the signatures' in their own pass, the bodies' in
        // their checks.
        let contracts = self
            .types
            .contracts
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone();
        self.analysis.renamed_summaries = vec![false; functions.len()];
        let contract_queries = self.analysis.contract_queries.clone();
        // [MOD-8] the concrete inventory's analyses may stand on receipts;
        // the symbolic validation of generic templates always runs afresh.
        let receipts = self
            .receipts
            .filter(|_| allow_receipts && self.reject_entailment);
        let items = receipts
            .map(|_| self.types.declarations.receipt_items())
            .transpose()?;
        if receipts.is_some() {
            self.analysis.reused_analyses = vec![false; functions.len()];
        }
        // ENT is the single acceptance-bearing proof path for ordinary
        // obligations, call requirements, invariants and postconditions.
        let mut schedule =
            postcondition_schedule(functions.iter().map(|checked| &checked.function))
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if schedule.components.is_empty() {
            // Without postconditions no analysis reads another's, so every
            // function is analyzed concurrently.
            let mut fresh = Vec::new();
            let mut copies = Vec::new();
            for index in 0..functions.len() {
                if !selected(index) {
                    continue;
                }
                if let Some(source) = functions[index].function.summary_source {
                    copies.push((index, source.0 as usize));
                    continue;
                }
                if let (Some(store), Some(items)) = (receipts, &items)
                    && let Some(entailment) = self.recorded_analysis(
                        store,
                        items,
                        functions,
                        index,
                        callees,
                        &[],
                        &const_parameter_types,
                    )
                {
                    functions[index].function.entailment = entailment;
                    self.types.keep_draft_run(functions[index].function.id, None);
                    continue;
                }
                fresh.push(index);
            }
            let analyses = {
                let types = &self.types;
                let functions = &*functions;
                let names = CheckerNames::new(types, functions, &supplied_definitions);
                let node = |path: &crate::NodePath| names.node(path);
                #[cfg(test)]
                let location = |path: &crate::NodePath| names.tree.source_line(path).ok();
                let own = |id: crate::semantic::model::FunctionId| names.own(id);
                let module_values =
                    |id: crate::semantic::model::FunctionId| names.module_values(id);
                let result_names = |id: crate::semantic::model::FunctionId| names.result_names(id);
                let function = |id: crate::semantic::model::FunctionId| names.function(id);
                let module = |id: crate::ModuleId| names.module(id);
                let supplied = |id: crate::semantic::model::FunctionId| names.supplied(id);
                let judged_at_template = |id: crate::semantic::model::FunctionId| {
                    !judge_conditions.get(id.0 as usize).copied().unwrap_or(true)
                };
                let inputs = AnalysisInputs {
                    callees,
                    contracts: &contracts,
                    rule_set: types.declarations.rule_set(),
                    constants: &types.checked_constants,
                    #[cfg(test)]
                    cancel_state,
                    nominals: &types.nominals,
                    elements: &types.elements,
                    derived_consts: &types.derived_consts,
                    names: SourceNames {
                        node: &node,
                        #[cfg(test)]
                        location: &location,
                        declared: &own,
                        module_values: &module_values,
                        result_names: &result_names,
                        function: &function,
                        module: &module,
                        supplied: &supplied,
                        judged_at_template: &judged_at_template,
                    },
                };
                crate::in_parallel(&fresh, |index| {
                    let checked = &functions[*index];
                    let draft = check_form(&checked.function, &inputs)?;
                    let context = EntailmentContext {
                        source_spellings: &types.source_spellings,
                        postcondition_clauses: &types.postcondition_clauses,
                        postcondition_sources: &types.postcondition_sources,
                        type_spellings: &type_spellings,
                        captured_places: &types.captured_places,
                        judge_conditions: judge_conditions[*index],
                        declarations: types.declarations.resolved.declarations(),
                        callees,
                        constants: &types.checked_constants,
                        constant_ids: &types.constants,
                        const_parameter_types: &const_parameter_types,
                        copy_type_parameters: &copy_type_parameters,
                        nominals: &types.nominals,
                        elements: &types.elements,
                        contract_queries: &contract_queries,
                        verified_postconditions: &[],
                        verified_postcondition_proofs: &[],
                        component_postconditions: &[],
                        binding_names: &checked.binding_names,
                    };
                    Ok::<_, SemanticCompilerFailure>((
                        if optimistic_batch {
                            analyze_function_candidate(&checked.function, &context)
                        } else {
                            analyze_function(&checked.function, &context)
                        },
                        draft,
                    ))
                })
            };
            for (index, analysis) in fresh.into_iter().zip(analyses) {
                let (entailment, draft) = analysis?;
                functions[index].function.entailment = entailment;
                self.types.keep_draft_run(functions[index].function.id, draft);
            }
            for (index, source) in copies {
                functions[index].function.entailment =
                    summary_entailment(&functions[source].function.entailment);
                self.analysis.renamed_summaries[index] = true;
                self.types
                    .copy_draft_run(functions[index].function.id, functions[source].function.id);
            }
        } else {
            // A component reads only its callees' summaries, and its callees
            // are in earlier components, so the components of one level, all
            // of whose callees are in lower levels, are analyzed concurrently;
            // each level then publishes in component order. Functions of one
            // component read immutable induction hypotheses for each other.
            let mut levels = vec![0_usize; schedule.components.len()];
            for position in 0..schedule.components.len() {
                levels[position] = schedule.components[position]
                    .outgoing
                    .iter()
                    .map(|callee| levels[*callee as usize] + 1)
                    .max()
                    .unwrap_or(0);
            }
            let level_count = levels.iter().max().map_or(0, |deepest| deepest + 1);
            let mut by_level = vec![Vec::new(); level_count];
            for (position, level) in levels.iter().enumerate() {
                // Callee closure keeps components whole: skipping one skips
                // both its analysis and the summaries no analyzed body reads.
                if schedule.components[position]
                    .functions
                    .iter()
                    .any(|function| selected(function.0 as usize))
                {
                    by_level[*level].push(position);
                }
            }
            for (level, positions) in by_level.iter().enumerate() {
                let verified_postconditions = functions
                    .iter()
                    .map(|checked| {
                        checked
                            .function
                            .entailment
                            .postconditions
                            .iter()
                            .filter(|proof| {
                                selected(checked.function.id.0 as usize) && proof.summary.is_some()
                            })
                            .filter_map(|proof| {
                                checked
                                    .function
                                    .postconditions
                                    .get(proof.relation_ordinal as usize)
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                let verified_postcondition_proofs = functions
                    .iter()
                    .map(|checked| {
                        checked
                            .function
                            .entailment
                            .postconditions
                            .iter()
                            .filter(|proof| {
                                selected(checked.function.id.0 as usize) && proof.summary.is_some()
                            })
                            .collect::<Vec<_>>()
                    })
                    .collect::<Vec<_>>();
                // [DIAG-2] a call to a member of the caller's own component
                // receives all of that member's postconditions as induction
                // hypotheses, named by the summary identities it publishes
                // once every selected exit of every member has proved them.
                let mut at_level = vec![false; schedule.components.len()];
                for position in positions {
                    at_level[*position] = true;
                }
                let component_postconditions = functions
                    .iter()
                    .map(|checked| {
                        let index = checked.function.id.0 as usize;
                        let component = schedule
                            .function_components
                            .get(index)
                            .copied()
                            .unwrap_or(u32::MAX);
                        let verifying = selected(index)
                            && at_level.get(component as usize).copied().unwrap_or(false);
                        let hypotheses = checked
                            .function
                            .postconditions
                            .iter()
                            .enumerate()
                            .filter(|_| verifying)
                            .filter_map(|(ordinal, postcondition)| {
                                Some((
                                    postcondition,
                                    VerifiedPostconditionSummary {
                                        function: checked.function.id,
                                        block: postcondition.selector.block.clone(),
                                        relation_ordinal: u32::try_from(ordinal).ok()?,
                                        component,
                                    },
                                ))
                            })
                            .collect();
                        ComponentPostconditions {
                            component,
                            hypotheses,
                        }
                    })
                    .collect::<Vec<_>>();
                // A receipt's key names every postcondition its analysis may
                // read, the induction hypotheses included [MOD-8].
                let receipt_published = receipts.map(|_| {
                    verified_postconditions
                        .iter()
                        .zip(&component_postconditions)
                        .map(|(verified, component)| {
                            verified
                                .iter()
                                .copied()
                                .chain(
                                    component
                                        .hypotheses
                                        .iter()
                                        .map(|(postcondition, _)| *postcondition),
                                )
                                .collect::<Vec<_>>()
                        })
                        .collect::<Vec<_>>()
                });
                let mut settled = Vec::new();
                let mut fresh = Vec::new();
                // Instances of a renaming class first met at this level: the
                // first is analyzed, and the others take its summary after it.
                let mut copies = Vec::new();
                let mut level_representatives = HashMap::new();
                for position in positions {
                    for function in &schedule.components[*position].functions {
                        let function_index = function.0 as usize;
                        functions
                            .get(function_index)
                            .filter(|checked| checked.function.id == *function)
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                        // [FN-2] the schedule's edge puts the canonical
                        // instance in an earlier level or in this component.
                        if let Some(source) = functions[function_index].function.summary_source {
                            let source = source.0 as usize;
                            if schedule.function_components.get(source)
                                == schedule.function_components.get(function_index)
                            {
                                copies.push((function_index, source));
                            } else {
                                settled.push((
                                    function_index,
                                    summary_entailment(&functions[source].function.entailment),
                                    Some(source),
                                ));
                            }
                            continue;
                        }
                        let recorded = match (receipts, &items) {
                            (Some(store), Some(items)) => self.recorded_analysis(
                                store,
                                items,
                                functions,
                                function_index,
                                callees,
                                receipt_published.as_ref().unwrap_or(&verified_postconditions),
                                &const_parameter_types,
                            ),
                            _ => None,
                        };
                        if let Some(entailment) = recorded {
                            settled.push((function_index, entailment, None));
                            continue;
                        }
                        let renamed = renaming_classes[function_index]
                            .as_ref()
                            .and_then(|class| renamed_analyses.get(class))
                            .filter(|(represented, _)| *represented < level)
                            .map(|(_, representative)| {
                                (
                                    summary_entailment(&functions[*representative].function.entailment),
                                    *representative,
                                )
                            });
                        match (renamed, renaming_classes[function_index].as_ref()) {
                            (Some((entailment, representative)), _) => {
                                settled.push((function_index, entailment, Some(representative)));
                            }
                            (None, Some(class)) => match level_representatives.get(class) {
                                Some(representative) => {
                                    copies.push((function_index, *representative));
                                }
                                None => {
                                    level_representatives.insert(class.clone(), function_index);
                                    fresh.push(function_index);
                                }
                            },
                            (None, None) => fresh.push(function_index),
                        }
                    }
                }
                let analyses = {
                    let types = &self.types;
                    let functions = &*functions;
                    let names = CheckerNames::new(types, functions, &supplied_definitions);
                    let node = |path: &crate::NodePath| names.node(path);
                    #[cfg(test)]
                    let location = |path: &crate::NodePath| names.tree.source_line(path).ok();
                    let own = |id: crate::semantic::model::FunctionId| names.own(id);
                    let module_values =
                        |id: crate::semantic::model::FunctionId| names.module_values(id);
                    let result_names =
                        |id: crate::semantic::model::FunctionId| names.result_names(id);
                    let function = |id: crate::semantic::model::FunctionId| names.function(id);
                    let module = |id: crate::ModuleId| names.module(id);
                    let supplied = |id: crate::semantic::model::FunctionId| names.supplied(id);
                    let judged_at_template = |id: crate::semantic::model::FunctionId| {
                        !judge_conditions.get(id.0 as usize).copied().unwrap_or(true)
                    };
                    let inputs = AnalysisInputs {
                        callees,
                        contracts: &contracts,
                        rule_set: types.declarations.rule_set(),
                        constants: &types.checked_constants,
                        #[cfg(test)]
                        cancel_state,
                        nominals: &types.nominals,
                        elements: &types.elements,
                        derived_consts: &types.derived_consts,
                        names: SourceNames {
                            node: &node,
                            #[cfg(test)]
                            location: &location,
                            declared: &own,
                            module_values: &module_values,
                            result_names: &result_names,
                            function: &function,
                            module: &module,
                            supplied: &supplied,
                            judged_at_template: &judged_at_template,
                        },
                    };
                    crate::in_parallel(&fresh, |index| {
                        let checked = &functions[*index];
                        let draft = check_form(&checked.function, &inputs)?;
                        let context = EntailmentContext {
                            source_spellings: &types.source_spellings,
                            postcondition_clauses: &types.postcondition_clauses,
                            postcondition_sources: &types.postcondition_sources,
                            type_spellings: &type_spellings,
                            captured_places: &types.captured_places,
                            judge_conditions: judge_conditions[*index],
                            declarations: types.declarations.resolved.declarations(),
                            callees,
                            constants: &types.checked_constants,
                            constant_ids: &types.constants,
                            const_parameter_types: &const_parameter_types,
                            copy_type_parameters: &copy_type_parameters,
                            nominals: &types.nominals,
                            elements: &types.elements,
                            contract_queries: &contract_queries,
                            verified_postconditions: &verified_postconditions,
                            verified_postcondition_proofs: &verified_postcondition_proofs,
                            component_postconditions: &component_postconditions,
                            binding_names: &checked.binding_names,
                        };
                        Ok::<_, SemanticCompilerFailure>((
                            analyze_function_candidate(&checked.function, &context),
                            draft,
                        ))
                    })
                };
                drop(receipt_published);
                drop(component_postconditions);
                drop(verified_postconditions);
                drop(verified_postcondition_proofs);
                for (function_index, entailment, source) in settled {
                    functions[function_index].function.entailment = entailment;
                    self.analysis.renamed_summaries[function_index] = source.is_some();
                    let id = functions[function_index].function.id;
                    match source {
                        Some(source) => self.types.copy_draft_run(id, functions[source].function.id),
                        None => self.types.keep_draft_run(id, None),
                    }
                }
                for (function_index, analysis) in fresh.into_iter().zip(analyses) {
                    let (entailment, draft) = analysis?;
                    functions[function_index].function.entailment = entailment;
                    self.types.keep_draft_run(functions[function_index].function.id, draft);
                    if let Some(class) = renaming_classes[function_index].clone() {
                        renamed_analyses
                            .entry(class)
                            .or_insert((level, function_index));
                    }
                }
                for (function_index, representative) in copies {
                    functions[function_index].function.entailment =
                        summary_entailment(&functions[representative].function.entailment);
                    self.analysis.renamed_summaries[function_index] = true;
                    self.types.copy_draft_run(
                        functions[function_index].function.id,
                        functions[representative].function.id,
                    );
                }
                for position in positions {
                    let component = &mut schedule.components[*position];
                    let publish = component.functions.iter().all(|function| {
                        let checked = &functions[function.0 as usize].function;
                        checked
                            .entailment
                            .loop_invariants
                            .iter()
                            .all(|invariant| invariant.proof.discharged())
                            && (matches!(
                                checked.entailment.body_disposition,
                                crate::semantic::model::CheckedBodyDisposition::Uninhabited { .. }
                            ) || checked.postconditions.is_empty()
                                || (checked.entailment.postconditions.len()
                                    == checked.postconditions.len()
                                    && checked
                                        .entailment
                                        .postconditions
                                        .iter()
                                        .all(|proof| proof.aggregate.discharged)))
                    });
                    if publish {
                        for function in &component.functions {
                            let checked = &mut functions[function.0 as usize].function;
                            if matches!(
                                checked.entailment.body_disposition,
                                crate::semantic::model::CheckedBodyDisposition::Uninhabited { .. }
                            ) {
                                continue;
                            }
                            for proof in &mut checked.entailment.postconditions {
                                let summary = VerifiedPostconditionSummary {
                                    function: *function,
                                    block: proof.block.clone(),
                                    relation_ordinal: proof.relation_ordinal,
                                    component: component.ordinal,
                                };
                                proof.summary = Some(summary.clone());
                                component.summaries.push(summary);
                            }
                        }
                    }
                }
            }
        }
        Ok(schedule)
    }

    /// The functions whose bodies symbolic validation must analyze: the
    /// components of the canonical instances, and every component that can
    /// publish a postcondition summary an analyzed body reads, by the same
    /// call graph the postcondition schedule is built from.
    ///
    /// A component publishes entailment summaries only for its functions'
    /// ordinary postconditions [FN-9], so a callee component without one
    /// contributes nothing to its callers' entailment analyses and is left out
    /// with everything only it reaches. Components
    /// are taken whole: the schedule analyzes every member of a component it
    /// selects, and a member's own callees decide whether its component
    /// publishes, so each member's summary-publishing callees are followed.
    pub(super) fn generic_validation_scope(
        functions: &[CheckedFunctionInventory],
        canonical: &[(usize, DeclarationId)],
    ) -> Result<Vec<bool>, CheckStop> {
        let mut analyzed = vec![false; functions.len()];
        let schedule = postcondition_schedule(functions.iter().map(|checked| &checked.function))
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if schedule.components.is_empty() {
            // Without postconditions no analysis reads another's.
            for (index, _) in canonical {
                *analyzed
                    .get_mut(*index)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)? = true;
            }
            return Ok(analyzed);
        }
        // This is entailment-analysis reachability: range clauses are read
        // directly by the separate range walk, not through these summaries.
        let publishes = schedule
            .components
            .iter()
            .map(|component| {
                component.functions.iter().any(|function| {
                    !functions[function.0 as usize]
                        .function
                        .postconditions
                        .is_empty()
                })
            })
            .collect::<Vec<_>>();
        let mut needed = vec![false; schedule.components.len()];
        let mut pending = canonical
            .iter()
            .map(|(index, _)| {
                schedule
                    .function_components
                    .get(*index)
                    .map(|component| *component as usize)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)
            })
            .collect::<Result<Vec<_>, _>>()?;
        while let Some(component) = pending.pop() {
            if std::mem::replace(&mut needed[component], true) {
                continue;
            }
            pending.extend(
                schedule.components[component]
                    .outgoing
                    .iter()
                    .map(|callee| *callee as usize)
                    .filter(|callee| publishes[*callee]),
            );
        }
        for (component, needed) in schedule.components.iter().zip(needed) {
            if needed {
                for function in &component.functions {
                    analyzed[function.0 as usize] = true;
                }
            }
        }
        Ok(analyzed)
    }
}

/// Whether a compiler test records the new checker's states on this thread,
/// whose fact sources read which definitions the build supplies, as they do
/// under the draft's rules.
#[cfg(test)]
fn records_states() -> bool {
    super::super::kernel::state::recording::current().is_some()
}

/// Resolves the cancellation state declaration in the standard time module
/// for the wait restoration experiments.
#[cfg(test)]
fn standard_cancel_state(types: &super::TypeContext<'_>) -> Option<crate::semantic::model::CheckedType> {
    use crate::semantic::model::CheckedType;
    let bundle = types.declarations.resolved.syntax().classified_bundle().source_bundle();
    types.nominals.iter().filter(|nominal| nominal.name == "CancelState").find_map(|nominal| {
        let module = bundle.module(types.nominal_module(nominal.id)?)?;
        (module.package() == crate::Package::Standard && module.path() == ["time"])
            .then_some(CheckedType::Nominal(nominal.id))
    })
}

/// Never outside the compiler's own tests.
#[cfg(not(test))]
const fn records_states() -> bool {
    false
}

/// The source text of a node, a function's name and a module's source, which
/// the new checker's keys and payloads a compiler test forms name them by.
struct CheckerNames<'t> {
    tree: &'t TreeView<'t>,
    bundle: &'t crate::source::SourceBundle,
    functions: &'t [CheckedFunctionInventory],
    /// Whether the build supplies each function instance's definition, by
    /// its id, under the draft's rules or where a test records states, and
    /// empty elsewhere; read before the analyses because the declaration
    /// inventory is not shared between the threads they run on.
    supplied: &'t [bool],
    /// The node and the file of each record that declares a function
    /// instance, by its id: its definition and, where an interface declares it
    /// too, that declaration [MOD-7].
    declared: Vec<Vec<(crate::NodePath, crate::SourceId)>>,
    /// What the declarations of each function instance declare, by its id.
    own: Vec<Declared>,
    /// The names each function instance's results give a value, by its id:
    /// each result's name and each route's binder [FN-9].
    result_names: Vec<Vec<String>>,
    /// The top-level values of each module [TYPE-6]: a named constant, seen
    /// by its whole module, and an alias of a constant or a module, seen by
    /// the one file named here [MOD-4].
    module_values: Vec<(crate::ModuleId, Option<crate::SourceId>, String)>,
}

impl<'t> CheckerNames<'t> {
    fn new(
        types: &'t super::TypeContext<'_>,
        functions: &'t [CheckedFunctionInventory],
        supplied: &'t [bool],
    ) -> Self {
        // Each function's declarations: its definition and, where an
        // interface declares it too, that one [MOD-7].
        let resolved = &types.declarations.resolved;
        let interfaces = resolved
            .interface_functions()
            .iter()
            .filter_map(|function| Some((function.definition()?, function.declaration())))
            .collect::<HashMap<_, _>>();
        let declared = functions
            .iter()
            .map(|checked| {
                let definition = checked.function.declaration;
                [Some(definition), interfaces.get(&definition).copied()]
                    .into_iter()
                    .flatten()
                    .filter_map(|id| resolved.declaration(id))
                    .map(|record| {
                        let origin = record.origin();
                        (origin.node().clone(), origin.coordinate().source())
                    })
                    .collect()
            })
            .collect::<Vec<Vec<_>>>();
        // What each function item declares, from one pass over the
        // resolver's records.
        let mut items: HashMap<&[u32], Declared> = declared
            .iter()
            .flatten()
            .map(|(node, _)| (node.components(), Declared::default()))
            .collect();
        let longest = items.keys().map(|path| path.len()).max().unwrap_or(0);
        for record in resolved.declarations() {
            let node = record.origin().node();
            let invariant = match record.role() {
                DeclarationRole::Invariant | DeclarationRole::RangeFact => true,
                DeclarationRole::ConstGeneric => false,
                // A `let` of the body is not visible in the contract.
                DeclarationRole::Let
                    if types.declarations.tree.node_with_path(node).is_some_and(|node| {
                        matches!(
                            types.declarations.tree.production(node),
                            Ok(Production::ContractDefine)
                        )
                    }) =>
                {
                    false
                }
                _ => continue,
            };
            let path = node.components();
            let item = (1..=path.len().min(longest)).find(|end| items.contains_key(&path[..*end]));
            if let Some(found) = item.and_then(|end| items.get_mut(&path[..end])) {
                let names = if invariant {
                    &mut found.invariants
                } else {
                    &mut found.values
                };
                names.push(record.spelling().to_owned());
            }
        }
        let own = declared
            .iter()
            .map(|declarations| {
                let mut own = Declared::default();
                for (node, _) in declarations {
                    if let Some(found) = items.get(node.components()) {
                        own.values.extend_from_slice(&found.values);
                        own.invariants.extend_from_slice(&found.invariants);
                    }
                }
                own
            })
            .collect();
        // [FN-9] the binders of each declaration's routes.
        let mut routes: HashMap<&crate::NodePath, Vec<&str>> = HashMap::new();
        for clause in resolved.postconditions() {
            let binders = clause.fields.iter();
            routes
                .entry(&clause.function)
                .or_default()
                .extend(binders.map(|field| field.candidate.spelling.as_str()));
        }
        Self {
            tree: &types.declarations.tree,
            bundle: types
                .declarations
                .resolved
                .syntax()
                .classified_bundle()
                .source_bundle(),
            functions,
            supplied,
            result_names: functions
                .iter()
                .zip(&declared)
                .map(|(checked, declarations)| {
                    let resolved = &types.declarations.resolved;
                    let tree = &types.declarations.tree;
                    let Some(record) = resolved.declaration(checked.function.declaration) else {
                        return Vec::new();
                    };
                    let function = record.origin().node();
                    let results = tree
                        .node_with_path(function)
                        .and_then(|node| tree.children_with(node, Production::ResultBinding).ok())
                        .unwrap_or_default();
                    let results = results.into_iter().filter_map(|binding| {
                        let written = tree.source_spelling(binding).ok()?;
                        written
                            .split_once(':')
                            .map(|(name, _)| name.trim().to_owned())
                    });
                    let routes = declarations
                        .iter()
                        .filter_map(|(node, _)| routes.get(node))
                        .flatten()
                        .map(|binder| (*binder).to_owned());
                    results.chain(routes).collect()
                })
                .collect(),
            own,
            declared,
            module_values: types
                .declarations
                .resolved
                .declarations()
                .iter()
                // An alias takes its target's classes, so this leaves out an
                // alias of a function, which is no value.
                .filter(|record| {
                    let value = |class: &DeclarationClass| {
                        matches!(
                            class,
                            DeclarationClass::NamedConst | DeclarationClass::Module
                        )
                    };
                    record.classes().iter().any(value)
                        && record
                            .spelling()
                            .starts_with(|first: char| first.is_ascii_lowercase())
                })
                .filter_map(|record| {
                    let alias = record.role() == DeclarationRole::Alias;
                    let file = alias.then(|| record.origin().coordinate().source());
                    Some((record.module()?, file, record.spelling().to_owned()))
                })
                .collect(),
        }
    }

    fn node(&self, path: &crate::NodePath) -> Option<String> {
        self.tree.source_spelling(self.tree.node_with_path(path)?).ok()
    }

    fn result_names(&self, function: crate::semantic::model::FunctionId) -> Vec<String> {
        self.result_names
            .get(function.0 as usize)
            .cloned()
            .unwrap_or_default()
    }

    fn module_values(&self, function: crate::semantic::model::FunctionId) -> Vec<String> {
        let Some(module) = self
            .functions
            .get(function.0 as usize)
            .map(|checked| checked.function.module)
        else {
            return Vec::new();
        };
        let own = self
            .declared
            .get(function.0 as usize)
            .map_or(&[][..], Vec::as_slice);
        let seen = self.module_values.iter().filter(|(owner, file, _)| {
            *owner == module
                && file.is_none_or(|file| own.iter().any(|&(_, record)| record == file))
        });
        seen.map(|(_, _, name)| name.clone()).collect()
    }

    fn own(&self, function: crate::semantic::model::FunctionId) -> Declared {
        self.own
            .get(function.0 as usize)
            .cloned()
            .unwrap_or_default()
    }

    fn function(&self, function: crate::semantic::model::FunctionId) -> Option<String> {
        self.functions
            .get(function.0 as usize)
            .map(|checked| checked.function.name.clone())
    }

    fn module(&self, module: crate::ModuleId) -> Option<String> {
        let record = self.bundle.module(module)?;
        Some(format!("{}{}", record.record_prefix(), record.path().join("/")))
    }

    /// Whether the build supplies the definition of `function` [SCOPE-3].
    fn supplied(&self, function: crate::semantic::model::FunctionId) -> bool {
        self.supplied.get(function.0 as usize).copied().unwrap_or(false)
    }
}
