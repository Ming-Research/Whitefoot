//! The postconditions a function writes [REL-3]: which result, and which
//! variant's fields, each clause's route binds, and the names it gives them.

use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{
    BuiltinPreludeId, PostconditionCandidateRecord, PostconditionResolutionRecord,
    PostconditionSelectorClass, Production, ResolvedTarget, SemanticCompilerFailure, SemanticIssue,
    SemanticIssueKind, SemanticLocation, SemanticRule, SourceOrigin,
};

use super::super::model::{CheckedMode, CheckedNominalKind, CheckedType, FunctionId};
use super::super::postcondition::{CheckedPostconditionSelector, PayloadRoute};
use super::generics::GenericArgument;
use super::{
    CheckContext, CheckStop, Checker, DeclarationInventory, FunctionSignature, ParameterSignature,
    TypeContext,
};

/// [MSR-3] whether the referent of one declared parameter has a version at the
/// exit besides the one at entry: a reference whose declared row writes it
/// has, and a by-value parameter and a reference the row only reads have one
/// version.
pub(super) fn parameter_has_exit_state(
    function: &FunctionSignature,
    parameter: &ParameterSignature,
) -> bool {
    parameter.mode.is_reference()
        && function
            .declared_effects
            .writes
            .iter()
            .any(|path| path.root == parameter.declaration)
}

impl Checker<'_, '_> {
    /// The result ordinal and datum type one written selector spelling names
    /// in the clause being checked, when it names one.
    pub(super) fn active_result_datum<'datums>(
        check_context: &CheckContext<'datums>,
        spelling: &str,
    ) -> Option<&'datums ResultDatum> {
        check_context
            .active_result_datums
            .iter()
            .find(|datum| datum.spelling == spelling)
    }

    /// Performs the one semantic subjudgment that DIAG-1 interleaves into
    /// resolution. Its availability and judgment state are local to the
    /// preflight view; formed type and callable identities stay interned for
    /// ordinary checking, which still runs all required source judgments.
    pub(super) fn preflight_postcondition_selectors(
        &mut self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        let records = self.types.declarations.resolved.postconditions().to_vec();
        if records.is_empty() {
            return Ok(());
        }

        let prepared = self.prepare_postcondition_selector_preflight(check_context, items);
        match prepared {
            Ok(()) => {}
            // A non-REL-3 source premise that has not succeeded establishes no
            // selector instance. The ordinary checker will publish that
            // verdict unless a resolver verdict was deliberately delayed by
            // REL-3, in which case the original resolver issue wins unchanged.
            Err(
                CheckStop::Issue(_)
                | CheckStop::Unsupported(_)
                | CheckStop::PostconditionPrerequisiteUnavailable,
            ) => return Ok(()),
            Err(stop) => return Err(stop),
        }

        let eligible = self.eligible_postcondition_functions(check_context, &[])?;
        let by_function = self.types.eligible_signatures_by_function(&eligible);
        let mut admitted_records = Vec::new();
        for record in &records {
            let concrete = self.types.signatures_of(&by_function, &record.function);
            if concrete.is_empty() {
                let symbolic = match self.symbolic_postcondition_signature(check_context, record) {
                    Ok(symbolic) => symbolic,
                    Err(
                        CheckStop::Issue(_)
                        | CheckStop::Unsupported(_)
                        | CheckStop::PostconditionPrerequisiteUnavailable,
                    ) => {
                        continue;
                    }
                    Err(stop) => return Err(stop),
                };
                if let Some(signature) = symbolic {
                    let _ = self
                        .types
                        .admit_postcondition_selector(record, &signature, true)?;
                    admitted_records.push(record.clone());
                }
            } else {
                for signature in concrete {
                    let _ = self
                        .types
                        .admit_postcondition_selector(record, &signature, false)?;
                }
                admitted_records.push(record.clone());
            }
        }
        Checker::forward_delayed_postcondition_issue(&admitted_records)
    }

    fn prepare_postcondition_selector_preflight(
        &mut self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        self.types.collect_behavior_groups(check_context, items)?;
        self.types
            .reject_unbounded_expansion(check_context, items)?;
        self.declare_nominals_for_postconditions(check_context, items)?;
        self.collect_function_templates_for_postconditions(check_context, items)?;
        self.collect_concrete_function_signatures_for_postconditions(check_context)
    }

    fn forward_delayed_postcondition_issue(
        records: &[PostconditionResolutionRecord],
    ) -> Result<(), CheckStop> {
        // Inventory remains one global stage even though REL-3 delays the
        // entry-local slice. It therefore precedes every delayed entry lookup.
        if let Some(issue) = records
            .iter()
            .find_map(|record| record.entry_inventory_issue.clone())
        {
            return Err(CheckStop::Resolution(Box::new(issue)));
        }
        if let Some(issue) = records
            .iter()
            .find_map(|record| record.entry_resolution_issue.clone())
        {
            return Err(CheckStop::Resolution(Box::new(issue)));
        }
        Ok(())
    }

    fn symbolic_postcondition_signature(
        &mut self,
        check_context: &CheckContext<'_>,
        record: &PostconditionResolutionRecord,
    ) -> Result<Option<FunctionSignature>, CheckStop> {
        // The internal `FnSig` production carries both [FN-3]'s function-kind
        // parameter and a [PRE-1] declaration head. Only the first carries a
        // `FunctionParameter` declaration, so the node is asked rather than
        // assumed; a prelude record falls through to the ordinary template
        // path below, exactly as a source `fn_decl` does.
        if let Some(node) = self
            .types
            .declarations
            .tree
            .node_with_path(&record.function)
            && self.types.declarations.tree.production(node)? == Production::FnSig
            && let Some(declaration) = self
                .types
                .declarations
                .declarations_at(node, crate::DeclarationRole::FunctionParameter)?
                .first()
                .map(|declaration| declaration.id())
        {
            return self
                .symbolic_behavior_signature(check_context, declaration)
                .map(Some);
        }
        let Some(template) = self
            .types
            .function_templates
            .iter()
            .find(|template| {
                self.types
                    .declarations
                    .tree
                    .path(template.node)
                    .is_ok_and(|path| path == &record.function)
            })
            .cloned()
        else {
            return Ok(None);
        };
        if self
            .analysis
            .postcondition_declaration_unavailable(template.declaration)
        {
            return Ok(None);
        }
        if template.generic_parameters.is_empty() {
            // A failed nongeneric header establishes no selector premise.
            return Ok(None);
        }
        if !self.postcondition_function_header_dependencies_available(template.node)? {
            return Ok(None);
        }
        let substitution = Checker::symbolic_generic_substitution(&template.generic_parameters)?;
        self.ensure_nominals_in_function_signature(check_context, template.node, &substitution)?;
        self.build_function_signature(check_context, &template, substitution, FunctionId(u32::MAX))
            .map(Some)
    }

    /// Computes the exact locally meaningful instance universe. H0 may
    /// temporarily materialize a generic signature from the type/const prefix
    /// of a call whose trailing region arguments are malformed. Such a call
    /// has not completed FN-2 and therefore contributes no selector instance.
    /// The scratch and real checkers each run this helper over their own dense
    /// identities; no FunctionId, NominalId, or CheckedType crosses between
    /// them.
    ///
    /// `seeds` are instances the caller knows are checked although no
    /// nongeneric signature reaches them. Symbolic schema validation checks
    /// every generic template's own body, so the callees those bodies name —
    /// a [PRE-1] record's `ensures` among them — are part of that pass's
    /// universe and are walked from these seeds exactly as a nongeneric
    /// caller's callees are.
    fn eligible_postcondition_functions(
        &mut self,
        check_context: &CheckContext<'_>,
        seeds: &[FunctionId],
    ) -> Result<Vec<FunctionId>, CheckStop> {
        let group_functions = self
            .types
            .behavior
            .declaration_arguments
            .iter()
            .map(|argument| self.types.function_argument_instance(*argument))
            .collect::<Result<Vec<_>, _>>()?;
        let mut eligible = self
            .types
            .view
            .functions
            .iter()
            .map(|id| &self.types.signatures[id.0 as usize])
            .filter(|signature| {
                signature.formal_parameter.is_some()
                    || group_functions.contains(&signature.id)
                    || seeds.contains(&signature.id)
                    || self
                        .types
                        .templates_by_declaration
                        .get(&signature.declaration)
                        .and_then(|index| self.types.function_templates.get(*index))
                        .is_some_and(|template| template.generic_parameters.is_empty())
            })
            .map(|signature| signature.id)
            .collect::<Vec<_>>();

        let mut cursor = 0_usize;
        while cursor < eligible.len() {
            let caller = self
                .types
                .signatures
                .get(eligible[cursor].0 as usize)
                .cloned()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            for (_, argument) in caller.substitution.entries() {
                if let GenericArgument::Function(argument) = argument {
                    let target = self.types.function_argument_instance(*argument)?;
                    if !eligible.contains(&target) {
                        eligible.push(target);
                    }
                }
            }
            for call in self
                .types
                .declarations
                .tree
                .descendants_with(caller.node, Production::Call)?
            {
                if self.types.declarations.call_is_inside_postcondition(call)? {
                    continue;
                }
                let Some((_, template)) = self.called_function_template(call)? else {
                    continue;
                };
                // [OP-10, OP-11, OP-14] an operand-directed row names no
                // instance in its written syntax; the body check selects one
                // and the deferred instantiation admits its selectors.
                if self
                    .types
                    .declarations
                    .operand_directed_row_index(&template)?
                    .is_some()
                {
                    continue;
                }
                if !self.postcondition_call_arguments_have_links(call)? {
                    continue;
                }
                let target = if template.generic_parameters.is_empty() {
                    self.types
                        .functions_by_declaration
                        .get(&template.declaration)
                        .into_iter()
                        .flatten()
                        .copied()
                        .next()
                } else {
                    // A caller whose own substitution is symbolic is a schema
                    // instance, and every callee substitution it forms is
                    // symbolic with it: requiring a concrete one here would
                    // reach no callee of any generic body. A concrete caller
                    // keeps the concrete requirement, which is what excludes
                    // an H0 instance materialized from an incomplete [FN-2]
                    // call.
                    let symbolic_caller = !caller.substitution.is_concrete(&self.types.elements);
                    let substitution = match self.call_generic_substitution(
                        check_context,
                        call,
                        &template,
                        &caller.substitution,
                    ) {
                        Ok(substitution)
                            if symbolic_caller
                                || substitution.is_concrete(&self.types.elements) =>
                        {
                            substitution
                        }
                        Ok(_)
                        | Err(
                            CheckStop::Issue(_)
                            | CheckStop::Unsupported(_)
                            | CheckStop::PostconditionPrerequisiteUnavailable,
                        ) => {
                            continue;
                        }
                        Err(stop) => return Err(stop),
                    };
                    self.types
                        .functions_by_declaration
                        .get(&template.declaration)
                        .into_iter()
                        .flatten()
                        .copied()
                        .find(|id| {
                            self.types
                                .signatures
                                .get(id.0 as usize)
                                .is_some_and(|signature| signature.substitution == substitution)
                        })
                };
                let Some(target) = target else {
                    continue;
                };
                let target_signature = self
                    .types
                    .signatures
                    .get(target.0 as usize)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                // A call's written argument list carries type, const and
                // function arguments alone [GRAM-3], all of which the
                // instance selection above has already read.
                let _ = target_signature;
                if !eligible.contains(&target) {
                    eligible.push(target);
                }
            }
            cursor = cursor
                .checked_add(1)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        }
        Ok(eligible)
    }

    /// Builds final selector metadata after the ordinary H0 signature path.
    /// The verdict-bearing form of the same validation already ran in the
    /// preflight view; any divergence here is a compiler invariant
    /// failure.
    pub(super) fn admit_postcondition_selectors(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        self.admit_postcondition_selectors_including(check_context, &[])
    }

    /// Admits the selectors of one instance built after the ordinary pass.
    ///
    /// An operand-directed [PRE-1] row [OP-10, OP-11, OP-14] selects its
    /// instance from an operand, so that instance is built while a body is
    /// being checked and the whole-inventory admission above has already run.
    /// The record set and the per-signature admission are the same; only the
    /// signature set this call walks is narrower.
    pub(super) fn admit_postcondition_selectors_for(
        &mut self,
        function: FunctionId,
    ) -> Result<(), CheckStop> {
        let records = self.types.declarations.resolved.postconditions().to_vec();
        if records.is_empty() {
            return Ok(());
        }
        let signature = self
            .types
            .signatures
            .get(function.0 as usize)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let node = self.types.declarations.tree.path(signature.node)?.clone();
        for record in &records {
            if record.function != node {
                continue;
            }
            let admitted = match self
                .types
                .admit_postcondition_selector(record, &signature, false)
            {
                Ok(admitted) => admitted,
                Err(CheckStop::Issue(_)) => {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                }
                Err(stop) => return Err(stop),
            };
            self.analysis.postcondition_selectors.push(admitted);
        }
        Ok(())
    }

    /// Builds selectors for the ordinary locally reachable set plus concrete
    /// instances retained from an uninstantiated generic source body. Those
    /// calls were discovered in the symbolic view, but their FunctionIds
    /// are not reachable from a nongeneric concrete caller.
    pub(super) fn admit_postcondition_selectors_including(
        &mut self,
        check_context: &CheckContext<'_>,
        additional: &[FunctionId],
    ) -> Result<(), CheckStop> {
        let records = self.types.declarations.resolved.postconditions().to_vec();
        if records.is_empty() {
            return Ok(());
        }
        let mut eligible = self.eligible_postcondition_functions(check_context, additional)?;
        for function in additional {
            if !eligible.contains(function) {
                eligible.push(*function);
            }
        }
        let by_function = self.types.eligible_signatures_by_function(&eligible);
        for record in &records {
            let concrete = self.types.signatures_of(&by_function, &record.function);
            for signature in concrete {
                // A schema instance is judged as a schema instance here too:
                // its type arguments are symbolic and the clause typing that
                // needs a concrete [FN-2] substitution waits for one, exactly
                // as the from-source path above decides.
                let symbolic = !signature.substitution.is_concrete(&self.types.elements);
                let admitted = match self
                    .types
                    .admit_postcondition_selector(record, &signature, symbolic)
                {
                    Ok(admitted) => admitted,
                    Err(CheckStop::Issue(_)) => {
                        return Err(SemanticCompilerFailure::InvalidResolution.into());
                    }
                    Err(stop) => return Err(stop),
                };
                self.analysis.postcondition_selectors.push(admitted);
            }
        }
        Ok(())
    }

    pub(super) fn postcondition_selectors_for_signature(
        &self,
        signature: &FunctionSignature,
    ) -> Result<Vec<CheckedPostconditionSelector>, CheckStop> {
        if signature.formal_parameter.is_none()
            && signature.substitution.is_concrete(&self.types.elements)
        {
            return Ok(self
                .analysis
                .postcondition_selectors
                .iter()
                .filter(|selector| selector.function == signature.id)
                .cloned()
                .collect());
        }
        self.types.postcondition_selectors_from_source(signature)
    }

    /// Refuses `candidate` where a declaration live where it is written has
    /// its name, or a later one of the body takes it, under `rule`.
    fn check_postcondition_candidate(
        candidate: &PostconditionCandidateRecord,
        rule: SemanticRule,
    ) -> Result<(), CheckStop> {
        if candidate
            .paired_field
            .as_ref()
            .is_some_and(|field| field == &candidate.spelling)
            || !candidate.live_conflicts.is_empty()
        {
            return Checker::issue_origin(
                rule,
                &candidate.origin,
                SemanticIssueKind::PostconditionCandidateNotFresh {
                    spelling: candidate.spelling.clone(),
                    conflicts: candidate.live_conflicts.clone(),
                },
            );
        }
        if let Some(local) = &candidate.later_local_collision {
            return Checker::issue_origin(
                rule,
                local,
                SemanticIssueKind::PostconditionLocalShadowsResult {
                    spelling: candidate.spelling.clone(),
                    selector: candidate.origin.clone(),
                },
            );
        }
        Ok(())
    }

    fn issue_origin<T>(
        rule: SemanticRule,
        origin: &SourceOrigin,
        kind: SemanticIssueKind,
    ) -> Result<T, CheckStop> {
        Err(CheckStop::source_issue(SemanticIssue {
            rule,
            location: SemanticLocation::SourceNode(origin.node().clone(), origin.coordinate()),
            kind,
            request: None,
            further: Vec::new(),
            unformed: None,
        }))
    }
}

impl DeclarationInventory<'_> {
    /// The written text of one `ensures_clause`, for the [CALL-6]
    /// diagnostic. The clause is quoted as the writer wrote it, because the
    /// judgment is over the written set and the fix is to rewrite it.
    pub(super) fn postcondition_clause_text(
        &self,
        block: &crate::NodePath,
    ) -> Result<String, CheckStop> {
        let clause = self
            .tree
            .node_with_path(block)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(self.tree.source_spelling(clause)?.trim().to_owned())
    }

    /// The selector spelling a bare place base writes in the postcondition
    /// clause being checked, whether or not a datum supplies it.
    pub(super) fn postcondition_selector_spelling(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
    ) -> Result<Option<String>, CheckStop> {
        let Some(context) = check_context.active_postcondition else {
            return Ok(None);
        };
        let record = self
            .resolved
            .postconditions()
            .get(context)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let pbase = self
            .tree
            .first_child_with(place, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if !self.tree.children(pbase)?.is_empty() {
            return Ok(None);
        }
        let pbase_path = self.tree.path(pbase)?;
        Ok(record
            .selector_uses
            .iter()
            .find(|usage| usage.origin.node() == pbase_path)
            .map(|usage| usage.spelling.clone()))
    }

    /// Refuses the route of `record`, whose result has the written variant
    /// where `carried` holds, unless it binds distinct declared fields of that
    /// variant, each to a fresh name [REL-5]. `ordinal` is the routed result.
    fn validate_route(
        &self,
        record: &PostconditionResolutionRecord,
        carried: bool,
        ordinal: u32,
        required_fields: &[String],
    ) -> Result<(), CheckStop> {
        if !carried {
            return self
                .issue_selector(record, SemanticIssueKind::invalid_postcondition_selector());
        }
        let invalid = || SemanticIssueKind::InvalidPostconditionFields {
            required_fields: required_fields.to_vec(),
        };
        if record.fields.is_empty() {
            return self.issue_selector(record, invalid());
        }
        for (position, field) in record.fields.iter().enumerate() {
            let earlier = &record.fields[..position];
            if !required_fields.contains(&field.spelling)
                || earlier.iter().any(|bound| bound.spelling == field.spelling)
            {
                return self.issue_origin_node(&field.origin, invalid());
            }
            // The other results are roots of the clause too; the routed one's
            // name is free, as the fields' names stand in its place [REL-3].
            let others = record
                .result_binders
                .iter()
                .enumerate()
                .filter(|(position, _)| *position != ordinal as usize)
                .map(|(_, result)| result);
            if let Some(bound) = others
                .chain(earlier.iter().map(|bound| &bound.candidate))
                .find(|bound| bound.spelling == field.candidate.spelling)
            {
                let refused = Checker::issue_origin(
                    SemanticRule::Rel5,
                    &field.candidate.origin,
                    SemanticIssueKind::PostconditionCandidateNotFresh {
                        spelling: field.candidate.spelling.clone(),
                        conflicts: vec![bound.origin.clone()],
                    },
                );
                return self.formed(refused, 3);
            }
        }
        record.fields.iter().try_for_each(|field| {
            self.formed(
                Checker::check_postcondition_candidate(&field.candidate, SemanticRule::Rel5),
                3,
            )
        })
    }

    /// [TYPE-6] every result a signature declares has a name of its own among
    /// the signature's parameters, its other results and its contract's
    /// definitions, whether or not a clause names the result.
    pub(super) fn check_result_names(&self) -> Result<(), CheckStop> {
        self.resolved
            .result_names()
            .iter()
            .try_for_each(|name| Checker::check_postcondition_candidate(name, SemanticRule::Type6))
    }

    fn issue_selector<T>(
        &self,
        record: &PostconditionResolutionRecord,
        kind: SemanticIssueKind,
    ) -> Result<T, CheckStop> {
        let node = self
            .tree
            .node_with_path(&record.selector)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        // A selector without a route names a result as the clause's root.
        let condition = match record.class {
            PostconditionSelectorClass::Plain => 1,
            PostconditionSelectorClass::Variant => 3,
        };
        self.formed(self.issue_node(SemanticRule::Rel5, node, kind), condition)
    }

    /// Refuses a route's field, written at `origin`.
    fn issue_origin_node<T>(
        &self,
        origin: &SourceOrigin,
        kind: SemanticIssueKind,
    ) -> Result<T, CheckStop> {
        let node = self
            .tree
            .node_with_path(origin.node())
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        self.formed(self.issue_node(SemanticRule::Rel5, node, kind), 3)
    }
}

/// One name a postcondition binds [REL-3].
#[derive(Clone, Debug)]
pub(super) struct ResultDatum {
    spelling: String,
    /// The result it names, or names a field of.
    pub(super) ordinal: u32,
    /// The payload field of that result a route binds it to.
    pub(super) route: Option<PayloadRoute>,
    pub(super) ty: CheckedType,
}

/// The payload field `spelling` of `variant`, the variant at `index` of its
/// enum, with its type.
fn routed_field(
    index: usize,
    variant: &super::super::model::CheckedVariant,
    spelling: &str,
) -> Result<Option<(PayloadRoute, CheckedType)>, SemanticCompilerFailure> {
    let Some(field) = variant
        .fields
        .iter()
        .position(|field| field.name == spelling)
    else {
        return Ok(None);
    };
    let overflow = |_| SemanticCompilerFailure::CounterOverflow;
    Ok(Some((
        PayloadRoute {
            variant: u32::try_from(index).map_err(overflow)?,
            field: u32::try_from(field).map_err(overflow)?,
            tag: variant.tag,
        },
        variant.fields[field].ty,
    )))
}

impl TypeContext<'_> {
    /// The names one clause gives its results [REL-3].
    ///
    /// An unrouted clause admits every declared result ordinal's binder at
    /// that ordinal's own type. A routed clause admits its fresh payload
    /// datums for the ordinal the route names, and every other ordinal's
    /// binder unchanged; the routed ordinal's own whole-result binder names
    /// nothing.
    pub(super) fn postcondition_result_datums(
        &self,
        record: &PostconditionResolutionRecord,
        signature: &FunctionSignature,
        selector: &CheckedPostconditionSelector,
    ) -> Result<Vec<ResultDatum>, CheckStop> {
        let routed = selector.is_routed();
        let mut datums = Vec::with_capacity(record.result_binders.len() + record.fields.len());
        for (ordinal, binder) in record.result_binders.iter().enumerate() {
            let Ok(ordinal) = u32::try_from(ordinal) else {
                continue;
            };
            if routed && ordinal == selector.ordinal {
                continue;
            }
            let Some(declared) = signature.results.get(ordinal as usize) else {
                continue;
            };
            datums.push(ResultDatum {
                spelling: binder.spelling.clone(),
                ordinal,
                route: None,
                ty: declared.ty,
            });
        }
        if routed {
            let declared = signature
                .results
                .get(selector.ordinal as usize)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let variant = self.postcondition_route_variant(declared.ty, record.variant_target)?;
            for field in &record.fields {
                // A type parameter's result has no variant until its
                // instance.
                let (route, ty) = match variant {
                    Some((index, variant)) => {
                        let (route, ty) = routed_field(index, variant, &field.spelling)?
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                        (Some(route), ty)
                    }
                    None => (None, selector.result_type),
                };
                datums.push(ResultDatum {
                    spelling: field.candidate.spelling.clone(),
                    ordinal: selector.ordinal,
                    route,
                    ty,
                });
            }
        }
        Ok(datums)
    }

    /// The indexed signatures of the function at `function`, cloned.
    fn signatures_of(
        &self,
        by_function: &HashMap<crate::NodePath, Vec<usize>>,
        function: &crate::NodePath,
    ) -> Vec<FunctionSignature> {
        by_function
            .get(function)
            .into_iter()
            .flatten()
            .filter_map(|index| self.signatures.get(*index).cloned())
            .collect()
    }

    /// The resolved variant in this concrete enum instance. Source constructor
    /// identities remain the declaration's identities after substitution.
    fn postcondition_route_variant(
        &self,
        ty: CheckedType,
        target: Option<ResolvedTarget>,
    ) -> Result<Option<(usize, &super::super::model::CheckedVariant)>, CheckStop> {
        let CheckedType::Nominal(nominal) = ty else {
            return Ok(None);
        };
        let CheckedNominalKind::Enum { variants } = &self.nominal(nominal)?.kind else {
            return Ok(None);
        };
        Ok(variants
            .iter()
            .enumerate()
            .find(|(_, variant)| match (variant.constructor, target) {
                (
                    super::super::model::CheckedConstructor::Prelude(actual),
                    Some(ResolvedTarget::Prelude(wanted)),
                ) => actual == wanted,
                (
                    super::super::model::CheckedConstructor::Source(actual),
                    Some(ResolvedTarget::Source { declaration, .. }),
                ) => actual == declaration,
                _ => false,
            }))
    }

    /// A symbolic result type has no enum instance yet, but its route's
    /// resolved variant still fixes the declared field names and positions.
    fn postcondition_variant_fields(
        &self,
        target: Option<ResolvedTarget>,
    ) -> Result<Vec<String>, CheckStop> {
        let declaration = match target {
            Some(ResolvedTarget::Source { declaration, .. }) => declaration,
            Some(ResolvedTarget::Prelude(variant)) => {
                let field = match variant {
                    BuiltinPreludeId::OK | BuiltinPreludeId::SOME => Some("value"),
                    BuiltinPreludeId::ERR => Some("error"),
                    BuiltinPreludeId::NEXT => Some("next"),
                    BuiltinPreludeId::NEEDS => Some("bytes"),
                    _ => None,
                };
                return Ok(field.into_iter().map(str::to_owned).collect());
            }
            _ => return Ok(Vec::new()),
        };
        let declaration = self
            .declarations
            .resolved
            .declaration(declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let node = self
            .declarations
            .tree
            .node_with_path(declaration.origin().node())
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let Some(list) = self
            .declarations
            .tree
            .first_child_with(node, Production::VfieldList)?
        else {
            return Ok(Vec::new());
        };
        self.declarations
            .tree
            .children_with(list, Production::Vfield)?
            .into_iter()
            .map(|field| {
                self.declarations
                    .dependent_declaration_at(field, crate::DependentDeclarationRole::VariantField)
                    .map(|field| field.spelling().to_owned())
            })
            .collect()
    }

    /// The table positions of the signatures `eligible` names, by the path
    /// of the function each one instantiates, in table order.
    ///
    /// Admitting a selector may append signatures, whose fresh ids `eligible`
    /// never names, and changes no signature it already holds, so one index
    /// taken before the admissions serves every record of one pass.
    fn eligible_signatures_by_function(
        &self,
        eligible: &[FunctionId],
    ) -> HashMap<crate::NodePath, Vec<usize>> {
        let eligible: std::collections::HashSet<FunctionId> = eligible.iter().copied().collect();
        let mut by_function: HashMap<crate::NodePath, Vec<usize>> = HashMap::new();
        for id in &self.view.functions {
            let index = id.0 as usize;
            let signature = &self.signatures[index];
            if !eligible.contains(&signature.id) {
                continue;
            }
            if let Ok(path) = self.declarations.tree.path(signature.node) {
                by_function.entry(path.clone()).or_default().push(index);
            }
        }
        by_function
    }

    pub(super) fn postcondition_selectors_from_source(
        &self,
        signature: &FunctionSignature,
    ) -> Result<Vec<CheckedPostconditionSelector>, CheckStop> {
        let function = self.declarations.tree.path(signature.node)?;
        let mut selectors = Vec::new();
        for record in self
            .declarations
            .resolved
            .postconditions()
            .iter()
            .filter(|record| &record.function == function)
        {
            let selector = self.admit_postcondition_selector(
                record,
                signature,
                !signature.substitution.is_concrete(&self.elements),
            )?;
            selectors.push(selector);
        }
        Ok(selectors)
    }

    /// The declared result ordinal one clause's result datum is anchored to
    /// [REL-3].
    ///
    /// An unrouted clause is anchored to the first ordinal admitted as a
    /// result datum; every ordinal remains a datum of the clause, and the
    /// anchor only fixes which one the selector's admission judgment reads.
    /// The result ordinal the route of `record` restricts: the one its written
    /// binder names or, where it writes none, the one ordinal whose type has
    /// the variant. Two such ordinals leave the route ambiguous [REL-5].
    fn postcondition_route_ordinal(
        &self,
        record: &PostconditionResolutionRecord,
        signature: &FunctionSignature,
    ) -> Result<u32, CheckStop> {
        if let Some(spelling) = &record.route_ordinal {
            let Some(named) = record
                .result_binders
                .iter()
                .position(|binder| &binder.spelling == spelling)
            else {
                return self
                    .declarations
                    .issue_selector(record, SemanticIssueKind::invalid_postcondition_selector());
            };
            return u32::try_from(named)
                .map_err(|_| SemanticCompilerFailure::CounterOverflow.into());
        }
        let mut carriers = Vec::new();
        for (ordinal, declared) in signature.results.iter().enumerate() {
            if self
                .postcondition_route_variant(declared.ty, record.variant_target)?
                .is_some()
            {
                carriers.push(ordinal);
            }
        }
        match carriers.as_slice() {
            [only] => {
                u32::try_from(*only).map_err(|_| SemanticCompilerFailure::CounterOverflow.into())
            }
            // [`DeclarationInventory::validate_route`] refuses a route no
            // result has the variant of.
            [] => Ok(0),
            _ => {
                // The repair names the results that could carry the route, so the writer picks the one it means.
                let binders = carriers
                    .iter()
                    .filter_map(|ordinal| record.result_binders.get(*ordinal))
                    .map(|binder| format!("`{}`", binder.spelling))
                    .collect::<Vec<_>>()
                    .join(", ");
                self.declarations.issue_selector(
                    record,
                    SemanticIssueKind::AmbiguousResultRoute {
                        mechanical_fix: format!(
                            "more than one result can carry this route: name the one it applies to, writing `when r is` before its variant with `r` one of {binders}"
                        ),
                    },
                )
            }
        }
    }

    /// The selector of one clause for one signature; a
    /// rejection raised for a requested concrete instance names its requester
    /// [FN-2, MOD-8].
    fn admit_postcondition_selector(
        &self,
        record: &PostconditionResolutionRecord,
        signature: &FunctionSignature,
        symbolic: bool,
    ) -> Result<CheckedPostconditionSelector, CheckStop> {
        self.admit_postcondition_selector_unattributed(record, signature, symbolic)
            .map_err(|stop| self.attribute_to_request(signature.id, stop))
    }

    fn admit_postcondition_selector_unattributed(
        &self,
        record: &PostconditionResolutionRecord,
        signature: &FunctionSignature,
        symbolic: bool,
    ) -> Result<CheckedPostconditionSelector, CheckStop> {
        let state_only = record.class == PostconditionSelectorClass::Plain
            && record.selector_uses.is_empty()
            && signature
                .parameters
                .iter()
                .any(|parameter| parameter_has_exit_state(signature, parameter));
        if signature
            .results
            .iter()
            .any(|entry| entry.mode != CheckedMode::Own)
            && !state_only
        {
            return self
                .declarations
                .issue_selector(record, SemanticIssueKind::invalid_postcondition_selector());
        }

        let result = |ordinal: u32| {
            signature
                .results
                .get(ordinal as usize)
                .map(|declared| declared.ty)
                .ok_or(SemanticCompilerFailure::InvalidResolution)
        };
        // [REL-3] every result and every field a route binds has a datum,
        // whatever its type: the relation's formation judges its use.
        if record.class == PostconditionSelectorClass::Plain {
            return Ok(CheckedPostconditionSelector {
                function: signature.id,
                block: record.block.clone(),
                selector: record.selector.clone(),
                candidate: record
                    .result_binders
                    .first()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .origin
                    .clone(),
                ordinal: 0,
                variant: None,
                route: None,
                generated: false,
                result_type: result(0)?,
            });
        }
        let ordinal = self.postcondition_route_ordinal(record, signature)?;
        let declared = result(ordinal)?;
        let selected = self.postcondition_route_variant(declared, record.variant_target)?;
        let symbolic_enum = symbolic && matches!(declared, CheckedType::Generic(_));
        let required_fields: Vec<String> = match selected {
            Some((_, variant)) => variant
                .fields
                .iter()
                .map(|field| field.name.clone())
                .collect(),
            None if symbolic_enum => self.postcondition_variant_fields(record.variant_target)?,
            None => Vec::new(),
        };
        self.declarations.validate_route(
            record,
            selected.is_some() || symbolic_enum,
            ordinal,
            &required_fields,
        )?;
        let written = record
            .fields
            .first()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let field = match selected {
            Some((index, variant)) => routed_field(index, variant, &written.spelling)?,
            None => None,
        };
        Ok(CheckedPostconditionSelector {
            function: signature.id,
            block: record.block.clone(),
            selector: record.selector.clone(),
            candidate: written.candidate.origin.clone(),
            ordinal,
            variant: record.variant_target,
            route: field.map(|(route, _)| route),
            generated: false,
            result_type: field.map_or(declared, |(_, ty)| ty),
        })
    }
}
