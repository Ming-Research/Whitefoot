//! [FN-4] compatibility of the existing FN-8/FN-9 clause trees after
//! binding. Ordinary clause checking owns formation and define expansion;
//! the shared entailment engine owns each finite implication query.

use crate::semantic::check::CheckContext;
use crate::semantic::check::DeclarationInventory;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::TypeContext;
use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{DeclarationId, NodePath, Production, SemanticCompilerFailure, SemanticRule};

use super::super::super::active_rules::ActiveRules;
use super::super::super::entailment::{
    CallGoalDisposition, EntailmentContext, FunctionEntailment, analyze_function, contract_implies,
    finalize_function_entailment,
};
use super::super::super::goal::{
    CheckedRequirement, GoalDatum, GoalExpression, GoalProjection, GoalTemplate,
};
use super::super::super::model::{
    BindingId, CheckedBoundPostcondition, CheckedCallContract, CheckedContractFrame,
    CheckedContractQuery, CheckedEffectStep, CheckedExpression, CheckedFunction, CheckedParameter,
    CheckedStatePath, CheckedType, ContractQueryId, FunctionId,
};
use super::super::super::kernel::sources::contracts::DeclaredContract;
use super::super::super::places::{
    CaptureId, CapturedRange, CapturedTerm, CapturedValue, PlaceRoot, PlaceStep, ResolvedPlace,
    SeparationOracle, places_overlap,
};
use super::super::super::postcondition::{
    NormalizedRelation, ParameterDenotation, PostconditionConstantOrigin, PostconditionPlaceRoot,
    RelationDatum, RelationTemplate,
};
use super::supplied::Bound;
use super::super::requires::{ExpandedClauseDatum, ExpandedClauseExpression};
use super::super::type_invariants::{substitute_expanded, substitute_relation};
use super::super::{CheckStop, Checker, ControlCounters, FunctionSignature};

#[derive(Eq, PartialEq)]
pub(super) struct InterfaceContracts {
    /// The requirements and postconditions the active formation formed.
    pub(super) requires: Vec<InterfaceRequirement>,
    pub(super) ensures: Vec<InterfaceEnsures>,
}

#[derive(Eq, PartialEq)]
pub(super) struct InterfaceRequirement {
    pub(super) clause: NodePath,
    template: GoalTemplate,
    /// The [ENT-2] clause (b) places the requirement forms.
    places: Vec<CheckedExpression>,
    /// The parameter ordinal a [TYPE-11] requirement is taken over.
    pub(super) subject: Option<u32>,
}

#[derive(Clone, Eq, PartialEq)]
pub(super) struct InterfaceEnsures {
    pub(super) clause: NodePath,
    ordinal: u32,
    variant: Option<crate::ResolvedTarget>,
    field: Option<u32>,
    result_type: CheckedType,
    expression: ExpandedClauseExpression,
    relation_ordinal: u32,
    pub(super) selector: super::super::super::postcondition::CheckedPostconditionSelector,
    relation: super::super::super::postcondition::RelationTemplate,
}

/// What a formal's contract gives through the active checker's queries.
#[derive(Default)]
struct Implied {
    requirements: Vec<ContractQueryId>,
    postconditions: Vec<CheckedBoundPostcondition>,
}

#[derive(Clone, Copy)]
struct ContractVariable {
    mode: super::super::super::model::CheckedMode,
    ty: CheckedType,
}

/// The id a formal's contract at one actual is formed under, which no
/// function of a unit has.
pub(in crate::semantic::check) const FORMED_APART: FunctionId = FunctionId(u32::MAX);

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn check_formal_contract_formation(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        self.types.declarations.check_entry_formers(signature)?;
        // A contract an earlier member's formation stopped in is not this one's.
        self.types.take_member_contract(signature);
        let contracts = self.behavior_contracts(check_context, signature)?;
        let requirements = contracts
            .requires
            .iter()
            .map(|requirement| CheckedRequirement {
                template: requirement.template.clone(),
                clause: requirement.clause.clone(),
                subject: requirement.subject,
            })
            .collect();
        self.types.keep_member_contract(signature, requirements);
        // [REL-3, REL-4] under the draft's rules the new checker judges what
        // the requirements read, with the member's contract.
        match ActiveRules::of(self.types.declarations.rule_set()) {
            Some(active) => self
                .types
                .judge_formal_requirement_places(active, signature, &contracts.requires),
            None => Ok(()),
        }
    }

    pub(super) fn check_behavior_contracts(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        instance: Option<super::super::super::model::FunctionId>,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
    ) -> Result<CheckedCallContract, CheckStop> {
        // Retain formal source identities for resolution, with the exact
        // implementation types.
        let mut normalized = formal.clone();
        for (left, right) in normalized.parameters.iter_mut().zip(&actual.parameters) {
            left.mode = right.mode;
            left.ty = right.ty;
        }
        for (left, right) in normalized.results.iter_mut().zip(&actual.results) {
            left.mode = right.mode;
            left.ty = right.ty;
        }
        normalized.result = actual.result;
        normalized.result_mode = actual.result_mode;
        normalized.result_list = actual.result_list;
        let (formal_contracts, formed) =
            self.formed_apart(&normalized, |checker, formal| checker.behavior_contracts(check_context, formal))?;
        let actual_contracts = self.behavior_contracts(check_context, actual)?;
        let implied = match ActiveRules::of(self.types.declarations.rule_set()) {
            Some(active) => {
                self.implied_contracts(active, node, instance, &normalized, actual, (&formal_contracts, &actual_contracts))?
            }
            // [REL-6] the binding is judged as one call, below.
            None => Implied::default(),
        };
        let held = formal.checked_held_parameters()?;
        let kept = if self.keeps_contracts() {
            let bound = Bound::of(formal, actual)?;
            Some(match self.types.bound_contracts.get(&bound).and_then(|kept| kept.formal) {
                Some(kept) => kept,
                None => self.types.bound_contract(&normalized, actual, node, formed, &formal_contracts)?,
            })
        } else {
            None
        };
        Ok(CheckedCallContract {
            formal: kept,
            held_parameters: held,
            requirements: formal_contracts
                .requires
                .into_iter()
                .map(|requirement| CheckedRequirement {
                    template: requirement.template,
                    clause: requirement.clause,
                    subject: requirement.subject,
                })
                .collect(),
            requirement_queries: implied.requirements,
            postconditions: implied.postconditions,
        })
    }

    /// [FN-4] The implications between the contracts of `normalized`, a formal
    /// at the types of `actual`, and of `actual`, which the active checker
    /// proves each by a query of its own: the queries of the requirements and
    /// the postconditions they give a caller of the formal.
    fn implied_contracts(
        &mut self,
        active: ActiveRules,
        node: NodeId,
        instance: Option<FunctionId>,
        normalized: &FunctionSignature,
        actual: &FunctionSignature,
        (formal_contracts, actual_contracts): (&InterfaceContracts, &InterfaceContracts),
    ) -> Result<Implied, CheckStop> {
        let site = self.types.declarations.tree.path(node)?.clone();
        let mut accepted_queries = Vec::new();
        let requirement_variables = normalized
            .parameters
            .iter()
            .map(|parameter| ContractVariable {
                mode: parameter.mode,
                ty: parameter.ty,
            })
            .collect::<Vec<_>>();
        // Weaker precondition: every requirement the actual states must
        // follow from the formal set its callers establish.
        let formal_requirements = formal_contracts
            .requires
            .iter()
            .map(|requirement| requirement.template.clone())
            .collect::<Vec<_>>();
        let formal_requirement_paths = formal_contracts
            .requires
            .iter()
            .map(|requirement| requirement.clause.clone())
            .collect::<Vec<_>>();
        for required in &actual_contracts.requires {
            let mut proof = self.types.contract_implication(
                active,
                normalized,
                &requirement_variables,
                &formal_requirement_paths,
                &formal_requirements,
                &required.template.root,
            )?;
            if !contract_query_discharged(&proof) {
                return self.types.declarations.behavior_mismatch(
                    SemanticRule::Fn4,
                    node,
                    "a requirement no caller of the formal interface establishes",
                );
            }
            finalize_function_entailment(&mut proof);
            accepted_queries.push(CheckedContractQuery {
                instance,
                site: site.clone(),
                premises: formal_requirement_paths.clone(),
                goal: required.clause.clone(),
                frame: None,
                proof,
            });
        }
        // Stronger postcondition: a frame equality on an unwritten place
        // needs no actual contract. Every other promise still follows only
        // from the actual's published relations on the selected route.
        let parameter_count = normalized.parameters.len();
        let mut postcondition_premises = Vec::with_capacity(formal_contracts.ensures.len());
        for promised in &formal_contracts.ensures {
            let frame = frame_postcondition(&promised.relation, actual);
            let available = actual_contracts
                .ensures
                .iter()
                .filter(|published| {
                    frame.is_none() && ensures_available_on_route(published, promised)
                })
                .collect::<Vec<_>>();
            let premises = available
                .iter()
                .map(|published| {
                    expanded_contract_goal(&published.expression, parameter_count, false)
                        .map(GoalTemplate::new)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let premise_paths = available
                .iter()
                .map(|published| published.clause.clone())
                .collect::<Vec<_>>();
            // The retained frame judgment authorizes identifying entry and
            // exit only for this equality. Its ordinary proof is then a
            // zero-premise reflexivity query, never a fabricated FN-9 clause.
            let goal =
                expanded_contract_goal(&promised.expression, parameter_count, frame.is_some())?;
            let postcondition_variables = contract_postcondition_variables(normalized, promised);
            let mut proof = self.types.contract_implication(
                active,
                normalized,
                &postcondition_variables,
                &premise_paths,
                &premises,
                &goal,
            )?;
            if !contract_query_discharged(&proof) {
                return self.types.declarations.behavior_mismatch(
                    SemanticRule::Fn4,
                    node,
                    "a promised relation the supplied function does not publish",
                );
            }
            finalize_function_entailment(&mut proof);
            accepted_queries.push(CheckedContractQuery {
                instance,
                site: site.clone(),
                premises: premise_paths,
                goal: promised.clause.clone(),
                frame,
                proof,
            });
            postcondition_premises.push(
                available
                    .iter()
                    .map(|published| published.relation_ordinal)
                    .collect::<Vec<_>>(),
            );
        }
        let retained = &mut self.analysis.contract_queries;
        let mut query_ids = Vec::with_capacity(accepted_queries.len());
        for query in accepted_queries {
            let index = if let Some(index) = retained.iter().position(|existing| *existing == query)
            {
                index
            } else {
                retained.push(query);
                retained.len() - 1
            };
            query_ids.push(ContractQueryId(
                u32::try_from(index).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            ));
        }
        let requirement_count = actual_contracts.requires.len();
        let postcondition_queries = query_ids.split_off(requirement_count);
        let postconditions = formal_contracts
            .ensures
            .iter()
            .cloned()
            .zip(postcondition_queries)
            .zip(postcondition_premises)
            .map(
                |((promised, query), actual_premises)| CheckedBoundPostcondition {
                    selector: promised.selector,
                    relation: promised.relation,
                    query,
                    actual_premises,
                },
            )
            .collect();
        Ok(Implied { requirements: query_ids, postconditions })
    }

    /// Runs `form`, which forms clauses of the contract of `signature`, a
    /// formal at one actual, under an id no function of the unit has, and
    /// gives with its result the clauses the relation formation kept: the
    /// table keeps an actual's own clauses alone under the actual's id.
    /// Where the formation keeps no clause, `form` reads `signature` itself,
    /// so what it forms names the formal's own id.
    pub(in crate::semantic::check) fn formed_apart<T>(
        &mut self,
        signature: &FunctionSignature,
        form: impl FnOnce(&mut Self, &FunctionSignature) -> Result<T, CheckStop>,
    ) -> Result<(T, DeclaredContract), CheckStop> {
        if !self.keeps_contracts() {
            return Ok((form(self, signature)?, DeclaredContract::default()));
        }
        let apart = FunctionSignature {
            id: FORMED_APART,
            ..signature.clone()
        };
        // A formation that stopped may have left its clauses.
        self.types.take_member_contract(&apart);
        let formed = form(self, &apart)?;
        Ok((formed, self.types.take_member_contract(&apart)))
    }

    fn behavior_contracts(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<InterfaceContracts, CheckStop> {
        let draft = self.types.declarations.rule_set() == crate::RuleSet::Draft;
        let mut check_context = *check_context;
        if draft {
            // [MOD-5] a contract's reads are its declaring module's, wherever
            // it is bound.
            check_context.writing_module = self
                .types
                .declarations
                .resolved
                .declaration(signature.declaration)
                .and_then(crate::DeclarationRecord::module);
        }
        let check_context = &check_context;
        let Some(block) = self
            .types
            .declarations
            .tree
            .first_child_with(signature.node, Production::ContractBlock)?
        else {
            let mut contracts = InterfaceContracts {
                requires: Vec::new(),
                ensures: Vec::new(),
            };
            self.append_type_invariant_contracts(signature, &mut contracts)?;
            return Ok(contracts);
        };
        let mut bindings = HashMap::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            let binding = BindingId(
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            );
            bindings.insert(
                parameter.declaration,
                self.types.parameter_local(parameter, binding)?,
            );
        }
        let mut next_binding =
            u32::try_from(bindings.len()).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        let mut next_loop = 0;
        let mut names = signature
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect();
        let mut counters = ControlCounters {
            next_binding: &mut next_binding,
            next_loop: &mut next_loop,
            binding_names: &mut names,
        };
        let context = FunctionContext {
            check_context,
            function: signature,
        };
        // The table keeps the contract of a clause only the new formation has.
        let mut moved = Vec::new();
        let checked = self.check_requires(context, block, &mut bindings.clone(), &mut counters, &mut moved)?;
        // [RANGE-1] a range clause is a requirement of a declared function
        // only; a signature's contract names none.
        if let Some(clause) = checked.range.first().filter(|_| !draft) {
            let node = self
                .types
                .declarations
                .tree
                .node_with_path(&clause.node)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            return self.types.declarations.issue_node(
                crate::SemanticRule::Range1,
                node,
                crate::SemanticIssueKind::InvalidRangeClause {
                    reason: "a function signature's contract states a range clause",
                    mechanical_fix: "state the range requirement on the function that implements the signature, or pass the storage to a function that requires it",
                },
            );
        }
        let requires = checked
            .requirements
            .into_iter()
            .zip(checked.places)
            .map(|(requirement, places)| InterfaceRequirement {
                clause: requirement.clause,
                template: requirement.template,
                places,
                subject: requirement.subject,
            })
            .collect();
        let mut ensures = Vec::new();
        let mut selectors = self.types.postcondition_selectors_from_source(signature)?;
        if draft {
            let mut ranged = Vec::new();
            let mut relations = Vec::new();
            for selector in selectors {
                match self.types.declarations.is_range_postcondition(&selector.block)? {
                    true => ranged.push(selector),
                    false => relations.push(selector),
                }
            }
            self.check_range_postconditions(context, &ranged, &bindings, &mut moved)?;
            selectors = relations;
        }
        // [RANGE-1] a signature's contract states no range clause.
        for selector in &selectors {
            if self
                .types
                .declarations
                .is_range_postcondition(&selector.block)?
            {
                let clause = self
                    .types
                    .declarations
                    .tree
                    .node_with_path(&selector.block)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let node = self
                    .types
                    .declarations
                    .tree
                    .first_child_with(clause, Production::RangeClause)?
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                return self.types.declarations.issue_node(
                    crate::SemanticRule::Range1,
                    node,
                    crate::SemanticIssueKind::InvalidRangeClause {
                        reason: "a function signature's contract states a range clause",
                        mechanical_fix: "state the range postcondition on the function that implements the signature",
                    },
                );
            }
        }
        let mut relations = Vec::with_capacity(selectors.len());
        for (relation_ordinal, selector) in selectors.iter().enumerate() {
            let formed =
                self.check_postcondition_clause(context, selector, &mut bindings.clone(), &mut counters, &mut moved)?;
            let Some((relation, _)) = formed else {
                continue;
            };
            relations.push(relation.clone());
            let (mut expression, _) =
                self.expand_postcondition_clause(context, selector, &mut bindings.clone(), &mut counters)?;
            normalize_substituted_constants(&mut expression);
            ensures.push(InterfaceEnsures {
                clause: selector.block.clone(),
                ordinal: selector.ordinal,
                variant: selector.variant,
                field: selector.field.as_ref().map(|field| field.index),
                result_type: selector.result_type,
                expression,
                relation_ordinal: u32::try_from(relation_ordinal)
                    .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                selector: selector.clone(),
                relation,
            });
        }
        if self.types.declarations.rule_set() != crate::RuleSet::Draft {
            self.types
                .declarations
                .check_published_relation_consistency(signature, &selectors, &relations)?;
        }
        let mut contracts = InterfaceContracts { requires, ensures };
        self.append_type_invariant_contracts(signature, &mut contracts)?;
        Ok(contracts)
    }

    /// [TYPE-11] a boundary's type invariants after its written clauses: a
    /// `fn_sig` or `fn_decl` requires and promises them exactly as its
    /// declaration does, so a bound call owes and receives them and FN-4
    /// compares them like written clauses.
    fn append_type_invariant_contracts(
        &mut self,
        signature: &FunctionSignature,
        contracts: &mut InterfaceContracts,
    ) -> Result<(), CheckStop> {
        for requirement in self.implicit_type_invariant_requirements(signature)? {
            contracts.requires.push(InterfaceRequirement {
                clause: requirement.clause,
                template: requirement.template,
                places: Vec::new(),
                subject: requirement.subject,
            });
        }
        let mut relation_ordinal = u32::try_from(contracts.ensures.len())
            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        for (invariant, subject, selector) in
            self.type_invariant_postcondition_selectors(signature)?
        {
            contracts.ensures.push(InterfaceEnsures {
                clause: invariant.clause.clone(),
                ordinal: selector.ordinal,
                variant: None,
                field: None,
                result_type: selector.result_type,
                expression: substitute_expanded(&invariant.expanded, subject),
                relation_ordinal,
                selector,
                relation: substitute_relation(&invariant.relation, subject),
            });
            relation_ordinal = relation_ordinal
                .checked_add(1)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        }
        Ok(())
    }
}

fn contract_query_discharged(proof: &FunctionEntailment) -> bool {
    matches!(
        proof.contract_goals.as_slice(),
        [outcome] if outcome.disposition == CallGoalDisposition::Discharged
            && outcome.derivation.is_some()
    )
}

/// The clauses available everywhere a promised clause is selected. An
/// unrouted actual clause holds on every normal return, including an Ok route;
/// a routed clause holds only on that exact result ordinal and route.
fn ensures_available_on_route(published: &InterfaceEnsures, promised: &InterfaceEnsures) -> bool {
    match (
        published.selector.is_routed(),
        promised.selector.is_routed(),
    ) {
        (false, _) => true,
        (true, false) => false,
        (true, true) => {
            published.ordinal == promised.ordinal
                && match (published.selector.route, promised.selector.route) {
                    // A generated type invariant and a written promise name
                    // the same concrete field even though only the written
                    // clause retains resolver-owned selector metadata.
                    (Some(actual), Some(formal)) => actual == formal,
                    (None, None) => {
                        published.variant == promised.variant && published.field == promised.field
                    }
                    _ => false,
                }
        }
    }
}

/// [FN-4] Match the normalized relation, not its written affine spelling.
/// A measure frames its containing place; a scalar frames its own place.
fn frame_postcondition(
    relation: &RelationTemplate,
    actual: &FunctionSignature,
) -> Option<CheckedContractFrame> {
    let [left, right] = &relation.operands;
    if relation.normalized != NormalizedRelation::Equal || left.displacement != right.displacement {
        return None;
    }
    let (ordinal, projections) = frame_datums(&left.datum, &right.datum)
        .or_else(|| frame_datums(&right.datum, &left.datum))?;
    let parameter = actual.parameters.get(ordinal as usize)?;
    if !parameter.mode.is_reference() {
        return None;
    }
    // Effect roots already denote the referent. Retain every later
    // projection, including indexed measured places admitted by FN-9.
    let (GoalProjection::Deref, projections) = projections.split_first()? else {
        return None;
    };
    let unwritten = ResolvedPlace {
        root: PlaceRoot::Binding(BindingId(ordinal)),
        path: projections
            .iter()
            .map(|projection| match projection {
                GoalProjection::FormalSubscript { ordinal } => {
                    PlaceStep::Index(contract_index(*ordinal))
                }
                GoalProjection::FormalPage { ordinal } => PlaceStep::Page(contract_index(*ordinal)),
                other => other.place_step(),
            })
            .collect(),
        atomic_aliases: Vec::new(),
    };
    for write in &actual.declared_effects.writes {
        let written = contract_effect_place(write, actual)?;
        if places_overlap(&FrameSeparations, &written, &unwritten) {
            return None;
        }
    }
    // A write through another root needs no binding check: the formal
    // relation reads this place, so it joins every call's contract-read
    // footprint, which EFF-5 compares with that argument's writes.
    Some(CheckedContractFrame {
        actual: actual.id,
        unwritten,
    })
}

/// A binding has no caller state. In particular a declared index is not
/// assumed live beside `.free`/`.next`, nor are two window lengths assumed
/// equal across the call. Only the overlap walk's structural/literal rules
/// can separate these paths; no requirement becomes a frame premise.
struct FrameSeparations;

impl SeparationOracle for FrameSeparations {
    fn indices_distinct(&self, _left: CapturedValue, _right: CapturedValue) -> bool {
        false
    }

    fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
        false
    }

    fn index_is_live(&self, _window: &ResolvedPlace, _index: CapturedValue) -> bool {
        false
    }

    fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
        false
    }

    fn range_within_length(&self, _window: &ResolvedPlace, _range: CapturedRange) -> bool {
        false
    }

    fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
        false
    }
}

fn contract_index(ordinal: u32) -> CapturedValue {
    CapturedValue::new(
        CaptureId::SpellingDetermined,
        CapturedTerm::Binding(BindingId(ordinal)),
    )
}

/// Both signatures use parameter ordinals in the ordinary overlap judgment.
/// Positions retain identity but gain no assumed inequalities; the existing
/// structural/literal separations decide what the declared row cannot reach.
fn contract_effect_place(
    path: &CheckedStatePath,
    signature: &FunctionSignature,
) -> Option<ResolvedPlace> {
    let ordinal = |declaration| {
        signature
            .parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)
            .and_then(|index| u32::try_from(index).ok())
    };
    let steps = path
        .steps
        .iter()
        .map(|step| {
            Some(match step {
                CheckedEffectStep::Field(field) => PlaceStep::Field(*field),
                CheckedEffectStep::Deref => PlaceStep::Deref,
                CheckedEffectStep::Payload { variant, field } => PlaceStep::Payload {
                    variant: *variant,
                    field: *field,
                },
                CheckedEffectStep::Index(parameter) => {
                    PlaceStep::Index(contract_index(ordinal(*parameter)?))
                }
                CheckedEffectStep::Page(parameter) => {
                    PlaceStep::Page(contract_index(ordinal(*parameter)?))
                }
                CheckedEffectStep::Range { start, end } => PlaceStep::Range(CapturedRange {
                    start: contract_index(ordinal(*start)?),
                    end: contract_index(ordinal(*end)?),
                    all: false,
                }),
                CheckedEffectStep::Part(part) => PlaceStep::Part(*part),
                CheckedEffectStep::Measure(measure) => PlaceStep::Measure(*measure),
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(ResolvedPlace {
        root: PlaceRoot::Binding(BindingId(ordinal(path.root)?)),
        path: steps,
        atomic_aliases: Vec::new(),
    })
}

fn frame_datums<'a>(
    exit: &'a RelationDatum,
    entry: &RelationDatum,
) -> Option<(u32, &'a [GoalProjection])> {
    match (exit, entry) {
        (
            RelationDatum::Parameter {
                ordinal,
                projections,
                ty,
                denotation: ParameterDenotation::ExitState,
            },
            RelationDatum::Parameter {
                ordinal: entry_ordinal,
                projections: entry_projections,
                ty: entry_type,
                denotation: ParameterDenotation::EntryDatum,
            },
        ) if ordinal == entry_ordinal && projections == entry_projections && ty == entry_type => {
            Some((*ordinal, projections))
        }
        (RelationDatum::Measure(measure, exit), RelationDatum::Measure(entry_measure, entry))
            if measure == entry_measure
                && exit.projections == entry.projections
                && exit.ty == entry.ty =>
        {
            match (exit.root, entry.root) {
                (
                    PostconditionPlaceRoot::ExitParameter { ordinal },
                    PostconditionPlaceRoot::Parameter {
                        ordinal: entry_ordinal,
                    },
                ) if ordinal == entry_ordinal => Some((ordinal, &exit.projections)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn contract_postcondition_variables(
    signature: &FunctionSignature,
    selector: &InterfaceEnsures,
) -> Vec<ContractVariable> {
    signature
        .parameters
        .iter()
        .chain(signature.parameters.iter())
        .map(|parameter| ContractVariable {
            mode: parameter.mode,
            ty: parameter.ty,
        })
        .chain(
            signature
                .results
                .iter()
                .enumerate()
                .map(|(ordinal, result)| ContractVariable {
                    mode: result.mode,
                    // A routed ordinal's datum is the Ok payload, not the
                    // whole Result value declared at that ordinal [FN-9].
                    ty: if selector.selector.is_routed()
                        && usize::try_from(selector.ordinal).ok() == Some(ordinal)
                    {
                        selector.result_type
                    } else {
                        result.ty
                    },
                }),
        )
        .collect()
}

fn expanded_contract_goal(
    expression: &ExpandedClauseExpression,
    parameter_count: usize,
    frame: bool,
) -> Result<GoalExpression, CheckStop> {
    let parameter_count =
        u32::try_from(parameter_count).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
    Ok(match expression {
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Parameter {
            ordinal,
            projections,
            ty,
            denotation,
        }) => GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: if *denotation == ParameterDenotation::ExitState && !frame {
                parameter_count
                    .checked_add(*ordinal)
                    .ok_or(SemanticCompilerFailure::CounterOverflow)?
            } else {
                *ordinal
            },
            projections: projections.clone(),
            ty: *ty,
        }),
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Result {
            ordinal,
            projections,
            ty,
        }) => GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: parameter_count
                .checked_mul(2)
                .and_then(|base| base.checked_add(*ordinal))
                .ok_or(SemanticCompilerFailure::CounterOverflow)?,
            projections: projections.clone(),
            ty: *ty,
        }),
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::NamedConst {
            declaration,
            projections,
            ty,
            ..
        }) => GoalExpression::Datum(GoalDatum::NamedConst {
            declaration: *declaration,
            projections: projections.clone(),
            ty: *ty,
            admission: Default::default(),
        }),
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Literal { value, .. }) => {
            GoalExpression::Datum(GoalDatum::Literal(value.clone()))
        }
        ExpandedClauseExpression::Operation {
            row,
            type_arguments,
            const_arguments,
            result,
            arguments,
        } => GoalExpression::Operation {
            row: *row,
            type_arguments: type_arguments.clone(),
            const_arguments: const_arguments.clone(),
            result: *result,
            arguments: arguments
                .iter()
                .map(|argument| expanded_contract_goal(argument, parameter_count as usize, frame))
                .collect::<Result<Vec<_>, _>>()?,
        },
        ExpandedClauseExpression::InvalidSelectorUse { .. } => {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
    })
}

fn normalize_substituted_constants(expression: &mut ExpandedClauseExpression) {
    match expression {
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Literal { value, origin, .. }) => {
            if matches!(value.ty(), CheckedType::Integer(_))
                && matches!(
                    origin,
                    PostconditionConstantOrigin::ConstGeneric { .. }
                        | PostconditionConstantOrigin::GenericNumericIdentity { .. }
                )
            {
                *origin = PostconditionConstantOrigin::Literal;
            }
        }
        ExpandedClauseExpression::Operation { arguments, .. } => {
            for argument in arguments {
                normalize_substituted_constants(argument);
            }
        }
        ExpandedClauseExpression::Datum(_)
        | ExpandedClauseExpression::InvalidSelectorUse { .. } => {}
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// `signature`'s declaration with no parameter, clause or body.
    pub(in crate::semantic::check) fn declared(&self, signature: &FunctionSignature) -> Result<CheckedFunction, CheckStop> {
        let module = self
            .resolved
            .declaration(signature.declaration)
            .and_then(crate::DeclarationRecord::module)
            .unwrap_or(crate::ModuleId::BUNDLE_ROOT);
        Ok(CheckedFunction {
            result_nodes: signature
                .results
                .iter()
                .map(|result| Ok(self.tree.path(result.rtype)?.clone()))
                .collect::<Result<_, CheckStop>>()?,
            ..CheckedFunction::declared(signature.id, signature.declaration, module, &signature.name, signature.result)
        })
    }

    /// The body-less function one contract query or formation judgment
    /// runs in: its parameters are alpha-renamed contract datums, and its
    /// requirements are the hypothetical premise set, each with the clause
    /// places it forms.
    fn contract_hypothesis(
        &self,
        signature: &FunctionSignature,
        variables: &[ContractVariable],
        premises: Vec<(NodePath, GoalTemplate, Vec<CheckedExpression>)>,
    ) -> Result<CheckedFunction, CheckStop> {
        let parameters = variables
            .iter()
            .enumerate()
            .map(|(ordinal, variable)| {
                let ordinal =
                    u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
                Ok(CheckedParameter {
                    name: format!("contract_{ordinal}"),
                    declaration: DeclarationId::from_index(ordinal as usize)
                        .ok_or(SemanticCompilerFailure::CounterOverflow)?,
                    node_path: NodePath {
                        components: vec![ordinal],
                    },
                    binding: BindingId(ordinal),
                    mode: variable.mode,
                    ty: variable.ty,
                    range_element: None,
                })
            })
            .collect::<Result<Vec<_>, CheckStop>>()?;
        let mut requirements = Vec::with_capacity(premises.len());
        let mut requirement_places = Vec::with_capacity(premises.len());
        for (clause, template, places) in premises {
            requirements.push(CheckedRequirement {
                template,
                clause,
                subject: None,
            });
            requirement_places.push(places);
        }
        Ok(CheckedFunction {
            formal_hypothesis: true,
            symbol: signature.symbol.clone(),
            parameters,
            result_mode: signature.result_mode,
            requirements,
            held_parameters: signature.checked_held_parameters()?,
            requirement_places,
            ..self.declared(signature)?
        })
    }
}

impl<'unit> TypeContext<'unit> {
    /// [ENT-2, FN-8] a formal's block has an ordinary block's formation rules,
    /// so each requirement forms its places at the body entry of whatever
    /// function is bound to it, in the state holding the formal's requirements
    /// written before its clause, and their subscripts owe [OP-4] there. That
    /// state is the hypothetical premise set every [FN-4] query over these
    /// requirements establishes, so no query premise names a place whose
    /// subscripts nothing judged.
    fn judge_formal_requirement_places(
        &self,
        active: ActiveRules,
        signature: &FunctionSignature,
        requires: &[InterfaceRequirement],
    ) -> Result<(), CheckStop> {
        if requires
            .iter()
            .all(|requirement| requirement.places.is_empty())
        {
            return Ok(());
        }
        let variables = signature
            .parameters
            .iter()
            .map(|parameter| ContractVariable {
                mode: parameter.mode,
                ty: parameter.ty,
            })
            .collect::<Vec<_>>();
        let premises = requires
            .iter()
            .map(|requirement| {
                (
                    requirement.clause.clone(),
                    requirement.template.clone(),
                    requirement.places.clone(),
                )
            })
            .collect::<Vec<_>>();
        let mut function = self
            .declarations
            .contract_hypothesis(signature, &variables, premises)?;
        // A residual is read at the formal's own clause, so it names the
        // formal's own parameters rather than the alpha-renamed datums.
        for (parameter, formal) in function.parameters.iter_mut().zip(&signature.parameters) {
            parameter.name.clone_from(&formal.name);
        }
        self.form_function_obligation_records(&mut function)?;
        let entailment =
            self.with_contract_context(&function, |context| analyze_function(active, &function, context));
        function.entailment = entailment;
        self.entailment_rejection(&function)
    }
    /// One finite [FN-4] query over alpha-renamed declaration datums. The
    /// temporary checked function has no body and publishes no summary; its
    /// requirements are only the hypothetical premise set submitted to the
    /// ordinary S4/AUTO entry. A formal requirement premise's places were
    /// judged in this same premise state when the formal was formed
    /// [`Checker::judge_formal_requirement_places`], so the query forms none.
    fn contract_implication(
        &self,
        active: ActiveRules,
        signature: &FunctionSignature,
        variables: &[ContractVariable],
        premise_paths: &[NodePath],
        premises: &[GoalTemplate],
        goal: &GoalExpression,
    ) -> Result<FunctionEntailment, CheckStop> {
        if premise_paths.len() != premises.len() {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        let premises = premise_paths
            .iter()
            .zip(premises)
            .map(|(clause, template)| (clause.clone(), template.clone(), Vec::new()))
            .collect();
        let function = self
            .declarations
            .contract_hypothesis(signature, variables, premises)?;
        Ok(self.with_contract_context(&function, |context| {
            contract_implies(active, &function, context, goal)
        }))
    }
    /// Runs `query` in the declaration-only proof context of one contract
    /// hypothesis: no callee, contract query or verified summary is visible.
    pub(in crate::semantic::check) fn with_contract_context<ResultValue>(
        &self,
        function: &CheckedFunction,
        query: impl FnOnce(&EntailmentContext<'_>) -> ResultValue,
    ) -> ResultValue {
        let binding_names = function
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect::<Vec<_>>();
        let elements = &self.elements;
        let const_parameter_types = self.const_generic_types().collect();
        let copy_type_parameters = self.copy_type_parameters();
        let type_spellings = self.diagnostic_constant_type_spellings();
        let context = EntailmentContext {
            source_spellings: &self.source_spellings,
            postcondition_clauses: &self.postcondition_clauses,
            postcondition_sources: &self.postcondition_sources,
            type_spellings: &type_spellings,
            captured_places: &self.captured_places,
            // A contract hypothesis has no body and so no source condition.
            judge_conditions: false,
            declarations: self.declarations.resolved.declarations(),
            callees: &[],
            constants: &self.checked_constants,
            constant_ids: &self.constants,
            const_parameter_types: &const_parameter_types,
            copy_type_parameters: &copy_type_parameters,
            nominals: &self.nominals,
            elements,
            contract_queries: &[],
            verified_postconditions: &[],
            verified_postcondition_proofs: &[],
            component_postconditions: &[],
            binding_names: &binding_names,
        };
        query(&context)
    }
}
