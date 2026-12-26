//! Proof-only reads of callable contracts [EFF-5]. Formation reuses the
//! ordinary typed FN-8/FN-9/RANGE-1 clauses and TYPE-11 templates; no body,
//! runtime effect, reference invalidation or caller fact depends on these.

use super::relation_shadow::Shadow;
use super::requires::{ExpandedClauseDatum, ExpandedClauseExpression};
use super::*;
use crate::semantic::{RelationPlace, SemanticUnsupported, UnsupportedSemanticFeature};
use crate::semantic::kernel::invariant::limit::CarriedSet;
use crate::semantic::kernel::invariant::{Subject, carried_reads, positions};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Formed, Linear, Read, Root, Selected, Step, Version};
use crate::semantic::kernel::sources::contracts::{clause_reads, read_reads};
use crate::semantic::kernel::state::Types;
use crate::semantic::kernel::state::facts::relation_keys;
use crate::semantic::model::{CheckedCallOffset, CheckedCallStep, CheckedEffectStep, CheckedMeasure, IntegerType, MovedClause};
use crate::semantic::places::{CaptureId, CapturedTerm, CapturedValue, PlaceStep, ResolvedPlace};
use crate::semantic::range_facts::{
    CheckedRangeClause, CheckedRangePlace, CheckedRangeProjection, CheckedRangeRoot, CheckedRangeShape,
    CheckedRangeStep, CheckedRangeTerm,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ContractReadPath {
    pub(super) root: DeclarationId,
    pub(super) steps: Vec<ContractReadStep>,
    /// The stop of a clause only the new formation forms, where the read
    /// selects below `steps` at a position these steps cannot state:
    /// it is separated from a written place by its root or a field above that
    /// position, and otherwise the call returns this stop.
    pub(super) stop: Option<SemanticUnsupported>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ContractReadStep {
    /// Row selectors retain the same parameter substitution as EFF-1 paths.
    Row(CheckedEffectStep),
    /// Literal and const positions already have a captured value.
    Captured(PlaceStep),
    /// A projected parameter offset is substituted as one ordinary goal datum.
    Projected(GoalProjection),
    /// The selector's own relative read path, independent of its indexed base.
    FormalPath(crate::semantic::places::FormalOffsetId),
    /// A finite typed range position and the erased definition images its
    /// local roots can name, kept intact until caller substitution.
    Computed(CheckedRangeTerm, Vec<(BindingId, GoalExpression)>),
}

impl Checker<'_, '_> {
    /// All currently available signatures precede body checking, so forward
    /// and recursive calls see the same footprint. Operand-directed and
    /// formal signatures formed later use `contract_read_footprint` at a call.
    pub(super) fn collect_contract_reads(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let mut cursor = 0;
        let mut nominals = self.types.nominals.len();
        while cursor < self.types.view.functions.len() {
            let id = self.types.view.functions[cursor];
            let signature = self.types.signatures[id.0 as usize].clone();
            if self.types.nominals.len() != nominals {
                nominals = self.types.nominals.len();
                self.form_generic_invariants(check_context)?;
            }
            let reads = self.contract_reads_apart(check_context, &signature)?;
            self.types.signatures[id.0 as usize].contract_reads = Some(reads);
            cursor += 1;
        }
        Ok(())
    }

    pub(super) fn contract_read_footprint(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<Vec<ContractReadPath>, CheckStop> {
        if let Some(reads) = &signature.contract_reads {
            return Ok(reads.clone());
        }
        // The signature was formed after the unit's inventory, and so may an
        // instance of a generic struct one of its parameters holds.
        self.form_generic_invariants(check_context)?;
        self.contract_reads_apart(check_context, signature)
    }

    fn contract_reads_apart(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<Vec<ContractReadPath>, CheckStop> {
        // Contract formation owns ordinary body scratch (captures, anchors,
        // range clauses). Give it a separate frame, restoring the caller's
        // scratch on every result, including a source or capability failure.
        let saved = std::mem::take(self.body);
        let own = self
            .types
            .signatures
            .get(signature.id.0 as usize)
            .is_some_and(|own| own.node == signature.node);
        let result = if own {
            self.form_contract_read_footprint(check_context, signature)
        } else {
            // The contract of a formal, which a call through it judges by.
            self.formed_apart(signature, |checker, signature| {
                checker.form_contract_read_footprint(check_context, signature)
            })
            .map(|(reads, _)| reads)
        };
        *self.body = saved;
        result
    }

    fn form_contract_read_footprint(
        &mut self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
    ) -> Result<Vec<ContractReadPath>, CheckStop> {
        // [MSR-3] admits every entry former before the clauses that contain
        // it are formed, as the body check and formal contract formation do:
        // RANGE-1 forms a place from an entry former only once MSR-3 has
        // admitted it, and [DIAG-1] cites MSR-3, defined first, at the former.
        self.types.declarations.check_entry_formers(signature)?;
        let check_context = CheckContext {
            writing_module: self
                .types
                .declarations
                .resolved
                .declaration(signature.declaration)
                .and_then(crate::DeclarationRecord::module),
            ..*check_context
        };
        let context = FunctionContext {
            check_context: &check_context,
            function: signature,
        };
        let mut reads = Vec::new();
        let mut bindings = HashMap::new();
        let mut parameters = Vec::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            let binding = BindingId(
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            );
            let local = self.types.parameter_local(parameter, binding)?;
            if let Some(reference) = &local.reference {
                self.body.record_reference(binding, reference);
                self.body.note_anchor(binding, parameter.declaration);
            }
            bindings.insert(parameter.declaration, local);
            parameters.push(CheckedParameter {
                name: parameter.name.clone(),
                declaration: parameter.declaration,
                node_path: parameter.node_path.clone(),
                binding,
                mode: parameter.mode,
                ty: parameter.ty,
                range_element: parameter
                    .mode
                    .is_range()
                    .then(|| self.types.intern_element(parameter.ty))
                    .transpose()?,
            });
        }
        let mut next_binding = u32::try_from(parameters.len())
            .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        let mut next_loop = 0;
        let mut binding_names = parameters.iter().map(|p| p.name.clone()).collect();
        let mut counters = ControlCounters {
            next_binding: &mut next_binding,
            next_loop: &mut next_loop,
            binding_names: &mut binding_names,
        };
        let unsupplied_window = self.types.has_unsupplied_window_type_parameter(signature)?;
        if let Some(block) = self
            .types
            .declarations
            .tree
            .first_child_with(signature.node, Production::ContractBlock)?
            .filter(|_| !unsupplied_window)
        {
            let mut moved = Vec::new();
            let checked = self.check_requires(
                context,
                block,
                &mut bindings.clone(),
                &mut counters,
                &mut moved,
            )?;
            for requirement in checked.requirements {
                collect_goal(
                    &requirement.template.root,
                    signature,
                    ClauseState::Entry,
                    &mut reads,
                );
            }
            for clause in checked.range {
                collect_range_clause(
                    &clause,
                    signature,
                    &checked.definitions,
                    ClauseState::Entry,
                    &mut reads,
                );
            }
            let selectors = self.postcondition_selectors_for_signature(signature)?;
            for postcondition in self.check_range_postconditions(context, &selectors, &bindings, &mut moved)? {
                collect_range_clause(
                    &postcondition.clause,
                    signature,
                    &[],
                    ClauseState::Exit,
                    &mut reads,
                );
            }
            for selector in self
                .types
                .declarations
                .relation_postcondition_selectors(selectors)?
            {
                // The new checker's sources read a callee's postconditions
                // at a call checked before the callee's body: its relation
                // is kept in the unit's contract table here, with no record,
                // and with no rejection where the active formation expands it,
                // which the body's own check gives.
                let shadow = self.shadow_postcondition(context, &selector, &bindings).map(Shadow::unrecorded);
                let expanded = self.expand_postcondition_clause(
                    context,
                    &selector,
                    &mut bindings.clone(),
                    &mut counters,
                );
                let settled = match expanded {
                    Ok(expanded) => Some(expanded),
                    refused => self.postcondition_outcome(context, &selector, &bindings, (shadow, refused), &mut moved)?,
                };
                if let Some((expression, _)) = settled {
                    collect_expanded(&expression, signature, ClauseState::Exit, &mut reads);
                }
            }
            for clause in &moved {
                self.collect_moved_clause(clause, signature, &mut reads)?;
            }
        }
        // Both entry and published exit/result invariant clauses use the
        // existing TYPE-11 substitution. Owned result roots supply no
        // reference argument and therefore add no compared read.
        for requirement in self.implicit_type_invariant_requirements(signature)? {
            collect_goal(
                &requirement.template.root,
                signature,
                ClauseState::Entry,
                &mut reads,
            );
        }
        self.append_range_type_invariant_contracts(signature, &parameters)?;
        for clause in &self.body.range_facts.requirements {
            collect_range_clause(clause, signature, &[], ClauseState::Entry, &mut reads);
        }
        for postcondition in &self.body.range_facts.postconditions {
            collect_range_clause(
                &postcondition.clause,
                signature,
                &[],
                ClauseState::Exit,
                &mut reads,
            );
        }
        self.collect_carried(signature, &mut reads)?;
        reads.retain(|read| !reads_captured_length(signature, read));
        Ok(reads)
    }

    /// [INV-2, REL-3] under the draft's rules, the reads of each invariant the
    /// callee's reference parameters take that the active TYPE-11 clauses do
    /// not state: one a part of the referent or an element of the run carries,
    /// and one the active formation has no form of. A parameter the callee
    /// writes promises them again at the exit.
    fn collect_carried(
        &self,
        signature: &FunctionSignature,
        reads: &mut Vec<ContractReadPath>,
    ) -> Result<(), CheckStop> {
        if self.types.declarations.rule_set() != crate::RuleSet::Draft {
            return Ok(());
        }
        let promises = !self.supplied_definition(signature)?;
        let types = Types {
            nominals: &self.types.nominals,
            elements: &self.types.elements,
            derived_consts: &self.types.derived_consts,
            constants: &self.types.checked_constants,
        };
        let taken = positions::taken(signature.parameters.iter().map(|parameter| (parameter.mode, parameter.ty)));
        for (taken, parameter) in taken.zip(&signature.parameters) {
            if !taken.referent() {
                continue;
            }
            let set = self
                .types
                .contracts
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .carried(taken.owner, types);
            // A type over the limit is refused at this position [INV-2].
            let CarriedSet::Within(set) = &*set else {
                continue;
            };
            let subject = Subject {
                root: Root::Parameter(taken.ordinal),
                version: Version::AtPoint,
                referent: true,
            };
            let referent = match taken.owner {
                positions::Owner::Value(ty) => Selected::Value(ty),
                positions::Owner::Run(element) => Selected::Run(element),
            };
            let exit = promises && super::ensures::parameter_has_exit_state(signature, parameter);
            for carried in set {
                let node = &carried.invariant.node;
                if carried.path.is_empty()
                    && self.types.type_invariants.get(&carried.declaring).is_some_and(|formed| {
                        carried.invariant.range || formed.iter().any(|invariant| invariant.clause == *node)
                    })
                {
                    continue;
                }
                let mut formed = Vec::new();
                for read in carried_reads(carried, &subject) {
                    read_reads(&read, &mut formed);
                }
                for state in [ClauseState::Entry, ClauseState::Exit] {
                    if matches!(state, ClauseState::Exit) && !exit {
                        continue;
                    }
                    for read in &formed {
                        let (Root::Parameter(ordinal), [Step::Referent, steps @ ..]) =
                            (&read.root, read.steps.as_slice())
                        else {
                            continue;
                        };
                        let stated = self.stated_steps(signature, state, referent, steps)?;
                        let stop = if stated.whole || stated.widened {
                            None
                        } else {
                            Some(SemanticUnsupported {
                                feature: UnsupportedSemanticFeature::UnresolvedPlace,
                                node: self.types.declarations.node_location(node)?,
                            })
                        };
                        add_stopped_read(signature, *ordinal, stated.steps, stop, reads);
                    }
                }
            }
        }
        Ok(())
    }

    /// The reads of a clause only the new formation formed: each its relation
    /// names, each a subscript reads for its offset, and so on inward.
    fn collect_moved_clause(
        &self,
        clause: &MovedClause,
        signature: &FunctionSignature,
        reads: &mut Vec<ContractReadPath>,
    ) -> Result<(), CheckStop> {
        let state = match clause.place {
            RelationPlace::Postcondition => ClauseState::Exit,
            _ => ClauseState::Entry,
        };
        let mut formed = Vec::new();
        match &clause.relation {
            Formed::Plain(relation) => {
                let mut keys = Vec::new();
                relation_keys(relation, &mut keys);
                for key in &keys {
                    read_reads(key, &mut formed);
                }
            }
            Formed::Forall(clause) => formed = clause_reads(clause),
        }
        for subscript in &clause.subscripts {
            for (read, _) in &subscript.offset.terms {
                read_reads(read, &mut formed);
            }
        }
        // A subscript's base is selected from and not itself read, so it adds
        // only what its own subscripts read.
        for subscript in &clause.subscripts {
            let base = formed.len();
            read_reads(&subscript.base, &mut formed);
            formed.remove(base);
        }
        for read in &formed {
            let Root::Parameter(ordinal) = read.root else {
                continue;
            };
            let parameter = signature
                .parameters
                .get(ordinal as usize)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            // A reference itself, and a value parameter, contribute no read
            // of an argument's referent.
            let [Step::Referent, steps @ ..] = read.steps.as_slice() else {
                continue;
            };
            let referent = if parameter.mode.is_range() {
                Selected::Run(parameter.ty)
            } else {
                Selected::Value(parameter.ty)
            };
            let stated = self.stated_steps(signature, state, referent, steps)?;
            let stop = (!stated.whole && !stated.widened).then(|| clause.stop.clone());
            add_stopped_read(signature, ordinal, stated.steps, stop, reads);
        }
        Ok(())
    }

    /// `steps` below `selected` as the footprint states them, up to the first
    /// one it cannot.
    fn stated_steps(
        &self,
        signature: &FunctionSignature,
        state: ClauseState,
        mut selected: Selected,
        steps: &[Step],
    ) -> Result<StatedSteps, CheckStop> {
        let mut stated = StatedSteps {
            steps: Vec::new(),
            selected: None,
            whole: false,
            widened: false,
        };
        for step in steps {
            let (step, next) = match (step, selected) {
                (Step::Field(ordinal), Selected::Value(CheckedType::Nominal(nominal))) => {
                    match &self.types.nominal(nominal)?.kind {
                        CheckedNominalKind::Box { content, .. } => {
                            (CheckedEffectStep::Deref, Selected::Value(content.read()))
                        }
                        CheckedNominalKind::Struct { fields } => {
                            let Some(field) = fields.get(*ordinal as usize) else {
                                return Ok(stated);
                            };
                            (CheckedEffectStep::Field(*ordinal), Selected::Value(field.ty))
                        }
                        _ => return Ok(stated),
                    }
                }
                (Step::Payload { variant, field }, Selected::Value(CheckedType::Nominal(nominal))) => {
                    let CheckedNominalKind::Enum { variants } = &self.types.nominal(nominal)?.kind else {
                        return Ok(stated);
                    };
                    let Some(payload) = variants
                        .iter()
                        .find(|candidate| candidate.tag == *variant)
                        .and_then(|variant| variant.fields.get(*field as usize))
                    else {
                        return Ok(stated);
                    };
                    (
                        CheckedEffectStep::Payload {
                            variant: *variant,
                            field: *field,
                        },
                        Selected::Value(payload.ty),
                    )
                }
                (Step::Pages, Selected::Value(ty)) => {
                    let Some(element) = ty.storage_element() else {
                        return Ok(stated);
                    };
                    // A page selector is its own step of a path.
                    selected = Selected::Pages(self.types.element_type(element)?);
                    continue;
                }
                (Step::Index(offset), base) => {
                    let (page, element) = match base {
                        Selected::Run(element) => (false, Selected::Value(element)),
                        Selected::Pages(element) => (true, Selected::Run(element)),
                        Selected::Value(ty) => {
                            let Some(element) = ty.storage_element() else {
                                return Ok(stated);
                            };
                            let element = self.types.element_type(element)?;
                            let element = match ty {
                                CheckedType::Segments { .. } => Selected::Run(element),
                                _ => Selected::Value(element),
                            };
                            (false, element)
                        }
                        Selected::Holder { .. } => return Ok(stated),
                    };
                    let Some(position) = self.stated_position(signature, state, offset, page)? else {
                        stated.widened = state.widens_position(names_bound(offset), false);
                        return Ok(stated);
                    };
                    stated.steps.push(position);
                    selected = element;
                    continue;
                }
                // A measure ends a path, and a variant's number or an
                // identity reads the whole value it is written on.
                (Step::Measure(measure), _) => {
                    stated.steps.push(ContractReadStep::Row(CheckedEffectStep::Measure(*measure)));
                    stated.whole = true;
                    return Ok(stated);
                }
                (Step::Tag | Step::WholeSelection, _) => {
                    stated.whole = true;
                    return Ok(stated);
                }
                (Step::Referent | Step::Field(_) | Step::Payload { .. } | Step::Pages, _) => return Ok(stated),
            };
            stated.steps.push(ContractReadStep::Row(step));
            selected = next;
        }
        stated.selected = Some(selected);
        stated.whole = true;
        Ok(stated)
    }

    /// The position `offset` selects, where the footprint states it with its
    /// value at the call: a literal, a const generic or a value parameter, and
    /// in a requirement, which reads the state at the call, an integer below a
    /// parameter, or a measure there, at positions stated in the same way. A
    /// sum of reads, a payload and a position below a page are not stated.
    fn stated_position(
        &self,
        signature: &FunctionSignature,
        state: ClauseState,
        offset: &Linear<Read>,
        page: bool,
    ) -> Result<Option<ContractReadStep>, CheckStop> {
        let captured = |term| {
            let value = CapturedValue::new(CaptureId::ValueDetermined, term);
            ContractReadStep::Captured(if page { PlaceStep::Page(value) } else { PlaceStep::Index(value) })
        };
        let read = match offset.terms.as_slice() {
            [] => {
                return Ok(offset
                    .constant
                    .small()
                    .and_then(|value| u64::try_from(value).ok())
                    .map(|value| captured(CapturedTerm::Literal(value))));
            }
            [(read, coefficient)] if *coefficient == Num::ONE && offset.constant.is_zero() => read,
            _ => return Ok(None),
        };
        let ordinal = match read.root {
            Root::ConstGeneric(declaration, _) => return Ok(Some(captured(CapturedTerm::Const(declaration)))),
            Root::Parameter(ordinal) => ordinal,
            _ => return Ok(None),
        };
        let parameter = signature
            .parameters
            .get(ordinal as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let (selected, steps) = match (parameter.mode, read.steps.as_slice()) {
            (CheckedMode::Own, []) => {
                return Ok(Some(ContractReadStep::Row(if page {
                    CheckedEffectStep::Page(parameter.declaration)
                } else {
                    CheckedEffectStep::Index(parameter.declaration)
                })));
            }
            (CheckedMode::Own, steps) | (CheckedMode::Reference, [Step::Referent, steps @ ..]) => {
                (Selected::Value(parameter.ty), steps)
            }
            (mode, [Step::Referent, steps @ ..]) if mode.is_range() => (Selected::Run(parameter.ty), steps),
            _ => return Ok(None),
        };
        if state.widens_position(false, false) {
            return Ok(None);
        }
        let stated = self.stated_steps(signature, state, selected, steps)?;
        let Some(Selected::Value(ty @ CheckedType::Integer(_))) = stated.selected else {
            let measured = stated.whole
                && matches!(stated.steps.last(), Some(ContractReadStep::Row(CheckedEffectStep::Measure(_))));
            return Ok((measured && !page)
                .then(|| self.computed_position(signature, ordinal, &stated.steps, IntegerType::U64))
                .flatten());
        };
        let mut path = Vec::with_capacity(stated.steps.len());
        for step in &stated.steps {
            path.push(match step {
                ContractReadStep::Row(CheckedEffectStep::Field(field)) => PlaceStep::Field(*field),
                ContractReadStep::Row(CheckedEffectStep::Deref) => PlaceStep::Deref,
                ContractReadStep::Row(CheckedEffectStep::Payload { variant, field }) => PlaceStep::Payload {
                    variant: *variant,
                    field: *field,
                },
                _ => {
                    let CheckedType::Integer(integer) = ty else {
                        return Ok(None);
                    };
                    return Ok((!page)
                        .then(|| self.computed_position(signature, ordinal, &stated.steps, integer))
                        .flatten());
                }
            });
        }
        let place = self.types.captured_places.intern_formal(path);
        Ok(Some(ContractReadStep::Projected(if page {
            GoalProjection::FormalPlacePage { ordinal, place, ty }
        } else {
            GoalProjection::FormalPlaceSubscript { ordinal, place, ty }
        })))
    }
}

impl Checker<'_, '_> {
    /// The position given by the integer of type `element` that `steps` select
    /// below the parameter `ordinal`, in the form a range clause's positions
    /// have.
    fn computed_position(
        &self,
        signature: &FunctionSignature,
        ordinal: u32,
        steps: &[ContractReadStep],
        element: IntegerType,
    ) -> Option<ContractReadStep> {
        let below = |ordinal: u32| CheckedRangePlace {
            root: CheckedRangeRoot::Binding(BindingId(ordinal)),
            path: if signature.parameters[ordinal as usize].mode.is_reference() {
                vec![CheckedRangeStep::Referent]
            } else {
                Vec::new()
            },
            fixed_length: None,
        };
        let selected = |place, indices, projection, element| CheckedRangeTerm::Read {
            place,
            shape: CheckedRangeShape::Run,
            indices,
            projection,
            element,
            implicit_indices: Vec::new(),
            guarded_from: None,
        };
        let mut indices = Vec::new();
        let mut projection = Vec::with_capacity(steps.len());
        for step in steps {
            let index = match step {
                ContractReadStep::Row(CheckedEffectStep::Field(field)) => {
                    projection.push(CheckedRangeProjection::Field(*field));
                    continue;
                }
                ContractReadStep::Row(CheckedEffectStep::Deref) => {
                    projection.push(CheckedRangeProjection::BoxContent);
                    continue;
                }
                ContractReadStep::Row(CheckedEffectStep::Measure(measure)) => {
                    projection.push(CheckedRangeProjection::Measure(*measure));
                    continue;
                }
                ContractReadStep::Row(CheckedEffectStep::Index(declaration)) => {
                    let parameter = signature.parameters.iter().position(|one| one.declaration == *declaration)?;
                    CheckedRangeTerm::Value(CheckedRangeRoot::Binding(BindingId(u32::try_from(parameter).ok()?)))
                }
                ContractReadStep::Captured(PlaceStep::Index(at)) => match at.term {
                    CapturedTerm::Literal(value) => CheckedRangeTerm::Constant(i128::from(value)),
                    CapturedTerm::Const(declaration) => CheckedRangeTerm::ConstGeneric {
                        declaration,
                        ty: IntegerType::U64,
                    },
                    _ => return None,
                },
                ContractReadStep::Projected(GoalProjection::FormalPlaceSubscript {
                    ordinal,
                    place,
                    ty: CheckedType::Integer(element),
                }) => {
                    let path = self
                        .types
                        .captured_places
                        .formal(*place)
                        .into_iter()
                        .map(|step| match step {
                            PlaceStep::Field(field) => Some(CheckedRangeProjection::Field(field)),
                            PlaceStep::Deref => Some(CheckedRangeProjection::BoxContent),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    selected(below(*ordinal), Vec::new(), path, *element)
                }
                ContractReadStep::Computed(term, definitions) if definitions.is_empty() => term.clone(),
                _ => return None,
            };
            projection.push(CheckedRangeProjection::Index(u32::try_from(indices.len()).ok()?));
            indices.push(index);
        }
        Some(ContractReadStep::Computed(
            selected(below(ordinal), indices, projection, element),
            Vec::new(),
        ))
    }

    /// The value the position `term` holds, a place of `signature`'s own
    /// parameters, whose bindings are their ordinals: what a rejection spells
    /// it by. `None` for a position no one place holds.
    pub(super) fn position_place(&self, term: &CheckedRangeTerm) -> Option<CapturedValue> {
        let term = match term {
            CheckedRangeTerm::Constant(value) => CapturedTerm::Literal(u64::try_from(*value).ok()?),
            CheckedRangeTerm::ConstGeneric { declaration, .. } => CapturedTerm::Const(*declaration),
            CheckedRangeTerm::Value(CheckedRangeRoot::Binding(binding)) => CapturedTerm::Binding(*binding),
            CheckedRangeTerm::Read { place, indices, projection, .. }
                if place.path.iter().all(|step| *step == CheckedRangeStep::Referent) =>
            {
                let CheckedRangeRoot::Binding(binding) = place.root else {
                    return None;
                };
                // The subscripts the projection does not number come first.
                let numbered = projection.iter().filter(|step| matches!(step, CheckedRangeProjection::Index(_))).count();
                let mut path = indices
                    .iter()
                    .take(indices.len().checked_sub(numbered)?)
                    .map(|index| self.position_place(index).map(PlaceStep::Index))
                    .collect::<Option<Vec<_>>>()?;
                for step in projection {
                    path.push(match step {
                        CheckedRangeProjection::Field(field) => PlaceStep::Field(*field),
                        CheckedRangeProjection::BoxContent => PlaceStep::Deref,
                        CheckedRangeProjection::Measure(measure) => PlaceStep::Measure(*measure),
                        CheckedRangeProjection::Payload { variant, field, .. } => PlaceStep::Payload {
                            variant: *variant,
                            field: *field,
                        },
                        CheckedRangeProjection::Index(index) => {
                            PlaceStep::Index(self.position_place(indices.get(*index as usize)?)?)
                        }
                        CheckedRangeProjection::Tag(_) | CheckedRangeProjection::WholeElement => return None,
                    });
                }
                let mut read = ResolvedPlace::binding(binding);
                read.path = path;
                CapturedTerm::Place(self.types.captured_places.intern(read))
            }
            _ => return None,
        };
        Some(CapturedValue::new(CaptureId::ValueDetermined, term))
    }
}

/// [EFF-5] whether `read` is of the length of a range-reference parameter. Its
/// formation captured that length [REF-4], so no write changes it and the read
/// is of no place.
fn reads_captured_length(signature: &FunctionSignature, read: &ContractReadPath) -> bool {
    matches!(
        read.steps.as_slice(),
        [ContractReadStep::Row(CheckedEffectStep::Measure(CheckedMeasure::Length))]
    ) && signature
        .parameters
        .iter()
        .any(|parameter| parameter.declaration == read.root && parameter.mode.is_range())
}

/// Whether `offset` reads a bound variable, in a term or below one.
fn names_bound(offset: &Linear<Read>) -> bool {
    let mut reads = Vec::new();
    for (read, _) in &offset.terms {
        read_reads(read, &mut reads);
    }
    reads.iter().any(|read| matches!(read.root, Root::Bound(_)))
}

/// The steps of one read of a clause only the new formation formed, as the
/// footprint states them.
struct StatedSteps {
    steps: Vec<ContractReadStep>,
    /// What every step together selects, where they are all stated and none
    /// ends the path.
    selected: Option<Selected>,
    /// Whether the steps state the whole read.
    whole: bool,
    /// Whether the steps end before a position the footprint widens, so that
    /// they state all it reads [EFF-5].
    widened: bool,
}

fn add_read(
    signature: &FunctionSignature,
    ordinal: u32,
    steps: Vec<ContractReadStep>,
    reads: &mut Vec<ContractReadPath>,
) {
    add_stopped_read(signature, ordinal, steps, None, reads);
}

fn add_stopped_read(
    signature: &FunctionSignature,
    ordinal: u32,
    steps: Vec<ContractReadStep>,
    stop: Option<SemanticUnsupported>,
    reads: &mut Vec<ContractReadPath>,
) {
    let Some(parameter) = signature
        .parameters
        .get(ordinal as usize)
        .filter(|parameter| parameter.mode.is_reference())
    else {
        return;
    };
    let read = ContractReadPath {
        root: parameter.declaration,
        steps,
        stop,
    };
    if !reads.contains(&read) {
        reads.push(read);
    }
}

fn ordinary_read(
    signature: &FunctionSignature,
    ordinal: u32,
    projections: &[GoalProjection],
    state: ClauseState,
    reads: &mut Vec<ContractReadPath>,
) {
    if let Some(path) = ordinary_steps(signature, ordinal, projections, state) {
        add_read(signature, ordinal, path.steps, reads);
    }
    ordinary_selector_reads(signature, projections, reads);
}

fn ordinary_selector_reads(
    signature: &FunctionSignature,
    projections: &[GoalProjection],
    reads: &mut Vec<ContractReadPath>,
) {
    // Offset evaluation reads its own referent even when the indexed base
    // is an owned parameter and contributes no reference argument read.
    for projection in projections {
        if let GoalProjection::FormalPlaceSubscript { ordinal, place, .. }
        | GoalProjection::FormalPlacePage { ordinal, place, .. } = projection
        {
            add_read(
                signature,
                *ordinal,
                vec![ContractReadStep::FormalPath(*place)],
                reads,
            );
        }
    }
}

/// Widening ends a path: no later field, measure or index can narrow the
/// whole run that the position contributes to the footprint [EFF-5].
struct ReadSteps {
    steps: Vec<ContractReadStep>,
    widened: bool,
}

fn ordinary_steps(
    signature: &FunctionSignature,
    ordinal: u32,
    projections: &[GoalProjection],
    state: ClauseState,
) -> Option<ReadSteps> {
    signature
        .parameters
        .get(ordinal as usize)
        .filter(|parameter| parameter.mode.is_reference())?;
    // The formal's first caret denotes the referent the actual already
    // names; further Deref projections denote owned Box contents.
    let projections = if matches!(projections.first(), Some(GoalProjection::Deref)) {
        &projections[1..]
    } else {
        // A bare reference holder supplies no observation of its referent.
        return None;
    };
    let mut path = ReadSteps {
        steps: Vec::new(),
        widened: false,
    };
    for projection in projections {
        // Ordinary clause positions have neither bound nor result roots.
        // Only whole value parameters and constants are call values; a
        // field of a value parameter is still a projected position [EFF-5].
        let call_value = match projection {
            GoalProjection::FormalPlaceSubscript { .. }
            | GoalProjection::FormalPlacePage { .. } => Some(false),
            GoalProjection::FormalSubscript { ordinal }
            | GoalProjection::FormalPage { ordinal } => {
                Some(signature.parameters[*ordinal as usize].mode == CheckedMode::Own)
            }
            GoalProjection::Subscript(value) | GoalProjection::Page(value) => Some(matches!(
                value.term,
                CapturedTerm::Literal(_) | CapturedTerm::Const(_)
            )),
            GoalProjection::Range(range) => Some([range.start, range.end].iter().all(|value| {
                matches!(value.term, CapturedTerm::Literal(_) | CapturedTerm::Const(_))
            })),
            _ => None,
        };
        if call_value.is_some_and(|call_value| state.widens_position(false, call_value)) {
            path.widened = true;
            break;
        }
        path.steps.push(match *projection {
            GoalProjection::Deref => ContractReadStep::Row(CheckedEffectStep::Deref),
            GoalProjection::Field(field) => ContractReadStep::Row(CheckedEffectStep::Field(field)),
            GoalProjection::Payload { variant, field } => {
                ContractReadStep::Row(CheckedEffectStep::Payload { variant, field })
            }
            GoalProjection::Measure(measure) => {
                ContractReadStep::Row(CheckedEffectStep::Measure(measure))
            }
            GoalProjection::FormalSubscript { ordinal } => ContractReadStep::Row(
                CheckedEffectStep::Index(signature.parameters[ordinal as usize].declaration),
            ),
            GoalProjection::FormalPage { ordinal } => ContractReadStep::Row(
                CheckedEffectStep::Page(signature.parameters[ordinal as usize].declaration),
            ),
            projection @ (GoalProjection::FormalPlaceSubscript { .. }
            | GoalProjection::FormalPlacePage { .. }) => ContractReadStep::Projected(projection),
            projection => ContractReadStep::Captured(projection.place_step()),
        });
    }
    Some(path)
}

fn collect_goal(
    expression: &GoalExpression,
    signature: &FunctionSignature,
    state: ClauseState,
    reads: &mut Vec<ContractReadPath>,
) {
    match expression {
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal,
            projections,
            ..
        }) => ordinary_read(signature, *ordinal, projections, state, reads),
        GoalExpression::Operation { row, arguments, .. } => {
            // A measure operation observes one descriptor word of its
            // operand. Recursing into the operand datum instead would
            // record the whole referent and lose the MSR-2 separation from
            // its elements. Preserve every field and offset of that datum.
            if let Some(measure) = operation_measure(*row)
                && let [
                    GoalExpression::Datum(GoalDatum::Parameter {
                        ordinal,
                        projections,
                        ..
                    }),
                ] = arguments.as_slice()
            {
                ordinary_measure_read(signature, *ordinal, projections, measure, state, reads);
                return;
            }
            for argument in arguments {
                collect_goal(argument, signature, state, reads);
            }
        }
        _ => {}
    }
}

fn collect_expanded(
    expression: &ExpandedClauseExpression,
    signature: &FunctionSignature,
    state: ClauseState,
    reads: &mut Vec<ContractReadPath>,
) {
    match expression {
        ExpandedClauseExpression::Datum(ExpandedClauseDatum::Parameter {
            ordinal,
            projections,
            ..
        }) => ordinary_read(signature, *ordinal, projections, state, reads),
        ExpandedClauseExpression::Operation { row, arguments, .. } => {
            if let Some(measure) = operation_measure(*row)
                && let [
                    ExpandedClauseExpression::Datum(ExpandedClauseDatum::Parameter {
                        ordinal,
                        projections,
                        ..
                    }),
                ] = arguments.as_slice()
            {
                ordinary_measure_read(signature, *ordinal, projections, measure, state, reads);
                return;
            }
            for argument in arguments {
                collect_expanded(argument, signature, state, reads);
            }
        }
        _ => {}
    }
}

fn operation_measure(row: GoalOperation) -> Option<CheckedMeasure> {
    match row {
        GoalOperation::ArrayMeasure { measure, .. }
        | GoalOperation::BufferMeasure { measure, .. }
        | GoalOperation::ContainerMeasure { measure, .. } => Some(measure),
        _ => None,
    }
}

fn ordinary_measure_read(
    signature: &FunctionSignature,
    ordinal: u32,
    projections: &[GoalProjection],
    measure: CheckedMeasure,
    state: ClauseState,
    reads: &mut Vec<ContractReadPath>,
) {
    let mut projections = projections.to_vec();
    projections.push(GoalProjection::Measure(measure));
    ordinary_read(signature, ordinal, &projections, state, reads);
}

/// The clause a read belongs to, which fixes the state its positions
/// read [EFF-5]. A requirement reads the call-entry state the caller
/// instantiates; a postcondition reads the state its return leaves
/// [RANGE-1, FN-9], which the call entry does not determine.
#[derive(Clone, Copy)]
enum ClauseState {
    Entry,
    Exit,
}

impl ClauseState {
    /// [EFF-5] one retention rule for ordinary and quantified positions.
    fn widens_position(self, bound_or_result: bool, call_value: bool) -> bool {
        bound_or_result || (matches!(self, Self::Exit) && !call_value)
    }
}

/// What forming one range clause's reads needs besides its terms.
#[derive(Clone, Copy)]
struct RangeReads<'a> {
    signature: &'a FunctionSignature,
    definitions: &'a [(BindingId, GoalExpression)],
    state: ClauseState,
}

fn collect_range_clause(
    clause: &CheckedRangeClause,
    signature: &FunctionSignature,
    definitions: &[(BindingId, GoalExpression)],
    state: ClauseState,
    reads: &mut Vec<ContractReadPath>,
) {
    let context = RangeReads {
        signature,
        definitions,
        state,
    };
    for read in &clause.contract_reads {
        collect_range_term(read, context, reads);
    }
    for binder in &clause.binders {
        collect_range_term(&binder.start, context, reads);
        collect_range_term(&binder.end, context, reads);
    }
    for relation in clause.guards.iter().chain(&clause.conclusions) {
        collect_range_term(&relation.left, context, reads);
        collect_range_term(&relation.right, context, reads);
    }
}

fn range_base(
    place: &CheckedRangePlace,
    context: RangeReads<'_>,
    reads: &mut Vec<ContractReadPath>,
) -> Option<(u32, ReadSteps)> {
    let RangeReads {
        signature,
        definitions,
        state,
    } = context;
    // An entry-state root reads the same parameter storage at call entry
    // [MSR-3, RANGE-1], so it joins the footprint as that parameter's read.
    let (CheckedRangeRoot::Binding(binding) | CheckedRangeRoot::Entry(binding)) = place.root else {
        return None;
    };
    let (ordinal, mut path) =
        if let Some((_, expression)) = definitions.iter().find(|(id, _)| *id == binding) {
            // A copy definition is erased, so a projection of that definition
            // observes the projected original place, not the complete copied
            // aggregate. Its expanded datum already carries the formal caret.
            let GoalExpression::Datum(GoalDatum::Parameter {
                ordinal,
                projections,
                ..
            }) = expression
            else {
                return None;
            };
            ordinary_selector_reads(signature, projections, reads);
            (
                *ordinal,
                ordinary_steps(signature, *ordinal, projections, state)?,
            )
        } else {
            (
                binding.0,
                ReadSteps {
                    steps: Vec::new(),
                    widened: false,
                },
            )
        };
    if !path.widened {
        path.steps.extend(place.path.iter().filter_map(|step| match step {
            CheckedRangeStep::Referent => None,
            CheckedRangeStep::Field(field) => {
                Some(ContractReadStep::Row(CheckedEffectStep::Field(*field)))
            }
            CheckedRangeStep::BoxContent => Some(ContractReadStep::Row(CheckedEffectStep::Deref)),
        }));
    }
    Some((ordinal, path))
}

fn has_bound(term: &CheckedRangeTerm) -> bool {
    match term {
        CheckedRangeTerm::Bound(_) => true,
        CheckedRangeTerm::Sum { terms, .. } => terms.iter().any(|(_, term)| has_bound(term)),
        CheckedRangeTerm::Read { indices, .. }
        | CheckedRangeTerm::ValueProjection { indices, .. } => indices.iter().any(has_bound),
        CheckedRangeTerm::SegmentLength { segment, .. } => has_bound(segment),
        _ => false,
    }
}

/// A position whose value the call fixes without reading storage: literals,
/// constants and value parameters combined by arithmetic.
fn call_value(term: &CheckedRangeTerm, signature: &FunctionSignature) -> bool {
    match term {
        CheckedRangeTerm::Constant(_) | CheckedRangeTerm::ConstGeneric { .. } => true,
        CheckedRangeTerm::Value(CheckedRangeRoot::Binding(binding)) => signature
            .parameters
            .get(binding.0 as usize)
            .is_some_and(|parameter| !parameter.mode.is_reference()),
        CheckedRangeTerm::Sum { terms, .. } => {
            terms.iter().all(|(_, term)| call_value(term, signature))
        }
        _ => false,
    }
}

/// Whether a position widens its read to the whole run there [EFF-5]: it
/// depends on a clause-bound variable or the result, which no call fixes, or
/// it lies in a postcondition and is not a call value, since a postcondition
/// reads the state its return leaves.
/// Every remaining position is kept with its value at the call.
fn widens(term: &CheckedRangeTerm, context: RangeReads<'_>) -> bool {
    context.state.widens_position(
        has_bound(term) || has_result(term),
        call_value(term, context.signature),
    )
}

fn range_position(term: &CheckedRangeTerm, context: RangeReads<'_>) -> ContractReadStep {
    let captured = match term {
        CheckedRangeTerm::Constant(value) => u64::try_from(*value).ok().map(CapturedTerm::Literal),
        CheckedRangeTerm::ConstGeneric { declaration, .. } => {
            Some(CapturedTerm::Const(*declaration))
        }
        CheckedRangeTerm::Value(CheckedRangeRoot::Binding(binding)) => {
            if let Some(parameter) = context.signature.parameters.get(binding.0 as usize) {
                return ContractReadStep::Row(CheckedEffectStep::Index(parameter.declaration));
            }
            None
        }
        _ => None,
    };
    match captured {
        Some(term) => ContractReadStep::Captured(PlaceStep::Index(CapturedValue::new(
            CaptureId::ValueDetermined,
            term,
        ))),
        None => ContractReadStep::Computed(term.clone(), context.definitions.to_vec()),
    }
}

fn collect_range_term(
    term: &CheckedRangeTerm,
    context: RangeReads<'_>,
    reads: &mut Vec<ContractReadPath>,
) {
    let RangeReads {
        signature,
        definitions,
        ..
    } = context;
    match term {
        CheckedRangeTerm::Value(CheckedRangeRoot::Binding(binding)) => {
            if let Some((_, expression)) = definitions.iter().find(|(id, _)| id == binding) {
                collect_goal(expression, signature, context.state, reads);
            }
        }
        CheckedRangeTerm::Sum { terms, .. } => {
            for (_, term) in terms {
                collect_range_term(term, context, reads);
            }
        }
        CheckedRangeTerm::Measure { place, measure, .. } => {
            if let Some((ordinal, mut path)) = range_base(place, context, reads) {
                if !path.widened {
                    path.steps
                        .push(ContractReadStep::Row(CheckedEffectStep::Measure(*measure)));
                }
                add_read(signature, ordinal, path.steps, reads);
            }
        }
        CheckedRangeTerm::SegmentLength { place, segment } => {
            collect_range_term(segment, context, reads);
            if let Some((ordinal, mut path)) = range_base(place, context, reads) {
                if !path.widened && !widens(segment, context) {
                    path.steps.push(range_position(segment, context));
                    path.steps
                        .push(ContractReadStep::Row(CheckedEffectStep::Measure(
                            CheckedMeasure::Length,
                        )));
                }
                add_read(signature, ordinal, path.steps, reads);
            }
        }
        CheckedRangeTerm::Read {
            place,
            indices,
            projection,
            ..
        } => {
            collect_range_projection(place, indices, projection, context, reads);
        }
        CheckedRangeTerm::ValueProjection {
            root,
            indices,
            projection,
            ..
        } => {
            let place = CheckedRangePlace {
                root: *root,
                path: Vec::new(),
                fixed_length: None,
            };
            collect_range_projection(&place, indices, projection, context, reads);
        }
        _ => {}
    }
}

fn collect_range_projection(
    place: &CheckedRangePlace,
    indices: &[CheckedRangeTerm],
    projection: &[CheckedRangeProjection],
    context: RangeReads<'_>,
    reads: &mut Vec<ContractReadPath>,
) {
    for index in indices {
        collect_range_term(index, context, reads);
    }
    if let Some((ordinal, base)) = range_base(place, context, reads) {
        if base.widened {
            add_read(context.signature, ordinal, base.steps, reads);
            return;
        }
        let mut steps = base.steps;
        let mut widened = false;
        // A run has one outer index; Segments has two. Remaining
        // indices occur in the owned projection below that element.
        let nested = projection
            .iter()
            .filter(|p| matches!(p, CheckedRangeProjection::Index(_)))
            .count();
        for index in indices.iter().take(indices.len().saturating_sub(nested)) {
            if widens(index, context) {
                widened = true;
                break;
            }
            steps.push(range_position(index, context));
        }
        if !widened {
            for projection in projection {
                match *projection {
                    CheckedRangeProjection::Index(index) => {
                        let term = &indices[index as usize];
                        if widens(term, context) {
                            break;
                        }
                        steps.push(range_position(term, context));
                    }
                    CheckedRangeProjection::Field(field) => {
                        steps.push(ContractReadStep::Row(CheckedEffectStep::Field(field)))
                    }
                    CheckedRangeProjection::BoxContent => {
                        steps.push(ContractReadStep::Row(CheckedEffectStep::Deref))
                    }
                    CheckedRangeProjection::Measure(measure) => {
                        steps.push(ContractReadStep::Row(CheckedEffectStep::Measure(measure)))
                    }
                    CheckedRangeProjection::Payload { variant, field, .. } => {
                        steps.push(ContractReadStep::Row(CheckedEffectStep::Payload {
                            variant,
                            field,
                        }))
                    }
                    // A tag and an `unchanged` whole-selection identity
                    // read the complete selected element [RANGE-1].
                    CheckedRangeProjection::Tag(_) | CheckedRangeProjection::WholeElement => break,
                }
            }
        }
        add_read(context.signature, ordinal, steps, reads);
    }
}

/// The fixed arithmetic image of an erased range position, retaining the
/// existing goal identities. This is proof data, never an evaluated operand.
pub(super) fn range_term_goal(
    term: &CheckedRangeTerm,
    signature: &FunctionSignature,
    definitions: &[(BindingId, GoalExpression)],
    call: NodeId,
    position: &mut u32,
    pending: &mut Vec<(CapturedValue, GoalExpression)>,
) -> Option<GoalExpression> {
    use crate::semantic::model::{CheckedIntegerOperation as Op, IntegerType};
    let integer = CheckedType::Integer(IntegerType::U64);
    let operation = |operation, arguments| GoalExpression::Operation {
        row: GoalOperation::Integer {
            operation,
            operand_type: integer,
        },
        type_arguments: Vec::new(),
        const_arguments: Vec::new(),
        result: integer,
        arguments,
    };
    let datum = |root: CheckedRangeRoot, mut projections: Vec<GoalProjection>, ty| {
        let CheckedRangeRoot::Binding(binding) = root else {
            return None;
        };
        if let Some((_, expression)) = definitions.iter().find(|(id, _)| *id == binding) {
            let mut image = expression.clone();
            for projection in projections {
                image = image.with_projection(projection, ty)?;
            }
            return Some(image);
        }
        let parameter = signature.parameters.get(binding.0 as usize)?;
        if parameter.mode.is_reference()
            && !matches!(projections.first(), Some(GoalProjection::Deref))
        {
            projections.insert(0, GoalProjection::Deref);
        }
        Some(GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: binding.0,
            projections,
            ty,
        }))
    };
    match term {
        CheckedRangeTerm::Constant(value) => Some(range_constant_goal(*value)),
        CheckedRangeTerm::ConstGeneric { declaration, ty } => Some(GoalExpression::Datum(
            GoalDatum::Literal(CheckedValue::ConstGeneric {
                declaration: *declaration,
                ty: *ty,
            }),
        )),
        CheckedRangeTerm::Value(root) => {
            let CheckedRangeRoot::Binding(binding) = root else {
                return None;
            };
            if let Some((_, expression)) = definitions.iter().find(|(id, _)| id == binding) {
                return Some(expression.clone());
            }
            datum(
                *root,
                Vec::new(),
                signature.parameters.get(binding.0 as usize)?.ty,
            )
        }
        CheckedRangeTerm::ValueProjection {
            root,
            indices,
            projection: suffix,
            element,
        } => {
            let mut path = Vec::new();
            let nested = suffix
                .iter()
                .filter(|p| matches!(p, CheckedRangeProjection::Index(_)))
                .count();
            for index in indices.iter().take(indices.len().checked_sub(nested)?) {
                path.push(range_index_projection(
                    index,
                    signature,
                    definitions,
                    call,
                    position,
                    pending,
                )?);
            }
            for step in suffix {
                path.push(range_owned_projection(
                    step,
                    indices,
                    signature,
                    definitions,
                    call,
                    position,
                    pending,
                )?);
            }
            datum(*root, path, CheckedType::Integer(*element))
        }
        CheckedRangeTerm::Measure { place, measure, .. } => {
            let mut path = range_goal_path(place);
            path.push(GoalProjection::Measure(*measure));
            datum(place.root, path, integer)
        }
        CheckedRangeTerm::SegmentLength { place, segment } => {
            let mut path = range_goal_path(place);
            path.push(range_index_projection(
                segment,
                signature,
                definitions,
                call,
                position,
                pending,
            )?);
            path.push(GoalProjection::Measure(CheckedMeasure::Length));
            datum(place.root, path, integer)
        }
        CheckedRangeTerm::Read {
            place,
            indices,
            projection: suffix,
            element,
            ..
        } => {
            let mut path = range_goal_path(place);
            let nested = suffix
                .iter()
                .filter(|p| matches!(p, CheckedRangeProjection::Index(_)))
                .count();
            for index in indices.iter().take(indices.len().checked_sub(nested)?) {
                path.push(range_index_projection(
                    index,
                    signature,
                    definitions,
                    call,
                    position,
                    pending,
                )?);
            }
            for step in suffix {
                path.push(range_owned_projection(
                    step,
                    indices,
                    signature,
                    definitions,
                    call,
                    position,
                    pending,
                )?);
            }
            datum(place.root, path, CheckedType::Integer(*element))
        }
        CheckedRangeTerm::Sum {
            terms,
            constant: offset,
        } => {
            let mut value = range_constant_goal(*offset);
            for (coefficient, term) in terms {
                let term = range_term_goal(term, signature, definitions, call, position, pending)?;
                let weighted = if *coefficient == 1 {
                    term
                } else {
                    operation(
                        Op::MultiplyExact,
                        vec![range_constant_goal(*coefficient), term],
                    )
                };
                value = operation(Op::AddExact, vec![value, weighted]);
            }
            Some(value)
        }
        CheckedRangeTerm::Bound(_) | CheckedRangeTerm::Iteration(_) => None,
    }
}

fn range_goal_path(place: &CheckedRangePlace) -> Vec<GoalProjection> {
    place
        .path
        .iter()
        .map(|step| match *step {
            CheckedRangeStep::Referent | CheckedRangeStep::BoxContent => GoalProjection::Deref,
            CheckedRangeStep::Field(field) => GoalProjection::Field(field),
        })
        .collect()
}

fn range_index_projection(
    term: &CheckedRangeTerm,
    signature: &FunctionSignature,
    definitions: &[(BindingId, GoalExpression)],
    call: NodeId,
    position: &mut u32,
    pending: &mut Vec<(CapturedValue, GoalExpression)>,
) -> Option<GoalProjection> {
    Some(match term {
        CheckedRangeTerm::Value(CheckedRangeRoot::Binding(binding))
            if signature.parameters.get(binding.0 as usize).is_some() =>
        {
            GoalProjection::FormalSubscript { ordinal: binding.0 }
        }
        CheckedRangeTerm::Constant(value) if u64::try_from(*value).is_ok() => {
            GoalProjection::Subscript(CapturedValue::new(
                CaptureId::ValueDetermined,
                CapturedTerm::Literal(*value as u64),
            ))
        }
        CheckedRangeTerm::ConstGeneric { declaration, .. } => {
            GoalProjection::Subscript(CapturedValue::new(
                CaptureId::ValueDetermined,
                CapturedTerm::Const(*declaration),
            ))
        }
        other => {
            let goal = range_term_goal(other, signature, definitions, call, position, pending)?;
            let captured = CapturedValue::new(
                CaptureId::ContractRead {
                    call,
                    position: *position,
                },
                CapturedTerm::Opaque,
            );
            *position = position.checked_add(1)?;
            pending.push((captured, goal));
            GoalProjection::Subscript(captured)
        }
    })
}

fn range_owned_projection(
    step: &CheckedRangeProjection,
    indices: &[CheckedRangeTerm],
    signature: &FunctionSignature,
    definitions: &[(BindingId, GoalExpression)],
    call: NodeId,
    position: &mut u32,
    pending: &mut Vec<(CapturedValue, GoalExpression)>,
) -> Option<GoalProjection> {
    Some(match *step {
        CheckedRangeProjection::Field(field) => GoalProjection::Field(field),
        CheckedRangeProjection::BoxContent => GoalProjection::Deref,
        CheckedRangeProjection::Measure(measure) => GoalProjection::Measure(measure),
        CheckedRangeProjection::Payload { variant, field, .. } => {
            GoalProjection::Payload { variant, field }
        }
        CheckedRangeProjection::Index(index) => range_index_projection(
            &indices[index as usize],
            signature,
            definitions,
            call,
            position,
            pending,
        )?,
        // A whole-selection identity has no integer image [RANGE-1].
        CheckedRangeProjection::Tag(_) | CheckedRangeProjection::WholeElement => return None,
    })
}

/// Mathematical constants may exceed any source integer type. Express their
/// existing i128 value through erased mathematical arithmetic over u64 literals,
/// without evaluating it or introducing a target operation.
fn range_constant_goal(value: i128) -> GoalExpression {
    use crate::semantic::model::CheckedIntegerOperation as Op;
    let literal = |bits| {
        GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer {
            ty: crate::semantic::model::IntegerType::U64,
            bits,
        }))
    };
    let operation = |operation, arguments| GoalExpression::Operation {
        row: GoalOperation::Integer {
            operation,
            operand_type: CheckedType::Integer(crate::semantic::model::IntegerType::U64),
        },
        type_arguments: Vec::new(),
        const_arguments: Vec::new(),
        result: CheckedType::Integer(crate::semantic::model::IntegerType::U64),
        arguments,
    };
    // Negative values are -(abs(value + 1)) - 1: even i128::MIN has
    // no intermediate positive value beyond the checker's i128 arithmetic.
    let magnitude = if value < 0 {
        (value + 1).unsigned_abs()
    } else {
        value as u128
    };
    let high = (magnitude >> 64) as u64;
    let low = magnitude as u64;
    let positive = if high == 0 {
        literal(low)
    } else {
        let radix = operation(Op::AddExact, vec![literal(u64::MAX), literal(1)]);
        operation(
            Op::AddExact,
            vec![
                operation(Op::MultiplyExact, vec![literal(high), radix]),
                literal(low),
            ],
        )
    };
    if value < 0 {
        operation(
            Op::SubtractExact,
            vec![
                operation(Op::SubtractExact, vec![literal(0), positive]),
                literal(1),
            ],
        )
    } else {
        positive
    }
}

/// A result has no actual or established fact at the call's entry. Such a
/// position widens to its containing run, just like a clause-bound position.
pub(super) fn has_result(term: &CheckedRangeTerm) -> bool {
    match term {
        CheckedRangeTerm::Value(root) | CheckedRangeTerm::ValueProjection { root, .. }
            if matches!(root, CheckedRangeRoot::Result(_)) =>
        {
            true
        }
        CheckedRangeTerm::Measure { place, .. } => {
            matches!(place.root, CheckedRangeRoot::Result(_))
        }
        CheckedRangeTerm::SegmentLength { place, segment } => {
            matches!(place.root, CheckedRangeRoot::Result(_)) || has_result(segment)
        }
        CheckedRangeTerm::Read { place, indices, .. } => {
            matches!(place.root, CheckedRangeRoot::Result(_)) || indices.iter().any(has_result)
        }
        CheckedRangeTerm::ValueProjection { indices, .. } => indices.iter().any(has_result),
        CheckedRangeTerm::Sum { terms, .. } => terms.iter().any(|(_, term)| has_result(term)),
        _ => false,
    }
}

/// One step of a declared row as a call takes it: each offset the value of
/// the argument the row's parameter names.
fn row_call_step(signature: &FunctionSignature, step: CheckedEffectStep) -> Option<CheckedCallStep> {
    let argument = |declaration: DeclarationId| {
        signature
            .parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)
            .and_then(|position| u32::try_from(position).ok())
            .map(CheckedCallOffset::Argument)
    };
    Some(match step {
        CheckedEffectStep::Field(field) => CheckedCallStep::Field(field),
        CheckedEffectStep::Deref => CheckedCallStep::Deref,
        CheckedEffectStep::Payload { variant, field } => CheckedCallStep::Payload { variant, field },
        CheckedEffectStep::Index(parameter) => CheckedCallStep::Index(argument(parameter)?),
        CheckedEffectStep::Page(parameter) => CheckedCallStep::Page(argument(parameter)?),
        CheckedEffectStep::Range { start, end } => CheckedCallStep::Range {
            start: argument(start)?,
            end: argument(end)?,
        },
        CheckedEffectStep::Part(part) => CheckedCallStep::Part(part),
        CheckedEffectStep::Measure(measure) => CheckedCallStep::Measure(measure),
    })
}

/// The steps of a declared row entry as a call takes them.
pub(super) fn row_call_steps(
    signature: &FunctionSignature,
    steps: &[CheckedEffectStep],
) -> Option<Vec<CheckedCallStep>> {
    steps
        .iter()
        .map(|step| row_call_step(signature, *step))
        .collect()
}

/// A place step whose offsets are literals or const generics as a call takes
/// it; `None` for any other offset.
fn captured_call_step(step: PlaceStep) -> Option<CheckedCallStep> {
    let offset = |captured: CapturedValue| {
        let goal = match captured.term {
            CapturedTerm::Literal(value) => range_constant_goal(i128::from(value)),
            CapturedTerm::Const(declaration) => {
                GoalExpression::Datum(GoalDatum::Literal(CheckedValue::ConstGeneric {
                    declaration,
                    ty: crate::semantic::model::IntegerType::U64,
                }))
            }
            _ => return None,
        };
        Some(CheckedCallOffset::Computed {
            goal,
            captures: Vec::new(),
        })
    };
    Some(match step {
        PlaceStep::Field(field) => CheckedCallStep::Field(field),
        PlaceStep::Deref => CheckedCallStep::Deref,
        PlaceStep::Payload { variant, field } => CheckedCallStep::Payload { variant, field },
        PlaceStep::Index(captured) => CheckedCallStep::Index(offset(captured)?),
        PlaceStep::Page(captured) => CheckedCallStep::Page(offset(captured)?),
        PlaceStep::Range(range) => CheckedCallStep::Range {
            start: offset(range.start)?,
            end: offset(range.end)?,
        },
        PlaceStep::Part(part) => CheckedCallStep::Part(part),
        PlaceStep::Measure(measure) => CheckedCallStep::Measure(measure),
        // No parameter of a call is a selection of entries or a descent.
        PlaceStep::Entries(_) | PlaceStep::Descendant(_) => return None,
    })
}

impl TypeContext<'_> {
    /// The steps the contract read `read` takes below its argument at
    /// `call`, each offset an expression over the callee's parameters.
    pub(super) fn contract_call_steps(
        &self,
        read: &ContractReadPath,
        signature: &FunctionSignature,
        call: NodeId,
    ) -> Option<Vec<CheckedCallStep>> {
        let mut steps = Vec::with_capacity(read.steps.len());
        let mut position = 0;
        for step in &read.steps {
            match step {
                ContractReadStep::Row(step) => steps.push(row_call_step(signature, *step)?),
                ContractReadStep::Captured(step) => steps.push(captured_call_step(*step)?),
                ContractReadStep::FormalPath(place) => {
                    for step in self.captured_places.formal(*place) {
                        steps.push(captured_call_step(step)?);
                    }
                }
                ContractReadStep::Projected(projection) => {
                    let (ordinal, place, ty, page) = match projection {
                        GoalProjection::FormalPlaceSubscript { ordinal, place, ty } => {
                            (*ordinal, *place, *ty, false)
                        }
                        GoalProjection::FormalPlacePage { ordinal, place, ty } => {
                            (*ordinal, *place, *ty, true)
                        }
                        _ => return None,
                    };
                    let mut projections =
                        crate::semantic::goal::formal_offset_projections(place, &self.captured_places)?;
                    if signature.parameters.get(ordinal as usize)?.mode.is_reference() {
                        projections.insert(0, GoalProjection::Deref);
                    }
                    let offset = CheckedCallOffset::Computed {
                        goal: GoalExpression::Datum(GoalDatum::Parameter {
                            ordinal,
                            projections,
                            ty,
                        }),
                        captures: Vec::new(),
                    };
                    steps.push(if page {
                        CheckedCallStep::Page(offset)
                    } else {
                        CheckedCallStep::Index(offset)
                    });
                }
                ContractReadStep::Computed(term, definitions) => {
                    let mut captures = Vec::new();
                    let goal = range_term_goal(
                        term,
                        signature,
                        definitions,
                        call,
                        &mut position,
                        &mut captures,
                    )?;
                    steps.push(CheckedCallStep::Index(CheckedCallOffset::Computed {
                        goal,
                        captures,
                    }));
                }
            }
        }
        Some(steps)
    }
}
