//! Proof-only reads of callable contracts [EFF-5]: what each clause's formed
//! relation reads of a reference argument's referent, stated below that
//! argument. No body, runtime effect, reference invalidation or caller fact
//! depends on these.

use super::expressions::calls::{infix_integer_operation, named_integer_operation};
use super::*;
use crate::semantic::goal::{GoalDatum, GoalExpression, GoalOperation, GoalProjection};
use crate::semantic::kernel::invariant::limit::CarriedSet;
use crate::semantic::kernel::invariant::{Subject, carried_reads, positions};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    Application, Formed, Linear, Read, Root, Selected, SelectedRow, Step, Version,
};
use crate::semantic::kernel::sources::contracts::{Contract, clause_reads, read_reads};
use crate::semantic::kernel::state::Types;
use crate::semantic::kernel::state::facts::relation_keys;
use crate::semantic::model::{
    CheckedCallOffset, CheckedCallStep, CheckedConversionMode, CheckedEffectStep, CheckedMeasure,
    CheckedNumericType, IntegerType,
};
use crate::semantic::places::{CaptureId, CapturedTerm, CapturedValue, PlaceStep, ResolvedPlace};
use crate::semantic::{SemanticUnsupported, UnsupportedSemanticFeature};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ContractReadPath {
    pub(super) root: DeclarationId,
    pub(super) steps: Vec<ContractReadStep>,
    /// Set where the read selects below `steps` at a position these steps
    /// cannot state: it is separated from a written place by its root or a
    /// field above that position, and otherwise the call returns this stop.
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
    /// A position given by a longer path or by arithmetic, kept until its
    /// substitution at a call.
    Computed(ContractPosition),
}

/// The integer a contract read's position is, over the parameters of the
/// function whose contract it is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ContractPosition {
    Constant(i128),
    /// A const generic stands for itself at a symbolic instance [MSR-6].
    ConstGeneric {
        declaration: DeclarationId,
        ty: IntegerType,
    },
    /// The value the parameter `ordinal` holds, or what `steps` select below
    /// it or below its referent.
    Read {
        ordinal: u32,
        steps: Vec<PositionStep>,
        ty: CheckedType,
    },
    /// `constant + sum(coefficient * term)`.
    Sum {
        terms: Vec<(i128, ContractPosition)>,
        constant: i128,
    },
    /// The integer, of type `result`, that an operation no sum states gives.
    Applied {
        row: GoalOperation,
        result: CheckedType,
        operands: Vec<ContractPosition>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PositionStep {
    Field(u32),
    /// A `Box`'s content [TYPE-9].
    Content,
    Payload {
        variant: u32,
        field: u32,
    },
    Measure(CheckedMeasure),
    Index(ContractPosition),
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
        let mut reads = Vec::new();
        if !self.types.has_unsupplied_window_type_parameter(signature)?
            && let Some(block) = self
                .types
                .declarations
                .tree
                .first_child_with(signature.node, Production::ContractBlock)?
        {
            // A callee's clauses are read at a call checked before its body, so
            // they are kept in the unit's contract table here.
            self.form_requirements(context, block, &bindings)?;
            let selectors = self.postcondition_selectors_for_signature(signature)?;
            self.form_postconditions(context, selectors, &bindings)?;
            let contracts = self
                .types
                .contracts
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let entry = contracts
                .requirements(signature.id)
                .iter()
                .map(|clause| (clause, ClauseState::Entry));
            let exit = contracts
                .postconditions(signature.id)
                .iter()
                .map(|clause| (clause, ClauseState::Exit));
            for (clause, state) in entry.chain(exit) {
                self.collect_clause(clause, state, signature, &mut reads)?;
            }
        }
        self.collect_carried(signature, &mut reads)?;
        reads.retain(|read| !reads_captured_length(signature, read));
        Ok(reads)
    }

    /// The reads of each invariant that the type of what a reference parameter
    /// names carries [INV-2, REL-3]. A parameter the callee writes promises
    /// them again at the exit.
    fn collect_carried(
        &self,
        signature: &FunctionSignature,
        reads: &mut Vec<ContractReadPath>,
    ) -> Result<(), CheckStop> {
        let promises = !self.supplied_definition(signature)?;
        let types = Types {
            nominals: &self.types.nominals,
            elements: &self.types.elements,
            derived_consts: &self.types.derived_consts,
            constants: &self.types.checked_constants,
        };
        let taken = positions::taken(
            signature
                .parameters
                .iter()
                .map(|parameter| (parameter.mode, parameter.ty)),
        );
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
                        add_read(signature, *ordinal, stated.steps, stop, reads);
                    }
                }
            }
        }
        Ok(())
    }

    /// The reads of `clause`: each its relation names, each a subscript reads
    /// for its offset, and so on inward.
    fn collect_clause(
        &self,
        clause: &Contract,
        state: ClauseState,
        signature: &FunctionSignature,
        reads: &mut Vec<ContractReadPath>,
    ) -> Result<(), CheckStop> {
        let Ok(relation) = &clause.formed else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let mut formed = Vec::new();
        match relation {
            Formed::Plain(relation) => {
                let mut keys = Vec::new();
                relation_keys(relation, &mut keys);
                for key in &keys {
                    read_reads(key, &mut formed);
                }
            }
            Formed::Forall(clause) => formed = clause_reads(clause),
        }
        // A read whose terms cancel is still one the clause makes.
        for (read, _) in &clause.reads {
            read_reads(read, &mut formed);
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
            let stop = if stated.whole || stated.widened {
                None
            } else {
                Some(SemanticUnsupported {
                    feature: UnsupportedSemanticFeature::UnresolvedPlace,
                    node: self.types.declarations.node_location(&clause.node)?,
                })
            };
            add_read(signature, ordinal, stated.steps, stop, reads);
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
                            (
                                CheckedEffectStep::Field(*ordinal),
                                Selected::Value(field.ty),
                            )
                        }
                        _ => return Ok(stated),
                    }
                }
                (
                    Step::Payload { variant, field },
                    Selected::Value(CheckedType::Nominal(nominal)),
                ) => {
                    let CheckedNominalKind::Enum { variants } = &self.types.nominal(nominal)?.kind
                    else {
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
                    let Some(position) = self.stated_position(signature, state, offset, page)?
                    else {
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
                    stated
                        .steps
                        .push(ContractReadStep::Row(CheckedEffectStep::Measure(*measure)));
                    stated.whole = true;
                    return Ok(stated);
                }
                (Step::Tag | Step::WholeSelection, _) => {
                    stated.whole = true;
                    return Ok(stated);
                }
                (Step::Referent | Step::Field(_) | Step::Payload { .. } | Step::Pages, _) => {
                    return Ok(stated);
                }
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
    /// parameter, or a measure there, at positions stated in the same way, and
    /// an integer operation over these; and a sum of these. A longer path or a sum below a page is not stated.
    fn stated_position(
        &self,
        signature: &FunctionSignature,
        state: ClauseState,
        offset: &Linear<Read>,
        page: bool,
    ) -> Result<Option<ContractReadStep>, CheckStop> {
        match offset.terms.as_slice() {
            [] => {
                return Ok(offset
                    .constant
                    .small()
                    .and_then(|value| u64::try_from(value).ok())
                    .map(|value| captured_position(CapturedTerm::Literal(value), page)));
            }
            [(read, coefficient)] if *coefficient == Num::ONE && offset.constant.is_zero() => {
                return self.stated_read_position(signature, state, read, page);
            }
            _ if page => return Ok(None),
            _ => {}
        }
        let Some(constant) = offset.constant.small() else {
            return Ok(None);
        };
        let mut terms = Vec::with_capacity(offset.terms.len());
        for (read, coefficient) in &offset.terms {
            let step = self.stated_read_position(signature, state, read, false)?;
            let position = step.and_then(|step| self.position_of(signature, &step));
            let (Some(position), Some(coefficient)) = (position, coefficient.small()) else {
                return Ok(None);
            };
            terms.push((coefficient, position));
        }
        Ok(Some(ContractReadStep::Computed(ContractPosition::Sum {
            terms,
            constant,
        })))
    }

    /// [`Self::stated_position`] of the value `read` has.
    fn stated_read_position(
        &self,
        signature: &FunctionSignature,
        state: ClauseState,
        read: &Read,
        page: bool,
    ) -> Result<Option<ContractReadStep>, CheckStop> {
        let ordinal = match read.root {
            Root::ConstGeneric(declaration, _) => {
                return Ok(Some(captured_position(
                    CapturedTerm::Const(declaration),
                    page,
                )));
            }
            Root::Parameter(ordinal) => ordinal,
            Root::Apply(ref application)
                if read.steps.is_empty() && !page && matches!(state, ClauseState::Entry) =>
            {
                return self.applied_position(signature, state, application);
            }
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
            (mode, [Step::Referent, steps @ ..]) if mode.is_range() => {
                (Selected::Run(parameter.ty), steps)
            }
            _ => return Ok(None),
        };
        if state.widens_position(false, false) {
            return Ok(None);
        }
        let stated = self.stated_steps(signature, state, selected, steps)?;
        let Some(Selected::Value(ty @ CheckedType::Integer(_))) = stated.selected else {
            let measured = stated.whole
                && matches!(
                    stated.steps.last(),
                    Some(ContractReadStep::Row(CheckedEffectStep::Measure(_)))
                );
            return Ok((measured && !page)
                .then(|| {
                    self.computed_position(
                        signature,
                        ordinal,
                        &stated.steps,
                        CheckedType::Integer(IntegerType::U64),
                    )
                })
                .flatten());
        };
        let mut path = Vec::with_capacity(stated.steps.len());
        for step in &stated.steps {
            path.push(match step {
                ContractReadStep::Row(CheckedEffectStep::Field(field)) => PlaceStep::Field(*field),
                ContractReadStep::Row(CheckedEffectStep::Deref) => PlaceStep::Deref,
                ContractReadStep::Row(CheckedEffectStep::Payload { variant, field }) => {
                    PlaceStep::Payload {
                        variant: *variant,
                        field: *field,
                    }
                }
                _ => {
                    return Ok((!page)
                        .then(|| self.computed_position(signature, ordinal, &stated.steps, ty))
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
    /// The position given by `application`, an integer operation or conversion
    /// over positions stated in the same way.
    fn applied_position(
        &self,
        signature: &FunctionSignature,
        state: ClauseState,
        application: &Application,
    ) -> Result<Option<ContractReadStep>, CheckStop> {
        let SelectedRow { family, types } = &application.row;
        let (row, result) = match types.as_slice() {
            [ty @ CheckedType::Integer(_)] => {
                let Some(operation) = named_integer_operation(family)
                    .or_else(|| infix_integer_operation(family.as_bytes()))
                else {
                    return Ok(None);
                };
                let row = GoalOperation::Integer {
                    operation,
                    operand_type: *ty,
                };
                (row, *ty)
            }
            [
                CheckedType::Integer(source),
                ty @ CheckedType::Integer(destination),
            ] if *family == "cvt" => {
                let row = GoalOperation::NumericConversion {
                    mode: CheckedConversionMode::Exact,
                    source: CheckedNumericType::Integer(*source),
                    destination: CheckedNumericType::Integer(*destination),
                };
                (row, *ty)
            }
            _ => return Ok(None),
        };
        let mut operands = Vec::with_capacity(application.operands.len());
        for operand in &application.operands {
            let step = self.stated_position(signature, state, operand, false)?;
            let Some(operand) = step.and_then(|step| self.position_of(signature, &step)) else {
                return Ok(None);
            };
            operands.push(operand);
        }
        Ok(Some(ContractReadStep::Computed(
            ContractPosition::Applied {
                row,
                result,
                operands,
            },
        )))
    }

    /// The position given by the integer of type `ty` that `steps` select below
    /// the parameter `ordinal`.
    fn computed_position(
        &self,
        signature: &FunctionSignature,
        ordinal: u32,
        steps: &[ContractReadStep],
        ty: CheckedType,
    ) -> Option<ContractReadStep> {
        let steps = steps
            .iter()
            .map(|step| {
                Some(match step {
                    ContractReadStep::Row(CheckedEffectStep::Field(field)) => {
                        PositionStep::Field(*field)
                    }
                    ContractReadStep::Row(CheckedEffectStep::Deref) => PositionStep::Content,
                    ContractReadStep::Row(CheckedEffectStep::Payload { variant, field }) => {
                        PositionStep::Payload {
                            variant: *variant,
                            field: *field,
                        }
                    }
                    ContractReadStep::Row(CheckedEffectStep::Measure(measure)) => {
                        PositionStep::Measure(*measure)
                    }
                    step => PositionStep::Index(self.position_of(signature, step)?),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(ContractReadStep::Computed(ContractPosition::Read {
            ordinal,
            steps,
            ty,
        }))
    }

    /// The position an element subscript stated as `step` selects at; `None`
    /// for a step that is no such subscript.
    fn position_of(
        &self,
        signature: &FunctionSignature,
        step: &ContractReadStep,
    ) -> Option<ContractPosition> {
        Some(match step {
            ContractReadStep::Row(CheckedEffectStep::Index(declaration)) => {
                let ordinal = signature
                    .parameters
                    .iter()
                    .position(|one| one.declaration == *declaration)?;
                ContractPosition::Read {
                    ordinal: u32::try_from(ordinal).ok()?,
                    steps: Vec::new(),
                    ty: signature.parameters[ordinal].ty,
                }
            }
            ContractReadStep::Captured(PlaceStep::Index(at)) => match at.term {
                CapturedTerm::Literal(value) => ContractPosition::Constant(i128::from(value)),
                CapturedTerm::Const(declaration) => ContractPosition::ConstGeneric {
                    declaration,
                    ty: self.types.const_generic_type(declaration).ok()?,
                },
                _ => return None,
            },
            ContractReadStep::Projected(GoalProjection::FormalPlaceSubscript {
                ordinal,
                place,
                ty,
            }) => {
                let steps = self
                    .types
                    .captured_places
                    .formal(*place)
                    .into_iter()
                    .map(|step| match step {
                        PlaceStep::Field(field) => Some(PositionStep::Field(field)),
                        PlaceStep::Deref => Some(PositionStep::Content),
                        PlaceStep::Payload { variant, field } => {
                            Some(PositionStep::Payload { variant, field })
                        }
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                ContractPosition::Read {
                    ordinal: *ordinal,
                    steps,
                    ty: *ty,
                }
            }
            ContractReadStep::Computed(position) => position.clone(),
            _ => return None,
        })
    }

    /// The value `position` holds, a place of the function's own parameters,
    /// whose bindings are their ordinals: what a rejection spells it by. `None`
    /// for a position no one place holds.
    pub(super) fn position_place(&self, position: &ContractPosition) -> Option<CapturedValue> {
        let term = match position {
            ContractPosition::Constant(value) => CapturedTerm::Literal(u64::try_from(*value).ok()?),
            ContractPosition::ConstGeneric { declaration, .. } => CapturedTerm::Const(*declaration),
            ContractPosition::Read { ordinal, steps, .. } if steps.is_empty() => {
                CapturedTerm::Binding(BindingId(*ordinal))
            }
            ContractPosition::Read { ordinal, steps, .. } => {
                let mut read = ResolvedPlace::binding(BindingId(*ordinal));
                read.path = steps
                    .iter()
                    .map(|step| {
                        Some(match step {
                            PositionStep::Field(field) => PlaceStep::Field(*field),
                            PositionStep::Content => PlaceStep::Deref,
                            PositionStep::Payload { variant, field } => PlaceStep::Payload {
                                variant: *variant,
                                field: *field,
                            },
                            PositionStep::Measure(measure) => PlaceStep::Measure(*measure),
                            PositionStep::Index(at) => PlaceStep::Index(self.position_place(at)?),
                        })
                    })
                    .collect::<Option<_>>()?;
                CapturedTerm::Place(self.types.captured_places.intern(read))
            }
            ContractPosition::Sum { .. } | ContractPosition::Applied { .. } => return None,
        };
        Some(CapturedValue::new(CaptureId::ValueDetermined, term))
    }
}

/// The step that selects the element, or with `page` the page, at the value
/// `term`.
fn captured_position(term: CapturedTerm, page: bool) -> ContractReadStep {
    let value = CapturedValue::new(CaptureId::ValueDetermined, term);
    ContractReadStep::Captured(if page {
        PlaceStep::Page(value)
    } else {
        PlaceStep::Index(value)
    })
}

/// [EFF-5] whether `read` is of the length of a range-reference parameter. Its
/// formation captured that length [REF-4], so no write changes it and the read
/// is of no place.
fn reads_captured_length(signature: &FunctionSignature, read: &ContractReadPath) -> bool {
    matches!(
        read.steps.as_slice(),
        [ContractReadStep::Row(CheckedEffectStep::Measure(
            CheckedMeasure::Length
        ))]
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

/// The steps of one read of a clause, as the footprint states them.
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

/// The clause a read belongs to, which fixes the state its positions
/// read [EFF-5]. A requirement reads the state before the call; a
/// postcondition reads the state its return leaves [REL-3], which the call's
/// entry does not determine.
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

/// The arithmetic image of `position` as a goal expression over `signature`'s
/// parameters. Each position a read inside it selects at, other than a
/// parameter or a constant, joins `pending` under a capture numbered by
/// `next`. This is proof data, never an evaluated operand.
pub(super) fn position_goal(
    position: &ContractPosition,
    signature: &FunctionSignature,
    call: NodeId,
    next: &mut u32,
    pending: &mut Vec<(CapturedValue, GoalExpression)>,
) -> Option<GoalExpression> {
    use crate::semantic::model::CheckedIntegerOperation as Op;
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
    Some(match position {
        ContractPosition::Constant(value) => constant_goal(*value),
        ContractPosition::ConstGeneric { declaration, ty } => {
            GoalExpression::Datum(GoalDatum::Literal(CheckedValue::ConstGeneric {
                declaration: *declaration,
                ty: *ty,
            }))
        }
        ContractPosition::Read { ordinal, steps, ty } => {
            let mut projections = Vec::with_capacity(steps.len() + 1);
            if signature
                .parameters
                .get(*ordinal as usize)?
                .mode
                .is_reference()
            {
                projections.push(GoalProjection::Deref);
            }
            for step in steps {
                projections.push(match step {
                    PositionStep::Field(field) => GoalProjection::Field(*field),
                    PositionStep::Content => GoalProjection::Deref,
                    PositionStep::Payload { variant, field } => GoalProjection::Payload {
                        variant: *variant,
                        field: *field,
                    },
                    PositionStep::Measure(measure) => GoalProjection::Measure(*measure),
                    PositionStep::Index(at) => {
                        position_projection(at, signature, call, next, pending)?
                    }
                });
            }
            GoalExpression::Datum(GoalDatum::Parameter {
                ordinal: *ordinal,
                projections,
                ty: *ty,
            })
        }
        ContractPosition::Sum { terms, constant } => {
            let mut value = constant_goal(*constant);
            for (coefficient, term) in terms {
                let term = position_goal(term, signature, call, next, pending)?;
                let weighted = if *coefficient == 1 {
                    term
                } else {
                    operation(Op::MultiplyExact, vec![constant_goal(*coefficient), term])
                };
                value = operation(Op::AddExact, vec![value, weighted]);
            }
            value
        }
        ContractPosition::Applied {
            row,
            result,
            operands,
        } => GoalExpression::Operation {
            row: *row,
            type_arguments: Vec::new(),
            const_arguments: Vec::new(),
            result: *result,
            arguments: operands
                .iter()
                .map(|operand| position_goal(operand, signature, call, next, pending))
                .collect::<Option<_>>()?,
        },
    })
}

/// The subscript of a read inside a position, at `at`.
fn position_projection(
    at: &ContractPosition,
    signature: &FunctionSignature,
    call: NodeId,
    next: &mut u32,
    pending: &mut Vec<(CapturedValue, GoalExpression)>,
) -> Option<GoalProjection> {
    let known =
        |term| GoalProjection::Subscript(CapturedValue::new(CaptureId::ValueDetermined, term));
    Some(match at {
        ContractPosition::Read { ordinal, steps, .. } if steps.is_empty() => {
            GoalProjection::FormalSubscript { ordinal: *ordinal }
        }
        ContractPosition::Constant(value) => {
            known(CapturedTerm::Literal(u64::try_from(*value).ok()?))
        }
        ContractPosition::ConstGeneric { declaration, .. } => {
            known(CapturedTerm::Const(*declaration))
        }
        ContractPosition::Read { .. }
        | ContractPosition::Sum { .. }
        | ContractPosition::Applied { .. } => {
            let goal = position_goal(at, signature, call, next, pending)?;
            let captured = CapturedValue::new(
                CaptureId::ContractRead {
                    call,
                    position: *next,
                },
                CapturedTerm::Opaque,
            );
            *next = next.checked_add(1)?;
            pending.push((captured, goal));
            GoalProjection::Subscript(captured)
        }
    })
}

/// Mathematical constants may exceed any source integer type. Express their
/// existing i128 value through erased mathematical arithmetic over u64 literals,
/// without evaluating it or introducing a target operation.
fn constant_goal(value: i128) -> GoalExpression {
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

/// One step of a declared row as a call takes it: each offset the value of
/// the argument the row's parameter names.
fn row_call_step(
    signature: &FunctionSignature,
    step: CheckedEffectStep,
) -> Option<CheckedCallStep> {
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
        CheckedEffectStep::Payload { variant, field } => {
            CheckedCallStep::Payload { variant, field }
        }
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
            CapturedTerm::Literal(value) => constant_goal(i128::from(value)),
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
                    let mut projections = crate::semantic::goal::formal_offset_projections(
                        place,
                        &self.captured_places,
                    )?;
                    if signature
                        .parameters
                        .get(ordinal as usize)?
                        .mode
                        .is_reference()
                    {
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
                ContractReadStep::Computed(at) => {
                    let mut captures = Vec::new();
                    let goal = position_goal(at, signature, call, &mut position, &mut captures)?;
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
