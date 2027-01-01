use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrInstruction, IrOperation, IrRegionId, IrRootId, IrValueId,
};
use crate::lowering::{WaitSite, WaitSiteKind};
use crate::semantic::model::{CheckedType, IntegerType};

use super::super::derive::{self, Outcome, Shortcuts};
use super::super::number::Num;
use super::super::relation::{Sum, Written, compare};
use super::super::sources::operations::{Family, integer_row};
use super::super::state::facts::{Fact, Selected};
use super::super::state::values::{Node, Path, Step, ValueId};
use super::super::state::{Point, State, StateFailure};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Operand {
    State(Path),
    Waiter { index: usize, ty: IntegerType },
    Integer(i128),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Predicate {
    Compare {
        left: Operand,
        op: Written,
        right: Operand,
    },
    True(Path),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Condition {
    pub(super) name: String,
    pub(super) state: CheckedType,
    pub(super) predicate: Predicate,
}

#[derive(Debug)]
pub(super) struct Atomic {
    pub(super) region: IrRegionId,
    pub(super) hold: Point,
    pub(super) root: IrRootId,
    pub(super) handle: IrValueId,
    pub(super) content: IrValueId,
    pub(super) ty: CheckedType,
    pub(super) guard: Option<(Point, IrValueId)>,
    pub(super) exits: Vec<WaitSite>,
}

#[derive(Debug)]
pub(super) enum Guard {
    Predicate(Predicate),
    Forbidden(&'static str),
    Unrepresented(&'static str),
}

/// Admission and representation are separate checks. A comparison or a
/// Boolean expression may have an IR value the prototype cannot declare.
pub(super) fn read_guard(
    state: &mut State<'_>,
    atomic: &Atomic,
) -> Result<Option<Guard>, StateFailure> {
    let Some((point, guard)) = atomic.guard else {
        return Ok(None);
    };
    if atomic.hold.block != point.block {
        return Ok(Some(Guard::Unrepresented("guard spans analysis blocks")));
    }
    let body = &state.form().blocks[point.block.index()];
    if body.instructions[atomic.hold.index + 1..point.index]
        .iter()
        .any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
            )
        })
    {
        return Ok(Some(Guard::Forbidden(
            "guard contains a call, including a helper or one-word-cell read",
        )));
    }
    if let Some(predicate) = guard_predicate(state, atomic)? {
        return Ok(Some(Guard::Predicate(predicate)));
    }
    let value = state.class(guard)?;
    let reason = match state.row(value) {
        Some(IrOperation::Boolean { .. }) => "Boolean guard operation has no prototype predicate",
        Some(IrOperation::Integer { .. }) => {
            "guard comparison does not form a predicate of one held state and its waiter values"
        }
        _ => "guard does not resolve to a supported held-state read",
    };
    Ok(Some(Guard::Unrepresented(reason)))
}

pub(super) fn atomics(
    state: &mut State<'_>,
    sites: &[WaitSite],
) -> Result<Vec<Atomic>, StateFailure> {
    let form = state.form();
    let mut result: Vec<Atomic> = Vec::new();
    for (block, body) in form.blocks.iter().enumerate() {
        let id = IrBlockId::from_index(block)
            .ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
        if !state.reachable(id) {
            continue;
        }
        for (index, (instruction, origin)) in
            body.instructions.iter().zip(&body.origins).enumerate()
        {
            let point = Point { block: id, index };
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Hold {
                    root,
                    handle,
                    new_content,
                    ..
                }) => {
                    let ty = state
                        .path_type(*root, &[])?
                        .ok_or_else(|| StateFailure("no held state type".to_owned()))?;
                    let exits = sites
                        .iter()
                        .copied()
                        .filter(|site| {
                            site.kind
                                == WaitSiteKind::AtomicExit {
                                    atomic: origin.statement,
                                }
                        })
                        .collect();
                    result.push(Atomic {
                        region: origin.statement,
                        hold: point,
                        root: *root,
                        handle: *handle,
                        content: *new_content,
                        ty,
                        guard: None,
                        exits,
                    });
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Await { guard }) => {
                    for atomic in result
                        .iter_mut()
                        .rev()
                        .take_while(|atomic| atomic.region == origin.statement)
                    {
                        atomic.guard = Some((point, *guard));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(result)
}

/// Form the guard as a predicate of the held state with universally
/// quantified waiter parameters. Ordinals follow first use in the guard.
pub(super) fn guard_predicate(
    state: &mut State<'_>,
    atomic: &Atomic,
) -> Result<Option<Predicate>, StateFailure> {
    let Some((point, guard)) = atomic.guard else {
        return Ok(None);
    };
    let body = &state.form().blocks[point.block.index()];
    let value = state.class(guard)?;
    if let Some(path) = state_read(state, value, atomic.content) {
        return Ok(Some(Predicate::True(path)));
    }
    let Some(IrOperation::Integer { operation, .. }) = state.row(value) else {
        return Ok(None);
    };
    let (Family::Compare(op), _) = integer_row(*operation) else {
        return Ok(None);
    };
    let &[left, right] = state.operands(value) else {
        return Ok(None);
    };
    let mut waiter_reads = Vec::new();
    let mut operand = |value| {
        if let Some(path) = state_read(state, value, atomic.content) {
            return Some(Operand::State(path));
        }
        if let Some(value) = state.integer(value).and_then(|value| value.small()) {
            return Some(Operand::Integer(value));
        }
        // Another held object is part of this atomic observation. A waiter
        // parameter is an independent value outside the held objects.
        if let Node::Fresh { content, .. } = state.node(value)
            && body.instructions[..point.index].iter().zip(&body.origins).any(|(instruction, origin)| {
                origin.statement == atomic.region
                    && matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Hold { new_content, .. }) if new_content == content)
            })
        {
            return None;
        }
        let CheckedType::Integer(ty) = state.type_of(value)? else {
            return None;
        };
        let index = match waiter_reads.iter().position(|read| *read == value) {
            Some(index) => index,
            None => {
                waiter_reads.push(value);
                waiter_reads.len() - 1
            }
        };
        Some(Operand::Waiter { index, ty })
    };
    let (Some(left), Some(right)) = (operand(left), operand(right)) else {
        return Ok(None);
    };
    if !matches!(left, Operand::State(_)) && !matches!(right, Operand::State(_)) {
        return Ok(None);
    }
    Ok(Some(Predicate::Compare { left, op, right }))
}

fn state_read(state: &State<'_>, value: ValueId, held: IrValueId) -> Option<Path> {
    let Node::Fresh { content, path } = state.node(value) else {
        return None;
    };
    (*content == held
        && path
            .iter()
            .all(|step| matches!(step, Step::Field(_) | Step::Deref | Step::Measure(_))))
    .then(|| path.clone())
}

fn parameters(state: &mut State<'_>, predicate: &Predicate) -> Result<Vec<ValueId>, StateFailure> {
    let mut values = Vec::new();
    if let Predicate::Compare { left, right, .. } = predicate {
        for operand in [left, right] {
            if let Operand::Waiter { index, ty } = operand
                && *index == values.len()
            {
                values.push(state.wait_parameter(CheckedType::Integer(*ty))?);
            }
        }
    }
    Ok(values)
}

impl Predicate {
    pub(super) fn matches_guard(
        &self,
        observed: &Self,
        state: &mut State<'_>,
        atomic: &Atomic,
    ) -> Result<bool, StateFailure> {
        if parameter_types(self) != parameter_types(observed) {
            return Ok(false);
        }
        let parameters = parameters(state, self)?;
        let entry = Point {
            index: atomic.hold.index + 1,
            ..atomic.hold
        };
        Ok(self.at_hold(state, atomic, entry, &parameters, true)?
            == observed.at_hold(state, atomic, entry, &parameters, true)?)
    }

    fn fact(
        &self,
        state: &mut State<'_>,
        parameters: &[ValueId],
        mut read: impl FnMut(&mut State<'_>, &[Step]) -> Result<ValueId, StateFailure>,
        holds: bool,
    ) -> Result<Fact, StateFailure> {
        match self {
            Self::True(path) => Ok(Fact::Selection {
                value: read(state, path)?,
                selected: Selected::Tag(super::super::state::truth_tag(holds)),
            }),
            Self::Compare { left, op, right } => {
                let mut sum = |operand: &Operand| {
                    Ok(match operand {
                        Operand::State(path) => Sum::term(read(state, path)?),
                        Operand::Waiter { index, .. } => {
                            Sum::term(*parameters.get(*index).ok_or_else(|| {
                                StateFailure("no symbol for waiter parameter".to_owned())
                            })?)
                        }
                        Operand::Integer(value) => Sum::constant(Num::from(*value)),
                    })
                };
                let op = if holds {
                    *op
                } else {
                    super::super::truth::negated(*op)
                };
                let left: Sum<ValueId> = sum(left)?;
                let right = sum(right)?;
                Ok(Fact::Relation(compare(&left, op, &right)))
            }
        }
    }

    fn at_hold(
        &self,
        state: &mut State<'_>,
        atomic: &Atomic,
        point: Point,
        parameters: &[ValueId],
        holds: bool,
    ) -> Result<Fact, StateFailure> {
        self.fact(
            state,
            parameters,
            |state, path| {
                state.value_at(point, atomic.root, path)?.ok_or_else(|| {
                    StateFailure("held state is unavailable at this point".to_owned())
                })
            },
            holds,
        )
    }
}

fn parameter_types(predicate: &Predicate) -> Vec<IntegerType> {
    let mut types = Vec::new();
    if let Predicate::Compare { left, right, .. } = predicate {
        for operand in [left, right] {
            if let Operand::Waiter { index, ty } = operand
                && *index == types.len()
            {
                types.push(*ty);
            }
        }
    }
    types
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Proof {
    pub(super) keeps: bool,
    pub(super) establishes: bool,
}

pub(super) fn prove_block(
    state: &mut State<'_>,
    atomic: &Atomic,
    condition: &Condition,
) -> Result<Proof, StateFailure> {
    let parameters = parameters(state, &condition.predicate)?;
    let entry = Point {
        index: atomic.hold.index + 1,
        ..atomic.hold
    };
    let premise = condition
        .predicate
        .at_hold(state, atomic, entry, &parameters, true)?;
    let mut proof = Proof {
        keeps: true,
        establishes: true,
    };
    for exit in &atomic.exits {
        let point = Point {
            block: exit.block,
            index: exit.index,
        };
        if !state.reachable(point.block) || derive::contradictory(state, point)?.0 {
            continue;
        }
        let conclusion = condition
            .predicate
            .at_hold(state, atomic, point, &parameters, true)?;
        let negation = condition
            .predicate
            .at_hold(state, atomic, point, &parameters, false)?;
        let established = proves(state, point, &[], &conclusion, &negation)?;
        proof.establishes &= established;
        proof.keeps &= established
            || conclusion == premise
            || proves(
                state,
                point,
                std::slice::from_ref(&premise),
                &conclusion,
                &negation,
            )?;
    }
    Ok(proof)
}

pub(super) fn prove_initial(
    state: &mut State<'_>,
    point: Point,
    value: IrValueId,
    condition: &Condition,
) -> Result<bool, StateFailure> {
    let parameters = parameters(state, &condition.predicate)?;
    let value = state.class(value)?;
    let mut read = |state: &mut State<'_>, path: &[Step]| state.sub(value, path.to_vec());
    let fact = condition
        .predicate
        .fact(state, &parameters, &mut read, true)?;
    let negation = condition
        .predicate
        .fact(state, &parameters, &mut read, false)?;
    proves(state, point, &[], &fact, &negation)
}

fn proves(
    state: &mut State<'_>,
    point: Point,
    assumptions: &[Fact],
    goal: &Fact,
    negation: &Fact,
) -> Result<bool, StateFailure> {
    if let Fact::Relation(relation) = goal {
        return Ok(
            derive::judge_with(state, point, assumptions, relation, Shortcuts::On)?.outcome
                == Outcome::Proved,
        );
    }
    let mut facts = assumptions.to_vec();
    facts.push(negation.clone());
    derive::contradictory_with(state, point, &facts)
}
