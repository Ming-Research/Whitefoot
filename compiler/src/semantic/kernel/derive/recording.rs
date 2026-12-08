//! What the corpus test reads of the derivation over one function's state,
//! beside the active checker: the bounds every join records, whether each
//! block's entry state is contradictory, the interval of each integer
//! operand of each operation row at its instruction [OP-18], and the outcome
//! of each local invariant at its point, with the relation the new formation
//! formed, until C7's own local invariants pose them (#474). Each is
//! computed twice, the second time on a state formed again, and a
//! difference is a failure. Each obligation is judged with the shortcut on,
//! so each answer the shortcut gives is judged again by the whole problem's
//! search in a build with debug assertions (`derive::decide_with`). Every
//! other obligation is the fact sources' to pose (`sources::judged`).

use super::super::relation::recording::{Site, formed_at};
use super::super::relation::{Formed, Linear, Read, Relation};
use super::super::state::facts::Fact;
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure, Types};
use super::{Interval, Outcome, contradictory, interval, judge};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrProof};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{CheckedFunction, CheckedSourceProof, CheckedType};

/// What the derivation found over one function.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Summary {
    /// Reachable blocks that two or more edges enter.
    pub(crate) joins: usize,
    /// Bounds among the facts where each block begins.
    pub(crate) bounds: usize,
    /// Blocks whose entry state is contradictory.
    pub(crate) contradictory: usize,
    pub(crate) intervals: Vec<Option<Interval>>,
    pub(crate) invariants: Vec<Posed>,
    /// The judgments the shortcut proved, of every obligation judged.
    pub(crate) shortcut: usize,
}

/// One local invariant posed at its point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Posed {
    pub(crate) name: String,
    /// `None` where the new formation formed no plain relation, or the state
    /// names no value for one of its reads.
    pub(crate) outcome: Option<Outcome>,
}

/// The derivation over one function, judged twice.
pub(crate) fn exercise(
    form: &IrFunction,
    function: &CheckedFunction,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<Summary, StateFailure> {
    let first = summarize(form, function, callees, types)?;
    let second = summarize(form, function, callees, types)?;
    if first != second {
        return Err(StateFailure(format!(
            "a second judgment differs: {first:?} against {second:?}"
        )));
    }
    Ok(first)
}

fn summarize(
    form: &IrFunction,
    function: &CheckedFunction,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<Summary, StateFailure> {
    let mut state = State::new(form, function.id, callees, types)?;
    let mut summary = Summary::default();
    for (block, body) in form.blocks.iter().enumerate() {
        let block = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        let entry = Point { block, index: 0 };
        if !state.reachable(block) {
            continue;
        }
        if state.arm_sources(block).len() >= 2 {
            summary.joins += 1;
        }
        let facts = state.facts(entry)?;
        summary.bounds += facts.iter().filter(|fact| matches!(fact, Fact::Bound { .. })).count();
        if contradictory(&mut state, entry)?.0 {
            summary.contradictory += 1;
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let point = Point { block, index };
            match instruction {
                IrInstruction::Define { operation, .. } => {
                    for operand in operation.operands() {
                        let value = state.class(operand)?;
                        if matches!(state.type_of(value), Some(CheckedType::Integer(_))) {
                            summary.intervals.push(interval(&mut state, point, value)?);
                        }
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let posed = pose(&mut state, point, proof, &mut summary.shortcut)?;
                    summary.invariants.push(posed);
                }
                _ => {}
            }
        }
    }
    Ok(summary)
}

/// The outcome of `goal` at `point`, counting it in `shortcut` where the
/// shortcut proved it.
fn judged(
    state: &mut State<'_>,
    point: Point,
    goal: &Relation<ValueId>,
    shortcut: &mut usize,
) -> Result<Outcome, StateFailure> {
    let judgment = judge(state, point, goal)?;
    *shortcut += judgment.work.shortcut;
    Ok(judgment.outcome)
}

/// A local invariant's relation, as the new formation formed it, judged at
/// its point.
fn pose(
    state: &mut State<'_>,
    point: Point,
    proof: &CheckedSourceProof,
    shortcut: &mut usize,
) -> Result<Posed, StateFailure> {
    let name = proof.name.clone();
    let Some(Formed::Plain(relation)) = formed_at(Site::LocalInvariant, &proof.node_path) else {
        return Ok(Posed { name, outcome: None });
    };
    let goal = over_values(&relation, &mut |read| state.value_of(point, read))?;
    Ok(Posed {
        name,
        outcome: match goal {
            Some(goal) => Some(judged(state, point, &goal, shortcut)?),
            None => None,
        },
    })
}

/// A relation over the values `value` names for its reads; `None` where a
/// read names none or a coefficient leaves i128.
fn over_values(
    relation: &Relation<Read>,
    value: &mut dyn FnMut(&Read) -> Result<Option<ValueId>, StateFailure>,
) -> Result<Option<Relation<ValueId>>, StateFailure> {
    let mut missing = None;
    let mapped = relation.map_keys(&mut |read| match value(read) {
        Ok(Some(value)) => Linear {
            terms: vec![(value, 1)],
            constant: 0,
        },
        Ok(None) => {
            missing.get_or_insert(Ok(()));
            Linear::<ValueId>::constant(0)
        }
        Err(failure) => {
            missing = Some(Err(failure));
            Linear::<ValueId>::constant(0)
        }
    });
    match (missing, mapped) {
        (Some(Err(failure)), _) => Err(failure),
        (Some(Ok(())), _) | (None, Err(_)) => Ok(None),
        (None, Ok(goal)) => Ok(Some(goal)),
    }
}
