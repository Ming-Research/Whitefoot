//! What the corpus test reads of the derivation over one function's state,
//! beside the active checker: the bounds every join records, whether each
//! block's entry state is contradictory, the interval of each integer
//! operand of each operation row at its instruction [OP-18], and the
//! outcome of each local invariant at its point, with the relation the new
//! formation formed. Each is computed twice, the second time on a state
//! formed again, and a difference is a failure.

use super::super::relation::recording::{Site, formed_at};
use super::super::relation::{Formed, Linear};
use super::super::state::facts::Fact;
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure, Types};
use super::number::Num;
use super::{Outcome, contradictory, interval, judge};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrProof};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{CheckedSourceProof, CheckedType, FunctionId};

/// What the derivation found over one function.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Summary {
    /// Reachable blocks that two or more edges enter.
    pub(crate) joins: usize,
    /// Bounds among the facts where each block begins.
    pub(crate) bounds: usize,
    /// Blocks whose entry state is contradictory.
    pub(crate) contradictory: usize,
    pub(crate) intervals: Vec<Option<(Option<Num>, Option<Num>)>>,
    pub(crate) invariants: Vec<Posed>,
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
    function: FunctionId,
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
    function: FunctionId,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<Summary, StateFailure> {
    let mut state = State::new(form, function, callees, types)?;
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
                    summary.invariants.push(pose(&mut state, point, proof)?);
                }
                _ => {}
            }
        }
    }
    Ok(summary)
}

/// A local invariant's relation, as the new formation formed it, judged at
/// its point.
fn pose(state: &mut State<'_>, point: Point, proof: &CheckedSourceProof) -> Result<Posed, StateFailure> {
    let name = proof.name.clone();
    let Some(Formed::Plain(relation)) = formed_at(Site::LocalInvariant, &proof.node_path) else {
        return Ok(Posed { name, outcome: None });
    };
    let mut missing = None;
    let mapped = relation.map_keys(&mut |read| match state.value_of(point, read) {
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
        (Some(Ok(())), _) | (None, Err(_)) => Ok(Posed { name, outcome: None }),
        (None, Ok(goal)) => Ok(Posed {
            name,
            outcome: Some(judge(state, point, &goal)?.outcome),
        }),
    }
}
