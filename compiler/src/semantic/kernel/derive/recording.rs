//! What the corpus test reads of the derivation over one function's state,
//! beside the active checker: the bounds every join records, whether each
//! block's entry state is contradictory, the interval of each integer
//! operand of each operation row at its instruction [OP-18]. Each is
//! computed twice, the second time on a state formed again. The fact
//! sources judge the obligations, local invariants and certificates
//! included, twice on their own states (`state::recording::judge_twice`).

use super::super::state::facts::Fact;
use super::super::state::{Point, State, StateFailure, Types};
use super::{Interval, contradictory, interval};
use crate::ir::{IrBlockId, IrFunction, IrInstruction};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{CheckedFunction, CheckedType};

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
        let facts = state.facts_at(entry)?;
        summary.bounds += facts
            .iter()
            .filter(|fact| {
                let body = match fact {
                    Fact::When { fact, .. } => fact.as_ref(),
                    other => other,
                };
                matches!(body, Fact::Bound { .. })
            })
            .count();
        if contradictory(&mut state, entry)?.0 {
            summary.contradictory += 1;
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let point = Point { block, index };
            if let IrInstruction::Define { operation, .. } = instruction {
                for operand in operation.operands() {
                    let value = state.class(operand)?;
                    if matches!(state.type_of(value), Some(CheckedType::Integer(_))) {
                        summary.intervals.push(interval(&mut state, point, value)?);
                    }
                }
            }
        }
    }
    Ok(summary)
}
