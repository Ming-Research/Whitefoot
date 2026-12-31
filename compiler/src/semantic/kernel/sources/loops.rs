//! [STATE-5] a counted loop's binder: at the loop's header, the binder is at
//! least the lower endpoint, and at most the upper one where the lower is
//! at most the upper where the loop is entered.

use super::super::derive::Outcome;
use super::derivation::Derivation;
use super::operations::{relation, sum};
use super::{Goal, Walk};
use crate::ir::{
    IrAnalysisInstruction, IrInstruction, IrIntegerOperation, IrOperation, IrRegionKind,
    IrTerminator,
};
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::{Point, State, StateFailure};

/// The binder facts at the header `block`, where it is a counted loop's: its
/// test is the `<` of the binder's read and the upper endpoint, in the
/// loop's region, and one edge enters it.
pub(crate) fn header(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    block: usize,
) -> Result<(), StateFailure> {
    let form = state.form();
    let Some(ir) = form.blocks.get(block) else {
        return Ok(());
    };
    let IrTerminator::Match { scrutinee, .. } = &ir.terminator else {
        return Ok(());
    };
    let Some((test, current, upper)) =
        ir.instructions
            .iter()
            .enumerate()
            .find_map(|(index, instruction)| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::Integer {
                            operation: IrIntegerOperation::Less,
                            arguments,
                            ..
                        },
                    ..
                } if result == scrutinee => match arguments.as_slice() {
                    [current, upper] => Some((index, *current, *upper)),
                    _ => None,
                },
                _ => None,
            })
    else {
        return Ok(());
    };
    let counted = ir
        .origins
        .get(test)
        .and_then(|origin| form.analysis.regions.get(origin.statement.index()))
        .is_some_and(|region| matches!(region.kind, IrRegionKind::CountedLoop(_)));
    if !counted {
        return Ok(());
    }
    let Some((read, place)) =
        ir.instructions
            .iter()
            .enumerate()
            .find_map(|(index, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. })
                    if *result == current =>
                {
                    Some((index, *place))
                }
                _ => None,
            })
    else {
        return Ok(());
    };
    let Some(id) = crate::ir::IrBlockId::from_index(block) else {
        return Ok(());
    };
    let arms = state.arm_edges(id);
    let [entering] = arms.as_slice() else {
        return Ok(());
    };
    let Some(entering_block) = form.blocks.get(entering.from.index()) else {
        return Ok(());
    };
    let entry = Point {
        block: entering.from,
        index: entering_block.instructions.len(),
    };
    let Some(lower) = state.place_value(entry, place)? else {
        return Ok(());
    };
    let (binder, upper) = (state.class(current)?, state.class(upper)?);
    let at = Point {
        block: id,
        index: read + 1,
    };
    let mut facts = Vec::new();
    facts.push(Fact::Relation(relation(
        &sum(&[(lower, 1)], 0),
        Written::LessEqual,
        &sum(&[(binder, 1)], 0),
    )));
    let ordered = relation(
        &sum(&[(lower, 1)], 0),
        Written::LessEqual,
        &sum(&[(upper, 1)], 0),
    );
    if derivation
        .judge(state, entry, &Goal::relation(ordered))?
        .is_some_and(|judged| judged.outcome == Outcome::Proved)
    {
        facts.push(Fact::Relation(relation(
            &sum(&[(binder, 1)], 0),
            Written::LessEqual,
            &sum(&[(upper, 1)], 0),
        )));
    }
    Walk::publish(state, at, facts);
    Ok(())
}
