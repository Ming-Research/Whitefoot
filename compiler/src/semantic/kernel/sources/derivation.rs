//! What the fact sources ask of the one derivation (C3) [DER-1]: the
//! interval of a value [OP-18], the outcome of a goal, and whether a point's
//! state is contradictory [STATE-1].
//!
//! The shapes are the ones the derivation's own design states, so that the
//! derivation, built beside these sources, implements this interface as it
//! stands; until then the compiler's tests give the answers.

use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::Goal;
use crate::ir::IrBlockId;

/// What the derivation concludes of a goal [DER-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    Proved,
    Refuted,
    /// Neither, the derivation having left these joins' splits undecided.
    Open { joins: Vec<IrBlockId> },
    /// Neither, the problem being over one of the derivation's ceilings.
    OverCeiling(Ceiling),
}

/// A ceiling of the one derivation [DER-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Ceiling {
    Atoms,
    Instances,
}

/// The one derivation, as the fact sources read it.
pub(crate) trait Derivation {
    /// The interval of an integer value at `point` [OP-18]; `None` where the
    /// point is contradictory or the value has none.
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure>;

    /// The outcome of `goal` in the state at `point` [DER-1].
    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Outcome, StateFailure>;

    /// Whether the state at `point` is contradictory [STATE-1].
    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure>;
}

/// The derivation the corpus test runs the sources under: each integer value
/// lies in its type's range, an integer constant is its one value, no point
/// is contradictory, and every goal has one fixed outcome.
#[cfg(test)]
pub(crate) struct TypeRanges {
    pub(crate) outcome: Outcome,
}

#[cfg(test)]
impl Derivation for TypeRanges {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        _: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Ok(type_interval(state, value))
    }

    fn judge(&mut self, _: &mut State<'_>, _: Point, _: &Goal) -> Result<Outcome, StateFailure> {
        Ok(self.outcome.clone())
    }

    fn contradictory(&mut self, _: &mut State<'_>, _: Point) -> Result<bool, StateFailure> {
        Ok(false)
    }
}

/// A value's interval from its type alone, or its one value where it is an
/// integer constant of the program.
#[cfg(test)]
pub(crate) fn type_interval(state: &State<'_>, value: ValueId) -> Option<(i128, i128)> {
    use crate::ir::{IrConstant, IrOperation};
    use crate::semantic::model::CheckedType;
    let Some(CheckedType::Integer(ty)) = state.ty(value) else {
        return None;
    };
    if let Some(IrOperation::Constant(IrConstant::Integer { bits, .. })) = state.row(value) {
        let constant = crate::semantic::entailment::integer_value(ty, *bits);
        return Some((constant, constant));
    }
    Some(super::super::state::integer_range(ty))
}
