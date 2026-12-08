//! What the fact sources ask of the one derivation (C3) [DER-1]: the
//! interval of a value [OP-18], the outcome of a goal with what remains of
//! it, and whether a point's state is contradictory [STATE-1].
//!
//! An outcome and a residual are those of the one derivation's own
//! [`Judgment`](super::super::derive::Judgment). Nothing implements this
//! interface over the one derivation ([`super::super::derive`]) yet, so the
//! compiler's tests give the answers.

use super::super::derive::Outcome;
use super::super::relation::Relation;
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::{Claim, Goal};

/// One goal judged: its outcome and what remains of it [DIAG-1], as the one
/// derivation's judgment holds them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Judged {
    pub(crate) outcome: Outcome,
    /// Nothing where the goal is proved, the conjuncts not proved of a
    /// conjunction, and otherwise the goal; a range clause's goal, which no
    /// relation over values states, leaves nothing.
    pub(crate) residual: Vec<Relation<ValueId>>,
}

impl Judged {
    /// `outcome` of `goal`, whose residual is the whole goal where it is not
    /// proved.
    pub(crate) fn whole(outcome: Outcome, goal: &Goal) -> Self {
        let residual = match (&outcome, &goal.claim) {
            (Outcome::Proved, _) | (_, Claim::Clause { .. }) => Vec::new(),
            (_, Claim::Relation(relation)) => vec![relation.clone()],
        };
        Self { outcome, residual }
    }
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

    /// The outcome of `goal` in the state at `point`, with what remains of
    /// it [DER-1].
    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Judged, StateFailure>;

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

    fn judge(&mut self, _: &mut State<'_>, _: Point, goal: &Goal) -> Result<Judged, StateFailure> {
        Ok(Judged::whole(self.outcome.clone(), goal))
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
    let Some(CheckedType::Integer(ty)) = state.type_of(value) else {
        return None;
    };
    if let Some(IrOperation::Constant(IrConstant::Integer { bits, .. })) = state.row(value) {
        let constant = crate::semantic::entailment::integer_value(ty, *bits);
        return Some((constant, constant));
    }
    Some(super::super::state::integer_range(ty))
}
