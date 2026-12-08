//! What the fact sources ask of the one derivation (C3) [DER-1]: the
//! interval of a value [OP-18], the outcome of a goal with what remains of
//! it, and whether a point's state is contradictory [STATE-1].
//!
//! An outcome and a residual are those of the one derivation's own
//! [`Judgment`](super::super::derive::Judgment): [`One`] gives them over the
//! one derivation ([`super::super::derive`]), and the corpus test's
//! exhaustive audit runs give them over the types' ranges alone
//! (`TypeRanges`).

use super::super::derive::number::Num;
use super::super::derive::search::Work;
use super::super::derive::{self, Outcome, Shortcuts};
use super::super::relation::Relation;
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::{Claim, Goal};
use crate::semantic::model::CheckedType;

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
    /// it [DER-1]; `None` where the derivation declines the goal, as the one
    /// derivation declines a range clause's, whose instances it does not
    /// form yet (C6).
    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure>;

    /// Whether the state at `point` is contradictory [STATE-1].
    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure>;
}

/// The one derivation [DER-1], with the work it did for the sources.
#[derive(Debug)]
pub(crate) struct One {
    pub(crate) shortcuts: Shortcuts,
    /// Every judgment's and contradiction's work so far.
    pub(crate) work: Work,
}

impl One {
    pub(crate) fn new(shortcuts: Shortcuts) -> Self {
        Self {
            shortcuts,
            work: Work::default(),
        }
    }
}

impl Derivation for One {
    /// The interval [OP-18] the one derivation gives the value, each side
    /// within the range of its integer type.
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        let Some(CheckedType::Integer(ty)) = state.type_of(value) else {
            return Ok(None);
        };
        let (least, greatest) = super::super::state::integer_range(ty);
        let Some((low, high)) = derive::interval(state, point, value)? else {
            return Ok(None);
        };
        // An integer type is at most 64 bits wide, so a side within its
        // range fits i128; a side past it is the range's end.
        let side = |bound: Option<Num>, missing: i128| match bound {
            None => missing,
            Some(Num::Small(value)) => value.clamp(least, greatest),
            Some(big) if big.is_negative() => least,
            Some(_) => greatest,
        };
        let (low, high) = (side(low, least), side(high, greatest));
        Ok((low <= high).then_some((low, high)))
    }

    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure> {
        let Claim::Relation(relation) = &goal.claim else {
            return Ok(None);
        };
        let judgment = derive::judge_assuming(state, point, &goal.assuming, relation, self.shortcuts)?;
        self.work = derive::add(self.work, judgment.work);
        Ok(Some(Judged {
            outcome: judgment.outcome,
            residual: judgment.residual,
        }))
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        let (contradictory, work) = derive::contradictory(state, point)?;
        self.work = derive::add(self.work, work);
        Ok(contradictory)
    }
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

    fn judge(&mut self, _: &mut State<'_>, _: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure> {
        Ok(Some(Judged::whole(self.outcome.clone(), goal)))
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
