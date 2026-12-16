//! Test-only queries for the proposed restoration rule for guarded waits.

mod condition;
mod census;
mod flow;
mod tests;

pub(crate) use census::{Assessment, RestorationAnnotation, assess, assess_annotated, check_repeated_guard_coverage};
pub(crate) use tests::check_annotated_forwarder;

use super::derive::{self, Outcome, Shortcuts};
use super::sources::derivation::{Derivation, Judged};
use super::sources::{self, Claim, Context, Goal};
use super::state::recording::KeptForm;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure};

/// Form the facts read by restoration queries, including the guard at an
/// admitted atomic body's entry. Use only facts the derivation can justify.
pub(crate) fn prepared_state(form: &KeptForm) -> Result<State<'_>, StateFailure> {
    let mut state = form.state()?;
    sources::form_for_wait_restoration(
        &mut state,
        &mut Proofs,
        &Context {
            function: &form.function,
            contracts: &form.contracts,
            constants: &form.constants,
            names: &form.names,
        },
    )?;
    Ok(state)
}

struct Proofs;

impl Derivation for Proofs {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        let Some((Some(low), Some(high))) = derive::interval(state, point, value)? else {
            return Ok(None);
        };
        Ok(low.exact().narrowed().zip(high.exact().narrowed()))
    }

    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Judged, StateFailure> {
        let Claim::Relation(relation) = &goal.claim else {
            return Ok(Judged::whole(Outcome::Open { undecided: Vec::new() }, goal));
        };
        let result = derive::judge_with(state, point, &goal.assuming, relation, Shortcuts::On)?;
        Ok(Judged { outcome: result.outcome, residual: result.residual })
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        Ok(derive::contradictory(state, point)?.0)
    }
}
