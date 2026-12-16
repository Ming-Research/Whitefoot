//! [WAIT-3, CALL-6] Conformance checks the active verdict. Run the same
//! sources through the new walk and DER-1 to check the starter's own goals.

use super::{Claim, Derivation, Disposition, Goal, Judged, Outcome, Point, RecordKind, State, ValueId};
use super::{answer_of, forms_from_source, kept};
use crate::semantic::kernel::derive::{self, Shortcuts, number::Num};
use crate::semantic::kernel::sources::Answer;
use crate::semantic::kernel::state::StateFailure;

/// These starters owe relations over integer values. Fail if a case
/// requires a judgment outside that fragment.
struct Relations;

impl Derivation for Relations {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Ok(derive::interval(state, point, value)?.map(|bounds| match bounds {
            (Some(Num::Small(lo)), Some(Num::Small(hi))) => (lo, hi),
            other => panic!("expected finite integer bounds, got {other:?}"),
        }))
    }

    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Judged, StateFailure> {
        let Claim::Relation(relation) = &goal.claim else {
            panic!("expected a relation, got {goal:?}");
        };
        let judgment = derive::judge_with(state, point, &goal.assuming, relation, Shortcuts::On)?;
        Ok(Judged {
            outcome: judgment.outcome,
            residual: judgment.residual,
        })
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        Ok(derive::contradictory(state, point)?.0)
    }
}

fn starter(case: &str, kind: RecordKind) -> Answer {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/conformance/cases")
        .join(format!("wait3-{case}.wf"));
    let source = std::fs::read(path).expect("read the WAIT-3 case");
    let forms = forms_from_source(&source, &["start"]);
    let form = kept(&forms, "start");
    let mut state = form.state().expect("the starter's state");
    let sources = form.sources(&mut state, &mut Relations).expect("the starter's facts");
    assert!(sources.unanswered.is_empty(), "{case}: {:?}", sources.unanswered);
    assert!(sources.unformed.is_empty(), "{case}: {:?}", sources.unformed);
    answer_of(form, &sources, kind).clone()
}

#[test]
fn joined_guarantees_prove_the_division() {
    let answer = starter("pos-spawned-postcondition-after-join", RecordKind::IntegerDomain);
    assert_eq!(answer.outcome, Outcome::Proved);
    assert_eq!(answer.payload, None);
}

#[test]
fn missing_guarantees_leave_the_use_unproved() {
    use RecordKind::{CallRequirement, IntegerDomain};
    let mut failures = Vec::new();
    for (case, kind, rule, site) in [
        ("neg-spawned-postcondition-before-join", IntegerDomain, "OP-17", "100_u8 / a"),
        ("neg-unbound-spawn-division", IntegerDomain, "OP-17", "100_u8 / a"),
        ("neg-spawned-range-term-relation-before-join", CallRequirement, "REL-6", "need(v: a)"),
        ("neg-unbound-spawn-requirement", CallRequirement, "REL-6", "need(v: a)"),
    ] {
        let answer = starter(case, kind);
        if !matches!(answer.outcome, Outcome::Open { .. })
            || !answer.payload.as_ref().is_some_and(|payload| {
                payload.rule == rule && payload.construct == site && payload.disposition == Disposition::Unproved
            })
        {
            failures.push(format!("{case}: expected {rule} at {site}, got {answer:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
