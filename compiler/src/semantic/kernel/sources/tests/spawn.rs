//! [WAIT-3, CALL-6] Conformance checks the active verdict. Run the same
//! sources through the new walk and DER-1 to check the starter's own goals.

use super::{Atom, CheckedType, Claim, Derivation, Disposition, Goal, Judged, Outcome, Point, RecordKind};
use super::{Relation, State, ValueId, Written, answer_of, forms_from_source, kept, sum};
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
        let mut judgment = derive::judge_with(state, point, &goal.assuming, relation, Shortcuts::On)?;
        // DER-1 treats domain atoms as propositional. OP-17 also admits
        // deriving the Domain cell, which for unsigned division is b != 0.
        if let Relation::Atom(Atom::Domain(atom)) = relation
            && matches!(judgment.outcome, Outcome::Open { .. })
        {
            assert!(atom.positive && atom.row.family == "/defined");
            assert!(matches!(atom.row.types.as_slice(), [CheckedType::Integer(ty)] if !ty.signed()));
            let cell = super::relation(&atom.operands[1].sum(), Written::NotEqual, &sum(&[], 0)).unwrap();
            judgment = derive::judge_with(state, point, &goal.assuming, &cell, Shortcuts::On)?;
            return Ok(Judged::whole(judgment.outcome, goal));
        }
        Ok(Judged {
            outcome: judgment.outcome,
            residual: judgment.residual,
        })
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        Ok(derive::contradictory(state, point)?.0)
    }
}

fn source(case: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/conformance/cases")
        .join(format!("wait3-{case}.wf"));
    std::fs::read_to_string(path).expect("read the WAIT-3 case")
}

fn starter(case: &str, source: &str, kind: RecordKind) -> Answer {
    let forms = forms_from_source(source.as_bytes(), &["start"]);
    let form = kept(&forms, "start");
    let mut state = form.state().expect("the starter's state");
    let sources = form.sources(&mut state, &mut Relations).expect("the starter's facts");
    assert!(sources.unanswered.is_empty(), "{case}: {:?}", sources.unanswered);
    assert!(sources.unformed.is_empty(), "{case}: {:?}", sources.unformed);
    answer_of(form, &sources, kind).clone()
}

#[test]
fn joined_guarantees_prove_the_division() {
    let case = "pos-spawned-postcondition-after-join";
    let answer = starter(case, &source(case), RecordKind::IntegerDomain);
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
        let original = source(case);
        let without_guarantees = original.replace(" contract {\n  ensures out <= x;\n  ensures out >= 5_u8;\n}", "");
        assert_ne!(original, without_guarantees);
        let control = starter(case, &without_guarantees, kind);
        assert!(matches!(control.outcome, Outcome::Open { .. }), "{case} without guarantees: {control:?}");
        let answer = starter(case, &original, kind);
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
