//! [WAIT-3, CALL-6] Conformance checks the active verdict. Run the same
//! sources through the new walk and DER-1 to check the starter's own goals.

use super::{Atom, CheckedType, Claim, Derivation, Disposition, Goal, Judged, Outcome, Point, RecordKind};
use super::{Relation, State, ValueId, Written, answer_of, forms_from_source, kept, sum};
use crate::ir::{IrConstant, IrInstruction, IrOperation};
use crate::semantic::kernel::derive::{self, Shortcuts, number::Num};
use crate::semantic::kernel::sources::Answer;
use crate::semantic::kernel::state::recording::KeptForm;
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

fn header_answers(form: &KeptForm) -> Vec<(Point, Answer)> {
    let mut state = form.state().expect("the loop's state");
    let sources = form.sources(&mut state, &mut Relations).expect("the loop's facts");
    let records = form
        .function
        .obligations
        .iter()
        .enumerate()
        .filter(|(_, record)| super::super::obligations::kind(&form.function, record) == RecordKind::HeaderInvariant)
        .map(|(index, _)| &sources.answers[index])
        .collect::<Vec<_>>();
    match records.as_slice() {
        [super::Slot::Inputs(inputs)] => inputs.clone(),
        other => panic!("expected answers for one header invariant, got {other:?}"),
    }
}

/// [STATE-5] A break on every path leaves exactly the initial input.
#[test]
fn a_loop_that_breaks_checks_the_delivered_value_once() {
    let text = source("pos-delivery-at-loop-header");
    let forms = forms_from_source(text.as_bytes(), &["main"]);
    let inputs = header_answers(kept(&forms, "main"));
    assert_eq!(inputs.len(), 1, "{inputs:?}");
    assert_eq!(inputs[0].1.outcome, Outcome::Proved);
}

#[test]
fn a_loop_that_breaks_rejects_an_unproved_initial_input() {
    let text = source("pos-delivery-at-loop-header").replace("pending >= 0_u8", "pending >= 1_u8");
    assert!(text.contains("pending >= 1_u8"));
    let forms = forms_from_source(text.as_bytes(), &["main"]);
    let inputs = header_answers(kept(&forms, "main"));
    assert_eq!(inputs.len(), 1, "{inputs:?}");
    assert!(matches!(inputs[0].1.outcome, Outcome::Open { .. }), "{inputs:?}");
    assert_eq!(inputs[0].1.payload.as_ref().unwrap().rule, "REL-6");
}

/// [STATE-5] The source gives three inputs even when the counter update
/// has only one outgoing edge. Only the assignment of 9 breaks x < i + 1.
#[test]
fn counted_continue_and_body_end_have_separate_answers() {
    for (on_continue, at_end, bad) in [("i", "9_u64", 2), ("9_u64", "i", 1)] {
        let text = format!(
            "fn count(flag: Bool) -> r: u64 pure {{
  let x = 0_u64;
  for (
    i in 1_u64..3_u64,
    invariant ready: x < i
  ) {{
    if flag {{
      set x = {on_continue};
      continue;
    }}
    set x = {at_end};
  }}
  return x;
}}
{}", super::MAIN
        );
        let forms = forms_from_source(text.as_bytes(), &["count"]);
        let form = kept(&forms, "count");
        let inputs = header_answers(form);
        assert_eq!(inputs.len(), 3, "base, continue, body end: {inputs:?}");
        for (index, (point, answer)) in inputs.iter().enumerate() {
            if index == bad {
                assert!(form.form.blocks[point.block.index()].instructions.iter().any(|inst| matches!(
                    inst,
                    IrInstruction::Define {
                        operation: IrOperation::Constant(IrConstant::Integer { bits: 9, .. }),
                        ..
                    }
                )), "{inputs:?}");
                assert_eq!(answer.outcome, Outcome::Refuted, "{inputs:?}");
                assert_eq!(answer.payload.as_ref().unwrap().rule, "REL-6");
            } else {
                assert_eq!(answer.outcome, Outcome::Proved, "{inputs:?}");
            }
        }
    }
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
