//! [WAIT-3, CALL-6] Conformance checks the active verdict. Run the same
//! sources through the new walk and DER-1 to check the starter's own goals.

use super::{
    Atom, CheckedType, Claim, Derivation, Disposition, Goal, Judged, Outcome, Point, RecordKind,
};
use super::{Relation, State, ValueId, Written, answer_of, forms_from_source, kept, sum};
use crate::ir::{IrConstant, IrInstruction, IrOperation};
use crate::semantic::kernel::derive::{self, Shortcuts};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::sources::Answer;
use crate::semantic::kernel::state::StateFailure;
use crate::semantic::kernel::state::recording::KeptForm;

/// These starters owe relations over integer values. Fail if a case
/// requires a judgment outside that fragment.
pub(super) struct Relations;

impl Derivation for Relations {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Ok(
            derive::interval(state, point, value)?.map(|bounds| match bounds {
                (Some(Num::Small(lo)), Some(Num::Small(hi))) => (lo, hi),
                other => panic!("expected finite integer bounds, got {other:?}"),
            }),
        )
    }

    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure> {
        let Claim::Relation(relation) = &goal.claim else {
            panic!("expected a relation, got {goal:?}");
        };
        let mut judgment =
            derive::judge_with(state, point, &goal.assuming, relation, Shortcuts::On)?;
        // DER-1 treats domain atoms as propositional. OP-17 also admits
        // deriving the Domain cell, which for unsigned division is b != 0.
        if let Relation::Atom(Atom::Domain(atom)) = relation
            && matches!(judgment.outcome, Outcome::Open { .. })
        {
            assert!(atom.positive && atom.row.family == "/defined");
            assert!(
                matches!(atom.row.types.as_slice(), [CheckedType::Integer(ty)] if !ty.signed())
            );
            let cell = super::relation(&atom.operands[1].sum(), Written::NotEqual, &sum(&[], 0));
            judgment = derive::judge_with(state, point, &goal.assuming, &cell, Shortcuts::On)?;
            return Ok(Some(Judged::whole(judgment.outcome, goal)));
        }
        Ok(Some(Judged {
            outcome: judgment.outcome,
            residual: judgment.residual,
            endpoint: None,
            conclusion: None,
        }))
    }

    fn contradictory_with_no_case(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, StateFailure> {
        Ok(derive::contradictory_with_no_case(state, point)?.0)
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        Ok(derive::contradictory(state, point)?.0)
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        relation: &Relation<ValueId>,
    ) -> Result<bool, StateFailure> {
        derive::basis(state, point, Some(relation))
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
    let sources = form
        .sources(&mut state, &mut Relations)
        .expect("the starter's facts");
    assert!(
        sources.unanswered.is_empty(),
        "{case}: {:?}",
        sources.unanswered
    );
    assert!(
        sources.unformed.is_empty(),
        "{case}: {:?}",
        sources.unformed
    );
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
    let sources = form
        .sources(&mut state, &mut Relations)
        .expect("the loop's facts");
    let records = form
        .function
        .obligations
        .iter()
        .enumerate()
        .filter(|(_, record)| {
            super::super::obligations::kind(&form.function, record) == RecordKind::HeaderInvariant
        })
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
    assert!(
        matches!(inputs[0].1.outcome, Outcome::Open { .. }),
        "{inputs:?}"
    );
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
{}",
            super::MAIN
        );
        let forms = forms_from_source(text.as_bytes(), &["count"]);
        let form = kept(&forms, "count");
        let inputs = header_answers(form);
        assert_eq!(inputs.len(), 3, "base, continue, body end: {inputs:?}");
        for (index, (point, answer)) in inputs.iter().enumerate() {
            if index == bad {
                assert!(
                    form.form.blocks[point.block.index()]
                        .instructions
                        .iter()
                        .any(|inst| matches!(
                            inst,
                            IrInstruction::Define {
                                operation: IrOperation::Constant(IrConstant::Integer {
                                    bits: 9,
                                    ..
                                }),
                                ..
                            }
                        )),
                    "{inputs:?}"
                );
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
        (
            "neg-spawned-postcondition-before-join",
            IntegerDomain,
            "OP-17",
            "100_u8 / a",
        ),
        (
            "neg-unbound-spawn-division",
            IntegerDomain,
            "OP-17",
            "100_u8 / a",
        ),
        (
            "neg-spawned-range-term-relation-before-join",
            CallRequirement,
            "REL-6",
            "need(v: a)",
        ),
        (
            "neg-unbound-spawn-requirement",
            CallRequirement,
            "REL-6",
            "need(v: a)",
        ),
    ] {
        let original = source(case);
        let answer = starter(case, &original, kind);
        if !matches!(answer.outcome, Outcome::Open { .. })
            || !answer.payload.as_ref().is_some_and(|payload| {
                payload.rule == rule
                    && payload.construct == site
                    && payload.disposition == Disposition::Unproved
            })
        {
            failures.push(format!("{case}: expected {rule} at {site}, got {answer:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn only_the_launch_copy_meets_the_requirement() {
    let ok = "pos-range-launch-copy";
    let saved = starter(ok, &source(ok), RecordKind::CallRequirement);
    assert_eq!(saved.outcome, Outcome::Proved);
    assert_eq!(saved.payload, None);
    let bad = "neg-range-replaced-actual";
    let replaced = starter(bad, &source(bad), RecordKind::CallRequirement);
    assert_eq!(replaced.outcome, Outcome::Refuted);
    let payload = replaced.payload.unwrap();
    assert_eq!(payload.rule, "REL-6");
    assert_eq!(payload.construct, "need(v: x)");
    assert_eq!(payload.disposition, Disposition::Refuted);
}

#[test]
fn the_start_owes_its_own_requirement() {
    let case = "neg-spawn-requires-at-start";
    let answer = starter(case, &source(case), RecordKind::CallRequirement);
    assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
    assert_eq!(answer.payload.unwrap().construct, "spawn gate(x: a)");
}

#[test]
fn each_division_uses_only_its_own_joined_instance() {
    for (case, name, expected) in [
        ("pos-separate-launch-guarantees", "start", &[true, true][..]),
        ("neg-second-guarantee-before-join", "start", &[true, false]),
        ("neg-reverse-join-inner-continue", "probe", &[true, false]),
        ("neg-recursive-guarantee-before-join", "gate", &[false]),
    ] {
        let forms = forms_from_source(source(case).as_bytes(), &[name]);
        let form = kept(&forms, name);
        let mut state = form.state().unwrap();
        let sources = form.sources(&mut state, &mut Relations).unwrap();
        let answers = form
            .function
            .obligations
            .iter()
            .zip(&sources.answers)
            .filter(|(record, _)| {
                super::super::obligations::kind(&form.function, record) == RecordKind::IntegerDomain
            })
            .map(|(_, slot)| match slot {
                super::Slot::One(answer) => match answer.outcome {
                    Outcome::Proved => true,
                    Outcome::Open { .. }
                        if answer.payload.as_ref().is_some_and(|p| p.rule == "OP-17") =>
                    {
                        false
                    }
                    _ => panic!("{case}: {answer:?}"),
                },
                _ => panic!("{case}: {slot:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(answers, expected, "{case}");
    }
}

#[test]
fn analysis_places_delivery_before_the_proof_sequence() {
    use crate::ir::{IrAnalysisInstruction as A, IrProof};
    for (case, count) in [
        ("pos-joined-proof-sequence", 2),
        ("pos-proof-at-joining-block-end", 1),
    ] {
        let forms = forms_from_source(source(case).as_bytes(), &["start"]);
        let form = kept(&forms, "start");
        let mut start = None;
        let mut delivery = None;
        let mut proofs = Vec::new();
        let mut obligations = 0;
        for (point, instruction) in super::instructions(&form.form) {
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            match instruction {
                A::ContextStart {
                    start: id,
                    bound: true,
                    ..
                } => start = Some(*id),
                A::ContextAwait {
                    start: id, result, ..
                } => {
                    assert_eq!(Some(*id), start);
                    assert!(delivery.replace(point).is_none());
                    assert!(matches!(
                        &form.form.blocks[point.block.index()].instructions[point.index + 1],
                        IrInstruction::Analysis(A::Write { declares: true, value, .. }) if value == result
                    ));
                }
                A::Proof(IrProof::SourceProof(_)) => {
                    let joined = delivery.expect("delivery before proof");
                    assert_eq!(joined.block, point.block);
                    assert!(joined.index + 1 < point.index);
                    proofs.push(point);
                }
                A::Proof(IrProof::Obligation { record })
                    if super::super::obligations::kind(
                        &form.function,
                        &form.function.obligations[*record as usize],
                    ) == RecordKind::LocalInvariant =>
                {
                    assert!(
                        delivery.is_some(),
                        "{case}: proof obligation before delivery"
                    );
                    obligations += 1;
                }
                _ => {}
            }
        }
        assert_eq!((proofs.len(), obligations), (count, count), "{case}");
        let mut state = form.state().unwrap();
        let sources = form.sources(&mut state, &mut Relations).unwrap();
        assert_eq!(
            answer_of(form, &sources, RecordKind::IntegerDomain).outcome,
            Outcome::Proved
        );
        let mut previous = None;
        for (index, point) in proofs.iter().enumerate() {
            let facts = state.facts(*point).unwrap();
            if let Some(fact) = previous {
                assert!(
                    facts.contains(&fact),
                    "the previous proof is available at proof {index}"
                );
            }
            let (ir, _) = form.form.blocks[point.block.index()]
                .instructions
                .split_at(point.index);
            let record = ir
                .iter()
                .rev()
                .find_map(|instruction| match instruction {
                    IrInstruction::Analysis(A::Proof(IrProof::Obligation { record })) => {
                        Some(*record)
                    }
                    _ => None,
                })
                .expect("an obligation before each source proof");
            let super::Slot::One(answer) = &sources.answers[record as usize] else {
                panic!("missing local answer")
            };
            assert_eq!(answer.outcome, Outcome::Proved, "{case}: {answer:?}");
            let Claim::Relation(goal) = &answer.goal.claim else {
                panic!("a plain target")
            };
            previous = Some(super::Fact::Relation(goal.clone()));
        }
    }
}

#[test]
fn the_join_delivers_range_roots_and_routed_facts() {
    use super::{Fact, IrAnalysisInstruction as A, Selected};
    for (case, name, range) in [
        ("pos-range-elements-launch-copy", "start", true),
        ("neg-range-elements-replacement", "start", true),
        ("neg-routed-projected-replacement", "probe", false),
        ("pos-routed-projected-launch", "probe", false),
        ("pos-two-range-headers-at-join", "probe", true),
    ] {
        let forms = forms_from_source(source(case).as_bytes(), &[name]);
        let form = kept(&forms, name);
        let mut state = form.state().unwrap();
        // Inspect publication independently of any range goal's verdict.
        let sources = form
            .sources(
                &mut state,
                &mut super::Scripted::all(Outcome::Open { undecided: vec![] }),
            )
            .unwrap();
        let mut starts = Vec::new();
        let mut delivered = Vec::new();
        for (point, instruction) in super::instructions(&form.form) {
            match instruction {
                IrInstruction::Analysis(A::ContextStart { start, call, .. }) => {
                    starts.push((*start, state.class(call.arguments[0].value).unwrap()));
                }
                IrInstruction::Analysis(A::ContextAwait { start, result, .. }) => {
                    let index = delivered.len();
                    let (id, actual) = starts[index];
                    assert_eq!(*start, id, "same point delivers in launch order");
                    delivered.push(id);
                    let value = state.class(*result).unwrap();
                    let after = super::next(point);
                    let gives = |fact: &Fact| match fact {
                        Fact::Clause { at, .. } if range => {
                            *at == after
                                && fact.values().contains(&value)
                                && fact.values().contains(&actual)
                        }
                        Fact::When { guard, fact } if !range => {
                            matches!(guard.as_ref(),
                            Fact::Selection { value: tag, selected: Selected::Tag(_) } if *tag == value)
                                && fact.values().contains(&actual)
                        }
                        _ => false,
                    };
                    assert!(!state.facts(point).unwrap().iter().any(gives), "{case}");
                    let facts = state.facts(after).unwrap();
                    assert!(facts.iter().any(gives), "{case}: {facts:?}");
                }
                _ => {}
            }
        }
        if name == "start" {
            let needed = sources
                .own_goals()
                .find(|item| item.kind == super::super::obligations::OwnKind::RangeRequirement)
                .expect("range goal");
            let Claim::Clause { roots, .. } = &needed.answer.goal.claim else {
                panic!("a range requirement")
            };
            let (_, _, expected) = roots
                .iter()
                .find(|(root, _, _)| {
                    matches!(root, crate::semantic::kernel::relation::Root::Parameter(1))
                })
                .unwrap();
            let expected = state.read_root(*expected, &[], &[]).unwrap();
            assert_eq!(
                expected == Some(starts[0].1),
                case == "pos-range-elements-launch-copy",
                "{case}"
            );
        }
        assert_eq!(
            delivered.len(),
            if case == "pos-two-range-headers-at-join" {
                2
            } else {
                1
            },
            "{case}"
        );
    }
}

#[test]
fn an_await_must_name_its_own_bound_start() {
    use crate::ir::{IrAnalysisInstruction as A, validate::validate_function};
    let forms = forms_from_source(
        source("pos-separate-launch-guarantees").as_bytes(),
        &["start"],
    );
    let form = &kept(&forms, "start").form;
    assert_eq!(validate_function(form), Ok(()));
    let mut broken = form.clone();
    let mut first = None;
    for instruction in broken
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
    {
        if let IrInstruction::Analysis(A::ContextAwait { start, .. }) = instruction {
            if let Some(other) = first {
                *start = other;
            } else {
                first = Some(*start);
            }
        }
    }
    assert!(
        validate_function(&broken).is_err(),
        "two deliveries of the first start"
    );
}

#[test]
fn deliveries_at_branch_and_block_boundaries_prove_the_use() {
    use super::IrAnalysisInstruction as A;
    for case in [
        "pos-join-after-branch",
        "pos-spawned-postcondition-at-block-end",
        "pos-spawned-postcondition-before-a-leaving-statement",
    ] {
        let forms = forms_from_source(source(case).as_bytes(), &["start"]);
        let form = kept(&forms, "start");
        let mut state = form.state().unwrap();
        let sources = form.sources(&mut state, &mut Relations).unwrap();
        let deliveries = super::instructions(&form.form)
            .into_iter()
            .filter_map(|(point, instruction)| {
                matches!(instruction, IrInstruction::Analysis(A::ContextAwait { .. }))
                    .then_some(point)
            })
            .collect::<Vec<_>>();
        assert_eq!(deliveries.len(), 1, "{case}");
        let answer = answer_of(form, &sources, RecordKind::IntegerDomain);
        assert_eq!(answer.outcome, Outcome::Proved, "{case}: {answer:?}");
        assert_eq!(answer.payload, None);
    }
}

#[test]
fn delivery_precedes_both_inputs_of_a_counted_header() {
    let forms = forms_from_source(
        source("pos-delivery-at-counted-header").as_bytes(),
        &["main"],
    );
    let form = kept(&forms, "main");
    let inputs = header_answers(form);
    assert_eq!(inputs.len(), 2);
    let (base, _) = &inputs[0];
    let body = &form.form.blocks[base.block.index()];
    assert!(
        body.instructions[..base.index]
            .iter()
            .any(|instruction| matches!(
                instruction,
                IrInstruction::Analysis(super::IrAnalysisInstruction::ContextAwait { .. })
            ))
    );
    for (_, answer) in inputs {
        assert_eq!(answer.outcome, Outcome::Proved);
    }
}

/// The gate of the WAIT-3 cases: its two postconditions give `x >= 5`
/// over the launch copy of `x`.
const GATE: &str = "fn gate(x: u8) -> out: u8 pure waits contract {
  ensures out <= x;
  ensures out >= 5_u8;
} {
  if x < 5_u8 {
    loop {
      continue;
    }
  }
  return x;
}
";

const WAITING_MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure waits {
  return std::process::exit_status(code: 0_u8);
}
";

/// Each integer-domain answer of `name` in source order: Proved as true,
/// Open with OP-17 as false.
fn divisions(text: &str, name: &str) -> Vec<bool> {
    let forms = forms_from_source(text.as_bytes(), &[name]);
    let form = kept(&forms, name);
    let mut state = form.state().unwrap();
    let sources = form.sources(&mut state, &mut Relations).unwrap();
    form.function
        .obligations
        .iter()
        .zip(&sources.answers)
        .filter(|(record, _)| {
            super::super::obligations::kind(&form.function, record) == RecordKind::IntegerDomain
        })
        .map(|(_, slot)| match slot {
            super::Slot::One(answer) => match answer.outcome {
                Outcome::Proved => true,
                Outcome::Open { .. }
                    if answer.payload.as_ref().is_some_and(|p| p.rule == "OP-17") =>
                {
                    false
                }
                _ => panic!("{text}: {answer:?}"),
            },
            _ => panic!("{text}: {slot:?}"),
        })
        .collect()
}

/// [WAIT-3, STATE-5] A bound spawn whose binding is never named joins at
/// its block's end, so the loop body's end input holds its guarantee over
/// the launch copy of `x`, which `x` still holds there. A join before a
/// statement that can leave the block delivers before that `continue`
/// input as well. An unbound spawn delivers nothing to either input.
#[test]
fn a_body_end_join_delivers_before_the_next_input() {
    for (spawned, expected) in [
        (
            "let seen = spawn gate(x: x);",
            &[Some(true), Some(true)][..],
        ),
        ("spawn gate(x: x);", &[Some(true), Some(false)]),
        (
            "let seen = spawn gate(x: x);\n    if flag {\n      continue;\n    }",
            &[Some(true), Some(true), Some(true)],
        ),
        (
            "spawn gate(x: x);\n    if flag {\n      continue;\n    }",
            &[Some(true), Some(false), Some(false)],
        ),
    ] {
        let text = format!(
            "{GATE}
fn probe(a: u8, flag: Bool, stop: Bool) -> out: u8 pure waits {{
  let x = 5_u8;
  loop (
    invariant ready: x >= 5_u8
  ) {{
    if stop {{
      break;
    }}
    set x = a;
    {spawned}
  }}
  return x;
}}
{WAITING_MAIN}"
        );
        let forms = forms_from_source(text.as_bytes(), &["probe"]);
        let inputs = header_answers(kept(&forms, "probe"));
        let got = inputs
            .iter()
            .map(|(_, answer)| match answer.outcome {
                Outcome::Proved => Some(true),
                Outcome::Open { .. }
                    if answer.payload.as_ref().is_some_and(|p| p.rule == "REL-6") =>
                {
                    Some(false)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            got, expected,
            "{spawned}: base, then each next input in source order: {inputs:?}"
        );
    }
}

/// [WAIT-3] Each arm delivers its own starts at its own end, in launch
/// order, after an interleaved join inside the arm; the merge holds a
/// launch copy's guarantee only where every arm delivered one.
#[test]
fn arm_end_deliveries_reach_the_merge_only_from_every_arm() {
    for (otherwise, expected) in [
        (
            "let three = spawn gate(x: b);\n    let four = spawn gate(x: a);",
            [true, true],
        ),
        ("let three = spawn gate(x: b);", [false, true]),
        (
            "let four = spawn gate(x: a);\n    spawn gate(x: b);",
            [true, false],
        ),
    ] {
        let text = format!(
            "{GATE}
fn probe(a: u8, b: u8, flag: Bool) -> out: u8 pure waits {{
  if flag {{
    let one = spawn gate(x: a);
    let two = spawn gate(x: b);
    let seen = one;
  }} else {{
    {otherwise}
  }}
  let first = 100_u8 / a;
  let second = 100_u8 / b;
  return first;
}}
{WAITING_MAIN}"
        );
        assert_eq!(divisions(&text, "probe"), expected, "{otherwise}");
    }
}

/// [STATE-5, FN-1] A labeled `continue` from an inner counted loop is an
/// input of the outer counted loop, where the outer binder steps to
/// `i + 1`; the inner binder plays no part. Only the assignment of 9
/// breaks `x < i + 1`, and the failure moves with it.
#[test]
fn a_labeled_continue_steps_the_outer_binder() {
    for (on_continue, at_end, bad) in [("i", "9_u64", 2), ("9_u64", "i", 1), ("i", "i", 3)] {
        let text = format!(
            "fn count(flag: Bool) -> r: u64 pure {{
  let x = 0_u64;
  for @outer (
    i in 1_u64..3_u64,
    invariant ready: x < i
  ) {{
    for (j in 0_u64..4_u64) {{
      if flag {{
        set x = {on_continue};
        continue @outer;
      }}
    }}
    set x = {at_end};
  }}
  return x;
}}
{}",
            super::MAIN
        );
        let forms = forms_from_source(text.as_bytes(), &["count"]);
        let inputs = header_answers(kept(&forms, "count"));
        assert_eq!(
            inputs.len(),
            3,
            "base, labeled continue, body end: {inputs:?}"
        );
        for (index, (_, answer)) in inputs.iter().enumerate() {
            if index == bad {
                assert!(
                    !matches!(answer.outcome, Outcome::Proved),
                    "{on_continue}/{at_end}: {inputs:?}"
                );
                assert_eq!(answer.payload.as_ref().unwrap().rule, "REL-6");
            } else {
                assert_eq!(
                    answer.outcome,
                    Outcome::Proved,
                    "{on_continue}/{at_end} input {index}: {inputs:?}"
                );
            }
        }
    }
}

/// [STATE-5, FN-1] A labeled `continue` from an inner counted loop to an
/// outer ordinary loop is judged with no binder step, apart from the
/// outer loop's own `continue` and body end, each in source order.
#[test]
fn inputs_of_an_outer_ordinary_loop_keep_source_order() {
    for (inner, own, at_end, bad) in [
        ("1_u64", "0_u64", "2_u64", 3),
        ("2_u64", "1_u64", "0_u64", 1),
        ("0_u64", "2_u64", "1_u64", 2),
    ] {
        let text = format!(
            "fn spin(flag: Bool, other: Bool) -> r: u64 pure {{
  let x = 0_u64;
  loop @outer (
    invariant bounded: x <= 1_u64
  ) {{
    for (j in 0_u64..4_u64) {{
      if flag {{
        set x = {inner};
        continue @outer;
      }}
    }}
    if other {{
      set x = {own};
      continue;
    }}
    set x = {at_end};
  }}
}}
{}",
            super::MAIN
        );
        let forms = forms_from_source(text.as_bytes(), &["spin"]);
        let inputs = header_answers(kept(&forms, "spin"));
        assert_eq!(
            inputs.len(),
            4,
            "base, labeled continue, own continue, body end: {inputs:?}"
        );
        for (index, (_, answer)) in inputs.iter().enumerate() {
            if index == bad {
                assert_eq!(
                    answer.outcome,
                    Outcome::Refuted,
                    "{inner}/{own}/{at_end}: {inputs:?}"
                );
                assert_eq!(answer.payload.as_ref().unwrap().rule, "REL-6");
            } else {
                assert_eq!(
                    answer.outcome,
                    Outcome::Proved,
                    "{inner}/{own}/{at_end} input {index}: {inputs:?}"
                );
            }
        }
    }
}

/// [STATE-5] A counted loop's next input reads the body edge's
/// `i < upper`, so the successor `i + 1` stays within `upper`; the
/// counter's own range bounds the invariant at every input.
#[test]
fn a_counted_successor_keeps_the_body_edge_bound() {
    for (bound, proved) in [("i <= 3_u64", true), ("i <= 2_u64", false)] {
        let text = format!(
            "fn count(flag: Bool) -> r: u64 pure {{
  let x = 0_u64;
  for (
    i in 1_u64..3_u64,
    invariant ready: {bound}
  ) {{
    if flag {{
      continue;
    }}
    set x = i;
  }}
  return x;
}}
{}",
            super::MAIN
        );
        let forms = forms_from_source(text.as_bytes(), &["count"]);
        let inputs = header_answers(kept(&forms, "count"));
        assert_eq!(inputs.len(), 3, "{inputs:?}");
        assert_eq!(
            inputs[0].1.outcome,
            Outcome::Proved,
            "{bound}: the base reads i = 1"
        );
        for (_, answer) in &inputs[1..] {
            assert_eq!(
                answer.outcome == Outcome::Proved,
                proved,
                "{bound}: {inputs:?}"
            );
        }
    }
}
