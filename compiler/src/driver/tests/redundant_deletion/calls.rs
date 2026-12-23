//! [OP-5, DIAG-3] a decided test whose condition calls a function: deleting
//! the test would delete the call's writes, waits and postconditions. No fact
//! source of the tests relates a call's `Bool` result to an edge yet, so the
//! edges' relations are given here: the true edge's always holds.
//!
//! A test can be decided for several reasons at once [OP-5], and its repair
//! makes up for each: the program rewritten as the words direct is compared
//! with the written one by the order of their calls, releases and joins.

use super::{Carried, SourceInput, apply, canonical, checker_unit, limits, program, redundancy, span_of, spelled, text, with_main};
use crate::diagnostic_repairs::redundant::{RedundantWords, redundant_fix};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrEnumType, IrInstruction, IrTerminator};
use crate::semantic::kernel::redundancy::{Change, EdgeRelations, Instance, Posed, Repair};
use crate::semantic::kernel::relation::Relation;
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::syntax::views::SyntaxView;

struct TrueHolds;

impl EdgeRelations for TrueHolds {
    fn edge(&mut self, _: &mut State<'_>, _: IrBlockId, tag: u32) -> Result<Option<Relation<ValueId>>, StateFailure> {
        Ok(Some(if tag == 1 { Relation::True } else { Relation::False }))
    }
}

/// A function that writes its argument, and `choose` with `body`, in
/// which `q` is a local and `flag` a parameter.
fn takes(body: &str) -> String {
    canonical(&with_main(&format!(
        "fn take_one(queue: &u64) -> taken: Bool writes(queue) {{\n  set queue^ = 0_u64;\n  return True();\n}}\n\nfn choose(x: u64, flag: Bool) -> r: u64 pure {{\n  let q = x;\n{body}  return q;\n}}\n"
    )))
}

/// The repair of each condition of `choose` in `source`, judged with the true
/// edge's relation held.
fn judged(source: &str) -> Vec<Repair<super::Span>> {
    let inputs = [SourceInput::new("calls.wf", source.as_bytes())];
    let states = Recording::keeping_all();
    if let Err(failure) = program(&inputs) {
        panic!("the active checker rejects the source: {failure}");
    }
    let (_, kept) = states.finish();
    let unit = checker_unit(&inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    let mut found = Vec::new();
    for form in &kept {
        for condition in redundancy::conditions(&form.form, &form.function) {
            let mut state = form.state().expect("the state forms");
            let judged = redundancy::condition(&mut state, &form.form, &form.function, &condition, Instance::Own, &mut TrueHolds)
                .expect("the judgment runs");
            let Posed::Judged(Some(judged)) = judged else {
                panic!("the condition is decided: {judged:?}");
            };
            found.push(judged.repair.map(|path| span_of(&view, &path)));
        }
    }
    found
}

fn changes(body: &str) -> Vec<Vec<Change>> {
    judged(&takes(body)).into_iter().map(|repair| repair.changes).collect()
}

/// The test of a condition that calls a function is decided, in a statement,
/// a later link and a value `if`, and the request leaves it and lists it. A
/// condition that is a variable or a comparison is redundant, one that a
/// call's result is bound to included.
#[test]
fn a_decided_condition_that_calls_a_function_is_listed_and_left() {
    let lost = || vec![Change::LostCall];
    let none = Vec::<Change>::new;
    let statement = "  if take_one(queue: &q) {\n    set q = 1_u64;\n  }\n";
    assert_eq!(changes(statement), [lost()]);
    assert_eq!(
        changes("  if flag {\n    set q = 1_u64;\n  } else if take_one(queue: &q) {\n    set q = 2_u64;\n  }\n"),
        [none(), lost()]
    );
    assert_eq!(
        changes("  let got = if take_one(queue: &q) {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  set q = got;\n"),
        [lost()]
    );
    assert_eq!(changes("  if x == 3_u64 {\n    set q = 1_u64;\n  }\n"), [none()]);
    // The call in the kept branch stays with it.
    assert_eq!(changes("  if flag {\n    let taken = take_one(queue: &q);\n  }\n"), [none()]);

    let source = takes(statement);
    let applied = apply(
        &[SourceInput::new("calls.wf", source.as_bytes())],
        &judged(&source),
        Carried::Deletion,
        limits(),
    )
    .expect("the request's round runs");
    assert_eq!(text(&applied.sources[0]), source);
    assert_eq!(applied.undeleted, ["calls.wf: if take_one(queue: &q)"]);
}

/// The words of the condition `condition` decided true.
fn words(condition: &str, later: bool, value: bool, several: bool, changes: &[Change]) -> String {
    redundant_fix(
        RedundantWords::Decided {
            condition,
            keep: true,
            later,
            value,
            several,
            competing: &[],
            changes,
        },
        &[],
    )
}

/// [DIAG-5] once the call's result is bound, the test of the binding is
/// redundant and its deletion keeps the call.
#[test]
fn a_test_of_the_call_s_bound_result_is_deleted_alone() {
    for (written, last, expected) in [
        (
            "  let answer = take_one(queue: &q);\n  if answer {\n    set q = 1_u64;\n  }\n",
            0,
            "  let answer = take_one(queue: &q);\n  set q = 1_u64;\n",
        ),
        (
            "  let answer = take_one(queue: &q);\n  let got = if answer {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  set q = got;\n",
            0,
            "  let answer = take_one(queue: &q);\n  let got = 1_u64;\n  set q = got;\n",
        ),
        (
            "  if flag {\n    set q = 1_u64;\n  } else {\n    let answer = take_one(queue: &q);\n    if answer {\n      set q = 2_u64;\n    }\n  }\n",
            1,
            "  if flag {\n    set q = 1_u64;\n  } else {\n    let answer = take_one(queue: &q);\n    set q = 2_u64;\n  }\n",
        ),
    ] {
        let source = takes(written);
        let repairs = judged(&source);
        assert!(repairs.iter().all(|repair| repair.changes.is_empty()));
        let applied = apply(
            &[SourceInput::new("calls.wf", source.as_bytes())],
            &repairs[last..],
            Carried::Deletion,
            limits(),
        )
        .expect("the deletion applies");
        assert!(applied.undeleted.is_empty());
        assert_eq!(text(&applied.sources[0]), takes(expected));
    }
}

/// `choose` with `body` after a first handle `kept` of a shared object and a
/// second one, which `body` may give to a started call, and then `take_one`
/// again and the close of `kept`.
fn unit(body: &str) -> String {
    canonical(&with_main(&format!(
        "fn hold(handle: Shared<u64>) -> r: u64 pure waits {{\n  let seen = 0_u64;\n  atomic count = &handle {{\n    set seen = count^;\n  }}\n  return seen;\n}}\n\nfn take_one(queue: &u64) -> taken: Bool writes(queue) {{\n  set queue^ = 0_u64;\n  return True();\n}}\n\nfn is_low(value: u64) -> low: Bool pure {{\n  let low = value < 5_u64;\n  return low;\n}}\n\nfn choose(x: u64) -> last: Bool pure waits contract {{\n  requires x < 8_u64;\n}} {{\n  let q = x;\n  let y = x;\n  let kept = shared_new::<u64>(value: 0_u64);\n  let second = shared_share::<u64>(shared: &kept);\n{body}  let again = take_one(queue: &q);\n  let closed = shared_close::<u64>(shared: move kept);\n  match closed {{\n    Some(value: state) => {{\n      return True();\n    }}\n    None() => {{\n      return False();\n    }}\n  }}\n}}\n"
    )))
}

/// What `choose` of `source` does along the true edges, in order: each call by
/// its callee's name, each start and join of a strand, and each release that
/// does work, one the compiler derives and a call of `release` alike; and what
/// deleting the test of `condition` alone would change, where it has one.
fn run(source: &str, condition: &str) -> (Vec<String>, Vec<Change>) {
    let inputs = [SourceInput::new("calls.wf", source.as_bytes())];
    let states = Recording::keeping_all();
    let _ = program(&inputs);
    let (_, kept) = states.finish();
    let unit = checker_unit(&inputs);
    let view = SyntaxView::new(&unit).expect("a view");
    let form = kept.iter().find(|form| form.function.name.ends_with("choose")).expect("choose is built");
    let mut state = form.state().expect("the state forms");
    let changes = redundancy::conditions(&form.form, &form.function)
        .iter()
        .find(|found| spelled(&inputs, span_of(&view, &found.site)) == condition)
        .map(|found| redundancy::changes(&mut state, &form.form, &form.function, found, true).expect("the changes are judged"));
    let mut events = Vec::new();
    let mut block = IrBlockId(0);
    loop {
        let body = &form.form.blocks[block.index()];
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            match instruction {
                IrAnalysisInstruction::Call { call, .. } => {
                    let site = spelled(&inputs, span_of(&view, &form.form.analysis.nodes[call.site.index()]));
                    let name = site.split(['(', ':']).next().unwrap_or_default();
                    events.push(name.to_owned());
                }
                IrAnalysisInstruction::ContextStart { .. } => events.push("start".to_owned()),
                IrAnalysisInstruction::ContextAwait { .. } => events.push("join".to_owned()),
                IrAnalysisInstruction::Release { place } => {
                    let whole = form.form.analysis.places[place.index()].steps.len();
                    let released = state
                        .place_type(Point { block, index }, *place, whole)
                        .expect("the place is read")
                        .expect("the released place has a type");
                    if state.release_does_work(released).expect("the released type is declared") {
                        events.push("release".to_owned());
                    }
                }
                _ => {}
            }
        }
        block = match &body.terminator {
            IrTerminator::Jump { target, .. } => *target,
            IrTerminator::Match {
                enum_type: IrEnumType::Bool,
                targets,
                ..
            } => targets.iter().find(|target| target.tag == 1).expect("a true edge").block,
            _ => return (events, changes.unwrap_or_default()),
        };
    }
}

/// [OP-5, DIAG-5] a test decided for more than one reason: the changes are all
/// found, the words give a step for each, and the program rewritten as they
/// direct calls, releases and joins in the written order, which the program
/// rewritten without one of the steps does not.
#[test]
fn the_repair_of_a_test_decided_for_several_reasons_makes_up_for_each() {
    use Change::{BlockEnd, EarlierJoin, LostCall};
    let start = "  let seen = spawn hold(handle: move second);\n";
    let name = "  let done = seen;\n";
    let bind = "  let answer = take_one(queue: &q);\n";
    let cell = "  let cell = box_new::<u64>(value: x);\n  set y = cell.inner;\n";
    let release = "  release::<Box<u64>>(value: move cell);\n";
    let returns = "  } else {\n    return False();\n  }\n";
    for (written, condition, changes, rewritten, wrong) in [
        // A call, and a release at the kept branch's end.
        (
            format!("  if take_one(queue: &q) {{\n{cell}  }}\n"),
            "take_one(queue: &q)",
            vec![LostCall, BlockEnd],
            format!("{bind}{cell}{release}"),
            format!("{bind}{cell}"),
        ),
        // A call, and the join of an earlier strand, which the call's
        // statement would come before.
        (
            format!("{start}  if take_one(queue: &q) {{\n    set y = 3_u64;\n{returns}"),
            "take_one(queue: &q)",
            vec![EarlierJoin, LostCall],
            format!("{start}{name}{bind}  set y = 3_u64;\n"),
            format!("{start}{bind}  set y = 3_u64;\n"),
        ),
        // The same where the kept branch's first statement names the strand's
        // binding: only the call's own statement moves the join.
        (
            format!("{start}  if take_one(queue: &q) {{\n    set y = seen;\n  }}\n"),
            "take_one(queue: &q)",
            vec![EarlierJoin, LostCall],
            format!("{start}{name}{bind}  set y = seen;\n"),
            format!("{start}{bind}  set y = seen;\n"),
        ),
        // The call names it, so its statement joins the strand.
        (
            format!("{start}  if is_low(value: seen) {{\n    set y = 3_u64;\n  }}\n"),
            "is_low(value: seen)",
            vec![LostCall],
            format!("{start}  let answer = is_low(value: seen);\n  set y = 3_u64;\n"),
            format!("{start}  set y = 3_u64;\n"),
        ),
        // A release at the kept branch's end, and an earlier strand's join.
        (
            format!("{start}  if x < 9_u64 {{\n{cell}{returns}"),
            "x < 9_u64",
            vec![EarlierJoin, BlockEnd],
            format!("{start}{name}{cell}{release}"),
            format!("{start}{cell}{release}"),
        ),
        // All three.
        (
            format!("{start}  if take_one(queue: &q) {{\n{cell}{returns}"),
            "take_one(queue: &q)",
            vec![EarlierJoin, LostCall, BlockEnd],
            format!("{start}{name}{bind}{cell}{release}"),
            format!("{start}{name}{bind}{cell}"),
        ),
    ] {
        let written = unit(&written);
        let (does, found) = run(&written, condition);
        assert_eq!(found, changes, "{written}");
        let rewritten = unit(&rewritten);
        if let Err(failure) = program(&[SourceInput::new("calls.wf", rewritten.as_bytes())]) {
            panic!("the active checker rejects the rewritten source: {failure}\n{rewritten}");
        }
        assert_eq!(run(&rewritten, condition).0, does, "{written}\n{rewritten}");
        assert_ne!(run(&unit(&wrong), condition).0, does, "a step left out shows: {written}\n{wrong}");
    }
}

/// [DIAG-5] the words for a call, alone and beside every other reason, and for
/// a later link.
#[test]
fn the_repairs_of_a_condition_that_calls_a_function_are_pinned() {
    use Change::{BlockEnd, EarlierJoin, LostCall};
    let call = "take_one(queue: &q)";
    assert_eq!(
        words(call, false, false, false, &[LostCall]),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would lose the call the condition makes: directly in front of the `if`, bind the result of the condition's call, as `let answer = take_one(queue: &q);`; then delete the test and its else branch"
    );
    assert_eq!(
        words(call, true, false, false, &[LostCall]),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would lose the call the condition makes: write this `else if` as an `else` block that first binds the result of the condition's call, as `let answer = take_one(queue: &q);`, and then tests `answer` in an `if` with this link's branches; then delete the test and its else branch"
    );
    assert_eq!(
        words("x < 9_u64", false, false, false, &[EarlierJoin, BlockEnd]),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the join of a call started before it and delay the releases and joins at the then branch's end: in front of the statement that joins that call, name its binding, as `let done = seen;` names `seen`; then move the then branch's statements in front of the `if`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`; then delete the test and its else branch"
    );
    assert_eq!(
        words(call, false, true, true, &[EarlierJoin, LostCall, BlockEnd]),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would delay the join of a call started before it, lose the call the condition makes, leave the `let` no form to take and delay the releases and joins at the then branch's end: in front of the statement that joins that call, name its binding, as `let done = seen;` names `seen`; then directly in front of the `let`, bind the result of the condition's call, as `let answer = take_one(queue: &q);`; then end the then branch in one statement that delivers on every path, such as a `give`, a `match`, or an `if` whose `else` holds the statements that now follow it; then move the then branch's other statements in front of the `let`, after that binding, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`, with the delivered value bound first where it reads one of them; then delete the test and its else branch, and bind the `let` to that statement"
    );
}
