//! [OP-5, DIAG-3] a decided test whose condition calls a function: deleting
//! the test would delete the call's writes, waits and postconditions. No fact
//! source of the tests relates a call's `Bool` result to an edge yet, so the
//! edges' relations are given here: the true edge's always holds.

use super::{Carried, SourceInput, apply, canonical, checker_unit, limits, program, redundancy, span_of, text, with_main};
use crate::diagnostic_repairs::redundant::{RedundantWords, redundant_fix};
use crate::ir::IrBlockId;
use crate::semantic::kernel::redundancy::{Change, EdgeRelations, Instance, Posed, Repair};
use crate::semantic::kernel::relation::Relation;
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{State, StateFailure};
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

fn changes(body: &str) -> Vec<Option<Change>> {
    judged(&takes(body)).iter().map(|repair| repair.change).collect()
}

/// The test of a condition that calls a function is decided, in a statement,
/// a later link and a value `if`, and the request leaves it and lists it. A
/// condition that is a variable or a comparison is redundant, one that a
/// call's result is bound to included.
#[test]
fn a_decided_condition_that_calls_a_function_is_listed_and_left() {
    let lost = Some(Change::LostCall);
    let statement = "  if take_one(queue: &q) {\n    set q = 1_u64;\n  }\n";
    assert_eq!(changes(statement), [lost]);
    assert_eq!(
        changes("  if flag {\n    set q = 1_u64;\n  } else if take_one(queue: &q) {\n    set q = 2_u64;\n  }\n"),
        [None, lost]
    );
    assert_eq!(
        changes("  let got = if take_one(queue: &q) {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  set q = got;\n"),
        [lost]
    );
    assert_eq!(changes("  if x == 3_u64 {\n    set q = 1_u64;\n  }\n"), [None]);
    // The call in the kept branch stays with it.
    assert_eq!(changes("  if flag {\n    let taken = take_one(queue: &q);\n  }\n"), [None]);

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

/// [DIAG-5] the repair binds the call's result, after which the test is
/// redundant and its deletion keeps the call.
#[test]
fn the_repair_of_a_condition_that_calls_a_function_is_pinned() {
    let words = |later: bool, value: bool| {
        redundant_fix(
            RedundantWords::LostCall {
                condition: "take_one(queue: &q)",
                keep: true,
                later,
                value,
            },
            &[],
        )
    };
    assert_eq!(
        words(false, false),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would delete its call: bind the call's result in front of the `if`, as `let answer = take_one(queue: &q);`, and test `answer` instead; that test can then be deleted alone"
    );
    assert_eq!(
        words(false, true),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would delete its call: bind the call's result in front of the `let`, as `let answer = take_one(queue: &q);`, and test `answer` instead; that test can then be deleted alone"
    );
    assert_eq!(
        words(true, false),
        "`take_one(queue: &q)` always holds here, and deleting the test alone would delete its call: write this `else if` as an `else` block whose first statement binds the call's result, as `let answer = take_one(queue: &q);`, and test `answer` instead; that test can then be deleted alone"
    );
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
        assert_eq!(repairs.iter().map(|repair| repair.change).collect::<Vec<_>>(), vec![None; last + 1]);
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
