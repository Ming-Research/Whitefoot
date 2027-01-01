//! [OP-5, DIAG-3, STOR-3, WAIT-3] what a deletion of a decided test would delay to the end of the
//! enclosing block, for each way the kept branch's block declares what its end releases or joins.
//! The reference is the specification: a condition is redundant only where the deletion "leaves an
//! admitted form that does what the program did" [OP-5], a request deletes nothing else [DIAG-3],
//! and a block's end joins its bound started strands and then releases its bindings [WAIT-3,
//! STOR-3].

use super::{
    Judgment, RedundantDeletion, SourceInput, canonical, checker_unit, decided, delete_redundant,
    limits, one, pin_decided, program, span_of, text, with_main,
};
use crate::diagnostic_repairs::redundant::redundant_fix;
use crate::semantic::kernel::redundancy::Change;
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;
use crate::syntax::views::SyntaxView;

/// `body` after `requires x < 8_u64`, as the body of a function that ends by
/// returning `x`.
pub(super) fn choose(body: &str) -> String {
    format!(
        "fn choose(x: u64) -> r: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n{body}  return x;\n}}\n"
    )
}

/// The checker rejects `items` at OP-5, and the request lists the test `test` and writes nothing.
pub(super) fn listed(name: &str, items: &str, test: &str) {
    let source = canonical(&with_main(items));
    let first =
        program(&[SourceInput::new(name, source.as_bytes())]).expect_err("the source is rejected");
    assert_eq!(first.rule_id(), Some("OP-5"), "{name}: {first}");
    let outcome = one(name, source.as_bytes());
    assert_eq!(
        text(&outcome.sources[0]),
        source,
        "{name}: nothing is deleted"
    );
    assert_eq!(outcome.rounds, 0, "{name}");
    assert_eq!(outcome.undeleted, vec![format!("{name}: {test}")]);
}

/// Runs the request with the checker's redundancy judgment of every function at once [DIAG-3].
pub(super) fn request_all(name: &str, source: &str) -> RedundantDeletion {
    delete_redundant(
        &[SourceInput::new(name, source.as_bytes())],
        limits(),
        &mut |current| {
            let judged = judge_unit(|| {
                let _ = program(current);
            })
            .expect("the states form");
            assert!(judged.stopped.is_empty(), "{judged:?}");
            let unit = checker_unit(current);
            let view = SyntaxView::new(&unit).expect("a view");
            Judgment {
                redundant: judged
                    .redundant
                    .iter()
                    .map(|(_, found)| found.repair.clone().map(|path| span_of(&view, &path)))
                    .collect(),
                other: None,
            }
        },
    )
    .expect("the request runs")
}

/// [OP-5, STOR-3] a cell bound from a value `if` or a value `match` is a
/// binding of the block its `let` stands in, whichever arm delivered it.
#[test]
fn a_cell_delivered_by_an_inner_value_form_is_released_where_its_let_stands() {
    listed(
        "value-if.wf",
        &choose(
            "  if x < 9_u64 {\n    let cell = if x < 2_u64 {\n      let low = box_new::<u64>(value: 1_u64);\n      give move low;\n    } else {\n      let high = box_new::<u64>(value: 2_u64);\n      give move high;\n    }\n    let seen = cell.inner;\n  }\n",
        ),
        "if x < 9_u64",
    );
    listed(
        "value-match.wf",
        &choose(
            "  if x < 9_u64 {\n    let cell = match x {\n      0_u64 => {\n        let low = box_new::<u64>(value: 1_u64);\n        give move low;\n      }\n      else => {\n        let high = box_new::<u64>(value: 2_u64);\n        give move high;\n      }\n    }\n    let seen = cell.inner;\n  }\n",
        ),
        "if x < 9_u64",
    );
}

/// [OP-5, OWN-13, TYPE-12] a cell a destructuring binds, a cell inside a
/// struct, and a storage whose elements are cells: each is released with work
/// at the block's end.
#[test]
fn a_cell_bound_by_a_destructuring_or_held_in_parts_is_released_at_the_block_end() {
    let pair = "struct Pair {\n  first: Box<u64>;\n  second: u64;\n}\n\n";
    listed(
        "destructured.wf",
        &format!(
            "{pair}{}",
            choose(
                "  if x < 9_u64 {\n    let made = box_new::<u64>(value: x);\n    let pair = Pair(first: move made, second: x);\n    let Pair(first: cell, second: rest) = move pair;\n    let seen = cell.inner;\n  }\n"
            )
        ),
        "if x < 9_u64",
    );
    listed(
        "held-in-a-struct.wf",
        &format!(
            "{pair}{}",
            choose(
                "  if x < 9_u64 {\n    let made = box_new::<u64>(value: x);\n    let pair = Pair(first: move made, second: x);\n    let seen = pair.second;\n  }\n"
            )
        ),
        "if x < 9_u64",
    );
    listed(
        "held-in-a-window.wf",
        &choose(
            "  if x < 9_u64 {\n    let window = slots_new::<Box<u64>, 2>();\n    let made = box_new::<u64>(value: x);\n    place_back(window: &window, value: move made);\n  }\n",
        ),
        "if x < 9_u64",
    );
}

/// [OP-5, STOR-3] the kept branch may be the `else`, and the block may end in
/// one path that returns and one that goes on: the path that goes on still
/// releases the cell at the block's end.
#[test]
fn a_kept_else_and_a_branch_that_may_return_still_delay_their_release() {
    listed(
        "kept-else.wf",
        &choose(
            "  if x >= 9_u64 {\n    let low = x;\n  } else {\n    let cell = box_new::<u64>(value: x);\n    let seen = cell.inner;\n  }\n",
        ),
        "if x >= 9_u64",
    );
    listed(
        "may-return.wf",
        &choose(
            "  if x < 9_u64 {\n    let cell = box_new::<u64>(value: x);\n    if x < 2_u64 {\n      return cell.inner;\n    }\n  }\n",
        ),
        "if x < 9_u64",
    );
}

/// A function that starts a strand holding a second handle of an object in
/// `body`, and then closes the first handle in a statement of its own, which
/// gives the state only where the strand was joined before it.
fn closes_after(body: &str) -> String {
    format!(
        "fn hold(handle: Shared<u64>) -> r: u64 pure waits {{\n  let seen = 0_u64;\n  atomic count = &handle {{\n    set seen = count^;\n  }}\n  return seen;\n}}\n\nfn choose(x: u64) -> last: Bool pure waits contract {{\n  requires x < 8_u64;\n}} {{\n  let kept = shared_new::<u64>(value: 0_u64);\n  let second = shared_share::<u64>(shared: &kept);\n{body}  let closed = shared_close::<u64>(shared: move kept);\n  match closed {{\n    Some(value: state) => {{\n      return True();\n    }}\n    None() => {{\n      return False();\n    }}\n  }}\n}}\n"
    )
}

/// A value `if` whose then branch starts the strand and ends by `last`.
fn delivers_after_a_start(last: &str) -> String {
    closes_after(&format!(
        "  let chosen = if x < 9_u64 {{\n    let seen = spawn hold(handle: move second);\n{last}  }} else {{\n    release::<Shared<u64>>(value: move second);\n    give 2_u64;\n  }}\n"
    ))
}

fn delayed(condition: &str, value: bool) -> String {
    redundant_fix(decided(condition, value, false, &[Change::BlockEnd]), &[])
}

/// The request deletes the one test of `items`, which leaves `expected`.
fn deleted(name: &str, items: &str, expected: &str) {
    let source = canonical(&with_main(items));
    let outcome = one(name, source.as_bytes());
    assert_eq!(
        text(&outcome.sources[0]),
        canonical(&with_main(expected)),
        "{name}"
    );
    assert!(
        outcome.undeleted.is_empty(),
        "{name}: {:?}",
        outcome.undeleted
    );
}

/// [OP-5, WAIT-3] a strand a binding statement of the kept branch starts, whose
/// binding no later statement names, is joined at that block's end, before the
/// close below it. With the test deleted it is joined at the `match`, the
/// first later statement that leaves the block, after the close, which then
/// may find the strand's handle still held and give `None`
/// (`wait3-run-a-bound-spawn-is-joined-where-its-block-ends`).
#[test]
fn a_kept_branch_whose_block_joins_a_started_strand_is_listed_and_left() {
    let branch = |rest: &str| {
        closes_after(&format!(
            "  if x < 9_u64 {{\n    let seen = spawn hold(handle: move second);\n{rest}  }} else {{\n    release::<Shared<u64>>(value: move second);\n  }}\n"
        ))
    };
    let joined =
        closes_after("  let seen = spawn hold(handle: move second);\n  let done = seen;\n");
    pin_decided(
        "joins.wf",
        &branch(""),
        |condition| delayed(condition, false),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the releases and joins at the then branch's end: move the then branch's statements in front of the `if`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`; then delete the test and its else branch",
        &joined,
    );
    // A strand joined where a statement names its binding is joined there with
    // the test deleted too.
    deleted("joined.wf", &branch("    let done = seen;\n"), &joined);
}

/// [OP-5, WAIT-3, GIVE-1] a statement that delivers leaves the kept branch's
/// block, so the strand is joined before it. With the test deleted the
/// statement is the binding's value and leaves no block, and the strand is
/// joined after the close. A statement that names the started call's binding,
/// or that also returns, joins it in both.
#[test]
fn a_strand_joined_only_because_the_kept_branch_delivers_is_listed_and_left() {
    pin_decided(
        "gives.wf",
        &delivers_after_a_start("    give 1_u64;\n"),
        |condition| delayed(condition, true),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the releases and joins at the then branch's end: move the then branch's other statements in front of the `let`, and where the branch ended call `release` on each owned binding they declare and still hold and name each other binding of a call they started, as `let done = seen;` names `seen`, with the delivered value bound first where it reads one of them; then delete the test and its else branch, and bind the `let` to what the branch delivers",
        &closes_after(
            "  let seen = spawn hold(handle: move second);\n  let done = seen;\n  let chosen = 1_u64;\n",
        ),
    );
    listed(
        "gives-in-an-if.wf",
        &delivers_after_a_start(
            "    if x < 2_u64 {\n      give 1_u64;\n    } else {\n      give 3_u64;\n    }\n",
        ),
        "if x < 9_u64",
    );
    listed(
        "gives-in-a-match.wf",
        &delivers_after_a_start(
            "    let other = x;\n    match other {\n      0_u64 => {\n        give 1_u64;\n      }\n      else => {\n        give 3_u64;\n      }\n    }\n",
        ),
        "if x < 9_u64",
    );
    deleted(
        "gives-the-result.wf",
        &delivers_after_a_start("    give seen;\n"),
        &closes_after("  let seen = spawn hold(handle: move second);\n  let chosen = seen;\n"),
    );
    deleted(
        "gives-or-returns.wf",
        &delivers_after_a_start(
            "    if x < 2_u64 {\n      return True();\n    } else {\n      give 3_u64;\n    }\n",
        ),
        &closes_after(
            "  let seen = spawn hold(handle: move second);\n  let chosen = if x < 2_u64 {\n    return True();\n  } else {\n    give 3_u64;\n  }\n",
        ),
    );
}

/// [DIAG-3] a decided test stops no deletion: the request deletes the
/// redundant ones of the same unit, after it and around it, and lists the
/// decided one once.
#[test]
fn a_decided_test_beside_and_inside_redundant_ones_is_the_one_left() {
    let decided = "  if x < 9_u64 {\n    let cell = box_new::<u64>(value: x);\n    let seen = cell.inner;\n  }\n";
    let beside = canonical(&with_main(&choose(&format!(
        "  let y = x;\n{decided}  if x < 10_u64 {{\n    set y = 1_u64;\n  }}\n"
    ))));
    let expected = canonical(&with_main(&choose(&format!(
        "  let y = x;\n{decided}  set y = 1_u64;\n"
    ))));
    let outcome = request_all("beside.wf", &beside);
    assert_eq!(text(&outcome.sources[0]), expected);
    assert_eq!(
        outcome.undeleted,
        vec!["beside.wf: if x < 9_u64".to_owned()]
    );
    let around = canonical(&with_main(&choose(&format!(
        "  if x < 10_u64 {{\n{decided}  }}\n"
    ))));
    let expected = canonical(&with_main(&choose(decided)));
    let outcome = request_all("around.wf", &around);
    assert_eq!(text(&outcome.sources[0]), expected);
    assert_eq!(
        outcome.undeleted,
        vec!["around.wf: if x < 9_u64".to_owned()]
    );
}

/// [OP-5, WAIT-3] a strand the enclosing block started before the `if` is
/// joined at the first later statement whose executable subtree names its
/// binding or leaves the block (`wait3-pos-spawned-postcondition-before-a-leaving-statement`),
/// so an `if` with a `return` in either branch, or that names the binding,
/// joins it before the close. With the test deleted no such statement stands
/// before the close, which then may find the strand's handle still held and
/// give `None`: the deletion does not do what the program did
/// (`wait3-run-an-if-that-may-return-joins-an-earlier-strand`).
#[test]
fn a_test_whose_branches_join_an_earlier_strand_is_listed_and_left() {
    let started = "  let seen = spawn hold(handle: move second);\n";
    listed(
        "dead-return.wf",
        &closes_after(&format!(
            "{started}  if x >= 9_u64 {{\n    return False();\n  }}\n"
        )),
        "if x >= 9_u64",
    );
    listed(
        "dead-name.wf",
        &closes_after(&format!(
            "{started}  let y = x;\n  if x >= 9_u64 {{\n    set y = seen;\n  }}\n"
        )),
        "if x >= 9_u64",
    );
    listed(
        "dead-later-link.wf",
        &closes_after(&format!(
            "{started}  let y = x;\n  if x < 2_u64 {{\n    set y = 3_u64;\n  }} else if x >= 9_u64 {{\n    return False();\n  }}\n"
        )),
        "if x >= 9_u64",
    );
}

/// The controls of the test above and of a strand the kept block starts: one
/// joined before the `if`, one no branch concerns, one started by a whole
/// statement, which the function's end joins either way [WAIT-3], and one a
/// block inside the kept branch starts and joins.
#[test]
fn a_test_that_moves_no_join_is_deleted() {
    let started = "  let seen = spawn hold(handle: move second);\n";
    let dead = "  if x >= 9_u64 {\n    return False();\n  }\n";
    let joined = format!("{started}  let done = seen;\n");
    deleted(
        "joined-before.wf",
        &closes_after(&format!("{joined}{dead}")),
        &closes_after(&joined),
    );
    let kept = "  let y = x;\n";
    deleted(
        "no-join.wf",
        &closes_after(&format!(
            "{started}{kept}  if x < 9_u64 {{\n    set y = 3_u64;\n  }}\n"
        )),
        &closes_after(&format!("{started}{kept}  set y = 3_u64;\n")),
    );
    deleted(
        "whole-statement.wf",
        &closes_after(
            "  if x < 9_u64 {\n    spawn hold(handle: move second);\n  } else {\n    release::<Shared<u64>>(value: move second);\n  }\n",
        ),
        &closes_after("  spawn hold(handle: move second);\n"),
    );
    let inner = "  if x < 2_u64 {\n    let seen = spawn hold(handle: move second);\n  } else {\n    release::<Shared<u64>>(value: move second);\n  }\n";
    deleted(
        "inner-block.wf",
        &closes_after(&format!(
            "  if x < 9_u64 {{\n{inner}  }} else {{\n    release::<Shared<u64>>(value: move second);\n  }}\n"
        )),
        &closes_after(inner),
    );
}

/// [OP-5, WAIT-3] the kept branch may join the earlier strand itself, but only
/// in a later statement than its first: the join then comes after the first.
/// The first statement's own use of the binding, or a `return` in it, keeps it.
#[test]
fn a_kept_branch_that_joins_an_earlier_strand_later_is_listed_and_left() {
    let started = "  let seen = spawn hold(handle: move second);\n  let y = x;\n";
    let kept = |rest: &str| closes_after(&format!("{started}  if x < 9_u64 {{\n{rest}  }}\n"));
    listed(
        "names-later.wf",
        &kept("    set y = 3_u64;\n    set y = seen;\n"),
        "if x < 9_u64",
    );
    listed(
        "names-in-the-condition.wf",
        &closes_after(&format!(
            "{started}  if x < 9_u64 {{\n    set y = 3_u64;\n  }} else if seen < 2_u64 {{\n    set y = 4_u64;\n  }}\n"
        )),
        "if x < 9_u64",
    );
    deleted(
        "names-first.wf",
        &kept("    set y = seen;\n    set y = 3_u64;\n"),
        &closes_after(&format!("{started}  set y = seen;\n  set y = 3_u64;\n")),
    );
    deleted(
        "returns-first.wf",
        &kept("    if y < 2_u64 {\n      return False();\n    }\n    set y = 3_u64;\n"),
        &closes_after(&format!(
            "{started}  if y < 2_u64 {{\n    return False();\n  }}\n  set y = 3_u64;\n"
        )),
    );
}

/// [OP-5, WAIT-3] the statement that joins the strand may hold the test at any
/// depth: it stays, and joins the strand only while something else in it names
/// the binding or leaves the strand's block.
#[test]
fn a_test_inside_the_joining_statement_is_judged_by_what_stays_in_it() {
    let started = "  let seen = spawn hold(handle: move second);\n";
    let within = |first: &str, dead: &str| {
        closes_after(&format!("{started}  if x < 2_u64 {{\n{first}{dead}  }}\n"))
    };
    let dead = "    if x >= 9_u64 {\n      return False();\n    }\n";
    listed(
        "nested.wf",
        &within("    let y = x;\n", dead),
        "if x >= 9_u64",
    );
    deleted(
        "nested-beside-a-name.wf",
        &within("    let y = seen;\n", dead),
        &within("    let y = seen;\n", ""),
    );
}

/// [OP-5, WAIT-3] where no executable statement stands between the old join
/// and the new one, the deletion moves no join: the statement after the `if`
/// joins the strand too, or a block ends there.
#[test]
fn a_join_no_statement_comes_before_is_not_moved() {
    let started = "  let seen = spawn hold(handle: move second);\n";
    let dead = "  if x >= 9_u64 {\n    return False();\n  }\n";
    let done = "  let done = seen;\n";
    deleted(
        "next-names.wf",
        &closes_after(&format!("{started}{dead}{done}")),
        &closes_after(&format!("{started}{done}")),
    );
    let block = |rest: &str| {
        closes_after(&format!(
            "  if x < 2_u64 {{\n    let seen = spawn hold(handle: move second);\n{rest}  }} else {{\n    release::<Shared<u64>>(value: move second);\n  }}\n"
        ))
    };
    deleted(
        "block-ends.wf",
        &block("    if x >= 9_u64 {\n      return False();\n    }\n"),
        &block(""),
    );
    let kept = |open: &str, close: &str| {
        closes_after(&format!(
            "  if x < 2_u64 {{\n{open}    let seen = spawn hold(handle: move second);\n{close}  }} else {{\n    release::<Shared<u64>>(value: move second);\n  }}\n"
        ))
    };
    deleted(
        "both-blocks-end.wf",
        &kept(
            "    if x < 9_u64 {\n",
            "    } else {\n      release::<Shared<u64>>(value: move second);\n    }\n",
        ),
        &kept("", ""),
    );
}

/// [OP-5, DIAG-5] the repair of a test an earlier strand's join rests on, as a
/// statement and as a value.
#[test]
fn the_repairs_of_a_test_an_earlier_join_rests_on_are_pinned() {
    let words = |value: bool| {
        move |condition: &str| {
            redundant_fix(
                decided(condition, value, false, &[Change::EarlierJoin]),
                &[],
            )
        }
    };
    let started = "  let seen = spawn hold(handle: move second);\n  let y = x;\n";
    pin_decided(
        "earlier.wf",
        &closes_after(&format!(
            "{started}  if x < 9_u64 {{\n    set y = 3_u64;\n  }} else {{\n    return False();\n  }}\n"
        )),
        words(false),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the join of a call started before it: in front of the statement that joins that call, name its binding, as `let done = seen;` names `seen`; then delete the test and its else branch",
        &closes_after(&format!("{started}  let done = seen;\n  set y = 3_u64;\n")),
    );
    pin_decided(
        "earlier-value.wf",
        &closes_after(&format!(
            "{started}  let chosen = if x < 9_u64 {{\n    set y = 3_u64;\n    give 1_u64;\n  }} else {{\n    give seen;\n  }}\n"
        )),
        words(true),
        "`x < 9_u64` always holds here, and deleting the test alone would delay the join of a call started before it: in front of the statement that joins that call, name its binding, as `let done = seen;` names `seen`; then delete the test and its else branch, move the then branch's other statements in front of the `let`, and bind the `let` to what the branch delivers",
        &closes_after(&format!(
            "{started}  let done = seen;\n  set y = 3_u64;\n  let chosen = 1_u64;\n"
        )),
    );
}

/// [DIAG-3, OP-5, WAIT-3] two tests that each join the strand while the other
/// stands: each alone is redundant, and once one is deleted the other is
/// decided, so a round deletes one of them.
#[test]
fn of_two_tests_that_each_keep_a_join_one_is_deleted() {
    let started = "  let seen = spawn hold(handle: move second);\n";
    let first = "  if x >= 9_u64 {\n    return False();\n  }\n";
    let second = "  if x >= 10_u64 {\n    return False();\n  }\n";
    let source = canonical(&with_main(&closes_after(&format!(
        "{started}{first}{second}"
    ))));
    let outcome = request_all("two.wf", &source);
    assert_eq!(
        text(&outcome.sources[0]),
        canonical(&with_main(&closes_after(&format!("{started}{second}"))))
    );
    assert_eq!(outcome.rounds, 1);
    assert_eq!(outcome.undeleted, vec!["two.wf: if x >= 10_u64".to_owned()]);
}
