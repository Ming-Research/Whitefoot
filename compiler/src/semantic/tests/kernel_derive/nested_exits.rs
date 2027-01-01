//! [STATE-4, DER-1] a fact that holds where nested loops are left, each from
//! every loop inside it: as many paths as each level doubles, and one entry.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Judged, Outcome, Shortcuts, judge};
use crate::semantic::kernel::state::Point;
use crate::semantic::kernel::state::conditions::counted;
use crate::semantic::kernel::state::facts::Fact;

use super::reads::Posed;

fn exits(depth: usize) -> String {
    let pad = |level: usize| "  ".repeat(depth - level + 1);
    let mut body = format!("{0}if m >= 5_u64 {{\n{0}  return unit;\n{0}}}\n", pad(0));
    let mut condition = 0;
    for level in 1..=depth {
        let inner = pad(level - 1);
        for outer in level..=depth {
            condition += 1;
            let _ = write!(
                body,
                "{inner}if n == {condition}_u64 {{\n{inner}  break @e{outer};\n{inner}}}\n"
            );
        }
        body = format!(
            "{0}loop @e{level} {{\n{body}{inner}break @e{level};\n{0}}}\n",
            pad(level)
        );
    }
    format!(
        "fn probe(n: u64, m: u64) -> result: unit pure {{\n{body}  invariant small: m <= 4_u64;\n  return unit;\n}}\n"
    )
}

/// The most facts where a block begins, all of them, and the alternatives of
/// their conditions read while the invariant after the loops is judged.
fn lists(depth: usize) -> [usize; 3] {
    let posed = Posed::of(&exits(depth), "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let _ = posed
        .kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    let lengths = state
        .order()
        .to_vec()
        .into_iter()
        .map(|block| {
            state
                .facts_at(Point::at(block, 0).expect("a point"))
                .expect("facts")
                .len()
        })
        .collect::<Vec<_>>();
    let (point, goal) = posed.goal(&mut state, "small");
    state.judged = Judged::default();
    counted::take();
    let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
    let read = counted::take();
    assert_eq!(outcome, Outcome::Proved, "{depth} loops");
    [
        lengths.iter().copied().max().unwrap_or(0),
        lengths.iter().sum(),
        read,
    ]
}

/// The most facts at one point grow at most five-fold where the loops double,
/// and the facts of all points and the alternatives read twenty-fold.
#[test]
fn the_facts_where_nested_loops_are_left_grow_with_the_loops_and_not_the_paths() {
    let (few, many) = (lists(6), lists(12));
    eprintln!("at 6 loops {few:?}, at 12 {many:?}");
    assert!(few[2] > 0, "the facts are under conditions");
    for ((few, many), most) in few.into_iter().zip(many).zip([5, 20, 20]) {
        assert!(many <= most * few, "{few} at 6 loops, {many} at 12");
    }
}

/// [STATE-4] a loop left from inside a branch whose other arm is left out,
/// and after it: every arrival passed the call, so what it states holds there
/// under no condition, and the state's check of its facts says so. It still
/// refuses a fact of the call's result where the function begins.
#[test]
fn a_fact_of_a_call_every_arm_not_left_out_passed_is_defined_where_the_loop_is_left() {
    let items = "fn cap(v: u64) -> r: u64 pure contract {\n  ensures v <= r;\n  ensures r <= 1_u64;\n} {\n  loop {\n    continue;\n  }\n}\n\nfn probe(n: u64, m: u64, a: u64) -> result: unit pure contract {\n  requires n <= 1_u64;\n} {\n  loop @e {\n    if n <= 1_u64 {\n      let k = cap(v: a);\n      invariant inside: k <= 1_u64;\n      if m <= 1_u64 {\n        break @e;\n      }\n    }\n    break @e;\n  }\n  invariant after: a <= 1_u64;\n  return unit;\n}\n";
    let posed = Posed::of(items, "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let _ = posed
        .kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    let (point, goal) = posed.goal(&mut state, "after");
    state.judged = Judged::default();
    assert_eq!(
        judge(&mut state, point, &goal).expect("judged").outcome,
        Outcome::Proved
    );
    assert_eq!(state.validate(), Ok(()));
    let (_, of_the_call) = posed.goal(&mut state, "inside");
    let first = state.order()[0];
    state.add(
        Point::at(first, 0).expect("a point"),
        Fact::Relation(of_the_call),
    );
    assert!(
        state.validate().is_err(),
        "the call's result is not defined where the function begins"
    );
}
