//! [DER-1, DER-2] programs whose judging once took several times the work for
//! each branch, join or level more: what they ask of the theory step now.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Shortcuts, judge};

use super::checked;
use super::reads::Posed;

/// The calls of the theory step while every obligation of `probe` is judged.
fn theory_calls(items: &str) -> usize {
    let (kept, _) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    let (_, work) = kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    work.theory.calls
}

/// The calls of the theory step while the invariant `name` of `probe` is
/// judged after what is before it.
fn theory_calls_of(items: &str, name: &str) -> usize {
    let posed = Posed::of(items, "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let _ = posed
        .kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    let (point, goal) = posed.goal(&mut state, name);
    judge(&mut state, point, &goal)
        .expect("judged")
        .work
        .theory
        .calls
}

/// The branches of a chain append a different number of elements each, and one
/// goal is about the element taken after them.
#[test]
fn an_element_taken_after_branches_that_append_asks_ten_times_as_much_at_most_when_they_double() {
    let window = |arms: usize| {
        let mut body = String::new();
        for more in 0..arms {
            let start = if more == 0 { "  " } else { " else " };
            let appends = "    place_back(window: v, value: k);\n".repeat(more);
            let _ = write!(body, "{start}if n == {more}_u64 {{\n{appends}  }}");
        }
        format!(
            "fn probe(v: &Slots<u64, 16>, n: u64, k: u64) -> result: unit writes(v) contract {{\n  requires v^.len >= 1_u64;\n  requires v^.len <= 8_u64;\n}} {{\n  let before = v^.len;\n{body}\n  let x = take_back(window: v);\n  invariant same: x == k;\n  return unit;\n}}\n"
        )
    };
    let [few, many] = [6, 12].map(|arms| theory_calls_of(&window(arms), "same"));
    eprintln!("{few} calls at 6 arms, {many} at 12");
    assert!(
        few > 0 && many <= 10 * few,
        "{few} calls at 6 arms, {many} at 12"
    );
}

/// `depth` references, each to one of two fields of what the one before
/// names, in a function that then does `body`.
fn descent(depth: usize, signature: &str, body: &str) -> String {
    let mut out = "struct S0 {\n  a: u64;\n  b: u64;\n}\n\n".to_owned();
    for level in 1..=depth {
        let below = level - 1;
        let _ = write!(
            out,
            "struct S{level} {{\n  a: S{below};\n  b: S{below};\n}}\n\n"
        );
    }
    let _ = writeln!(out, "fn probe(s: &S{depth}, {signature} {{");
    for level in 1..=depth {
        let from = if level == 1 {
            "s".to_owned()
        } else {
            format!("p{}", level - 1)
        };
        let _ = write!(
            out,
            "  let p{level} = &{from}^.a;\n  if n > {level}_u64 {{\n    set p{level} = &{from}^.b;\n  }}\n"
        );
    }
    out.push_str(body);
    out.push_str("}\n");
    out
}

/// A subscript with no proof, where a fact is about the value read through the
/// last reference: each level adds the same work.
#[test]
fn a_fact_read_through_a_descent_adds_the_same_calls_at_each_level() {
    let calls = [4, 6, 8, 10].map(|depth| {
        theory_calls(&descent(
            depth,
            "cells: &[u64], k: u64, n: u64) -> result: unit reads(s), writes(cells)",
            &format!(
                "  if p{depth}^.a < 5_u64 {{\n    set cells^[k] = 1_u64;\n  }}\n  return unit;\n"
            ),
        ))
    });
    eprintln!("{calls:?} calls at 4, 6, 8 and 10 levels");
    let more = calls
        .windows(2)
        .map(|pair| pair[1].saturating_sub(pair[0]))
        .collect::<Vec<_>>();
    assert!(
        more[0] > 0 && more.iter().all(|step| *step == more[0]),
        "{calls:?} at 4, 6, 8 and 10 levels"
    );
}

/// A sum of the value read through the last reference.
#[test]
fn a_value_read_through_a_descent_asks_at_most_twice_as_much_at_ten_levels_as_at_six() {
    let [few, many] = [6, 10].map(|depth| {
        theory_calls(&descent(
            depth,
            "n: u64) -> result: u64 reads(s)",
            &format!("  let v = p{depth}^.a;\n  let w = v + 1_u64;\n  return w;\n"),
        ))
    });
    eprintln!("{few} calls at 6 levels, {many} at 10");
    assert!(
        few > 0 && many <= 2 * few,
        "{few} calls at 6 levels, {many} at 10"
    );
}
