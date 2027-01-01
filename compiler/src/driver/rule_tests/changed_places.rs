//! [STATE-3, STATE-5, OP-17] The places a step changes: what a splitting row leaves of a window in
//! a row, and what a loop's header keeps where a front row stands beside another write or behind a
//! call. Each program's verdict is the one the rules named beside it give.

use super::{MAIN, assert_accepted, rejected};

fn accepts(items: &str) {
    assert_accepted(&format!("{items}{MAIN}"));
}

/// Checks that the invariant statement `at` is rejected at REL-6, and not a
/// subscript in it.
fn rejects(items: &str, at: &str) {
    let source = format!("{items}{MAIN}");
    let (failure, cited) = rejected(&source);
    assert_eq!((failure.rule_id(), cited), (Some("REL-6"), at), "{failure}");
}

/// A split at 1 of row `i`'s window, which holds two elements, between what
/// `requires` says of row `j` and the invariants of `claims`.
fn split_row(requires: &str, claims: &str) -> String {
    format!(
        "fn cut(rows: &Slots<Slots<Slots<u64, 4>, 8>, 4>, i: u64, j: u64, destination: &Slots<Slots<u64, 4>, 8>) -> result: unit writes(rows), writes(destination) contract {{
  requires i < rows^.len;
  requires j < rows^.len;
  requires rows^[i].len == 2_u64;
{requires}  requires destination^.len == 0_u64;
}} {{
  split_off(source: &rows^[i], index: 1_u64, destination: destination);
{claims}  return unit;
}}
"
    )
}

/// [OP-17, OWN-7, STATE-3] The row gives its source as `src[0..i)`, so
/// element 0 of row `i` is unchanged, and element 0 of row `j` is whether or
/// not the two rows are one.
#[test]
fn a_split_of_one_row_keeps_element_zero_of_every_row() {
    accepts(&split_row(
        "  requires rows^[i][0_u64].len == 1_u64;\n  requires rows^[j].len >= 1_u64;\n  requires rows^[j][0_u64].len == 1_u64;\n",
        "  invariant mine: rows^[i][0_u64].len == 1_u64;\n  invariant either: rows^[j][0_u64].len == 1_u64;\n",
    ));
}

/// [OP-17, OWN-7, STATE-3] Where `j` is `i` the split leaves row `j` one
/// element, and nothing separates the two subscripts.
#[test]
fn a_split_of_one_row_may_shorten_another() {
    let claim = "invariant other: rows^[j].len == 2_u64;";
    rejects(
        &split_row(
            "  requires rows^[j].len == 2_u64;\n",
            &format!("  {claim}\n"),
        ),
        claim,
    );
}

/// [STATE-5] A subscript of a changed place stands for any offset at a
/// header, so a loop that splits at 1 keeps no element there. The bound of the
/// read is derived from the header's invariant, as the first claim shows.
#[test]
fn a_loop_of_splits_keeps_no_element_at_its_header() {
    let source = |claim: &str| {
        format!(
            "fn cut(source: &Slots<Slots<u64, 4>, 8>, destination: &Slots<Slots<u64, 4>, 8>, rounds: u64) -> result: unit writes(source), writes(destination) contract {{
  requires source^.len >= 1_u64;
  requires source^[0_u64].len == 1_u64;
}} {{
  for (
    round in 0_u64..rounds,
    invariant some: source^.len >= 1_u64
  ) {{
    let rest = source^.len - 1_u64;
    let room = destination^.cap - destination^.len;
    if rest <= room {{
      split_off(source: source, index: 1_u64, destination: destination);
    }}
  }}
  {claim}
  return unit;
}}
"
        )
    };
    accepts(&source("invariant fits: source^[0_u64].len <= 4_u64;"));
    let claim = "invariant kept: source^[0_u64].len == 1_u64;";
    rejects(&source(claim), claim);
}

const ENTERED: &str = "invariant entered: cell^.inner.cap == 4_u64;";

/// [OP-17, OP-11, STATE-5] A front row keeps the ring's capacity, and an
/// exchange in the same loop gives the cell another ring.
#[test]
fn an_exchange_beside_a_front_row_renews_the_capacity() {
    let source = |exchange: &str, effects: &str| {
        format!(
            "fn turn(cell: &Box<Ring<u64>>, other: &Box<Ring<u64>>, rounds: u64, value: u64) -> result: unit {effects} contract {{
  requires cell^.inner.cap == 4_u64;
}} {{
  for (round in 0_u64..rounds) {{
    if cell^.inner.len < cell^.inner.cap {{
      place_front(window: &cell^.inner, value: value);
    }}
{exchange}  }}
  {ENTERED}
  return unit;
}}
"
        )
    };
    accepts(&source("", "writes(cell.inner)"));
    rejects(
        &source(
            "    swap(first: cell, second: other);\n",
            "writes(cell), writes(other)",
        ),
        ENTERED,
    );
}

/// [STATE-3, EFF-5, STATE-5] A function that is no operation table row
/// changes every place its effect row writes, whatever its body calls: only
/// its contract may give the ring's capacity unchanged, and a header, which
/// takes no fact of an iteration, does not keep it by that contract.
#[test]
fn a_front_row_behind_a_call_keeps_the_capacity_only_by_its_contract() {
    let source = |contract: &str| {
        format!(
            "fn push(window: &Ring<u64>, value: u64) -> result: unit writes(window) {contract}{{
  if window^.len < window^.cap {{
    place_front(window: window, value: value);
  }}
  return unit;
}}

fn turn(cell: &Box<Ring<u64>>, value: u64) -> result: unit writes(cell.inner) contract {{
  requires cell^.inner.cap == 4_u64;
}} {{
  push(window: &cell^.inner, value: value);
  {ENTERED}
  return unit;
}}
"
        )
    };
    accepts(&source(
        "contract {\n  ensures window^.cap == entry(window)^.cap;\n} ",
    ));
    rejects(&source(""), ENTERED);
    let looped = "fn push(window: &Ring<u64>, value: u64) -> result: unit writes(window) contract {
  ensures window^.cap == entry(window)^.cap;
} {
  if window^.len < window^.cap {
    place_front(window: window, value: value);
  }
  return unit;
}

fn turn(cell: &Box<Ring<u64>>, rounds: u64, value: u64) -> result: unit writes(cell.inner) contract {
  requires cell^.inner.cap == 4_u64;
} {
  for (round in 0_u64..rounds) {
    push(window: &cell^.inner, value: value);
  }
  invariant entered: cell^.inner.cap == 4_u64;
  return unit;
}
";
    rejects(looped, ENTERED);
}

/// [STATE-3, OWN-7, OP-17] A row at a window in one field changes no element
/// of the window in the other field, so each `take_back` gives what was placed
/// in its own.
#[test]
fn a_row_at_one_field_keeps_the_element_in_the_other() {
    let source = |claim: &str| {
        format!(
            "struct Pair {{
  p: Slots<u8, 1>;
  q: Slots<u8, 1>;
}}

fn both() -> result: unit pure {{
  let a = slots_new::<u8, 1>();
  let b = slots_new::<u8, 1>();
  let h = Pair(p: move a, q: move b);
  place_back(window: &h.p, value: 7_u8);
  place_back(window: &h.q, value: 9_u8);
  let x = take_back(window: &h.p);
  let y = take_back(window: &h.q);
  {claim}
  return unit;
}}
"
        )
    };
    accepts(&source("invariant taken: x == 7_u8;"));
    accepts(&source("invariant taken: y == 9_u8;"));
    rejects(
        &source("invariant taken: x == 9_u8;"),
        "invariant taken: x == 9_u8;",
    );
    rejects(
        &source("invariant taken: y == 7_u8;"),
        "invariant taken: y == 7_u8;",
    );
}
