//! [REF-4, PAR-1, PAR-2, OWN-7] pairs and loops around a segment reference's
//! length read that both checkers' permission must answer alike: written as
//! a call argument, through a reference that may name either of two runs, at a
//! segment another iteration writes, and below an element a loop replaces.

use super::super::permission::permission_of;
use crate::semantic::loop_permission::LoopVerdict;

pub(in crate::semantic::tests) const FUNCTIONS: &str = r#"const widths: Array<u64, 2> =[1_u64, 2_u64];

fn build() -> result: Box<Segments<u64>> pure {
  return box_segments_filled::<u64>(lengths: &widths[0_u64..2_u64], value: 7_u64);
}

fn ignore(run: &[u64]) -> result: unit pure {
  return unit;
}

fn fill(item: u64, window: &[u64]) -> result: unit writes(window) {
  let count = window^.len;
  for (j in 0_u64..count) {
    set window^[j] = item;
  }
  return unit;
}

fn argument_all() -> result: u64 pure {
  let s = build();
  let t = build();
  swap(first: &s, second: &t);
  ignore(run: &s.inner.all);
  return 0_u64;
}

fn argument_one() -> result: u64 pure {
  let s = build();
  let t = build();
  if s.inner.len == 0_u64 {
    return 0_u64;
  }
  ignore(run: &s.inner[0_u64]);
  swap(first: &s, second: &t);
  return 0_u64;
}

fn joined_target(left: Bool) -> result: u64 pure {
  let s = build();
  let t = build();
  let u = build();
  let r = &s.inner;
  if left {
    set r = &t.inner;
  }
  ignore(run: &r^.all);
  swap(first: &t, second: &u);
  return 0_u64;
}

fn joined_beside(left: Bool) -> result: u64 pure {
  let s = build();
  let t = build();
  let u = build();
  let v = build();
  let r = &s.inner;
  if left {
    set r = &t.inner;
  }
  ignore(run: &r^.all);
  swap(first: &u, second: &v);
  return 0_u64;
}

fn same_segment() -> result: u64 pure {
  let s = build();
  if s.inner.len == 0_u64 {
    return 0_u64;
  }
  fill(item: 4_u64, window: &s.inner[0_u64]);
  ignore(run: &s.inner[0_u64]);
  return 0_u64;
}

fn own_and_first(s: &Segments<u64>) -> result: unit writes(s) {
  let count = s^.len;
  if count == 0_u64 {
    return unit;
  }
  for (i in 0_u64..count) {
    fill(item: i, window: &s^[i]);
    ignore(run: &s^[0_u64]);
  }
  return unit;
}

fn own_and_next(s: &Segments<u64>) -> result: unit writes(s) {
  let count = s^.len;
  if count == 0_u64 {
    return unit;
  }
  let last = count - 1_u64;
  for (i in 0_u64..last) {
    let next = i + 1_u64;
    ignore(run: &s^[next]);
    fill(item: i, window: &s^[i]);
  }
  return unit;
}

fn own_and_all(s: &Segments<u64>) -> result: unit writes(s) {
  let count = s^.len;
  for (i in 0_u64..count) {
    fill(item: i, window: &s^[i]);
    ignore(run: &s^.all);
  }
  return unit;
}

fn replaced_own(rows: &Slots<Box<Segments<u64>>, 8>) -> result: unit writes(rows) {
  let count = rows^.len;
  for (i in 0_u64..count) {
    set rows^[i] = build();
    ignore(run: &rows^[i].inner.all);
  }
  return unit;
}

fn replaced_first(rows: &Slots<Box<Segments<u64>>, 8>) -> result: unit writes(rows) {
  let count = rows^.len;
  if count == 0_u64 {
    return unit;
  }
  for (i in 0_u64..count) {
    ignore(run: &rows^[0_u64].inner.all);
    set rows^[i] = build();
  }
  return unit;
}
"#;

/// A function, the callees of its pair, and whether the pair may overlap.
pub(in crate::semantic::tests) const PAIRS: [(&str, &str, &str, bool); 5] = [
    ("argument_all", "swap", "ignore", false),
    ("argument_one", "ignore", "swap", false),
    ("joined_target", "ignore", "swap", false),
    ("joined_beside", "ignore", "swap", true),
    ("same_segment", "fill", "ignore", false),
];

/// A function and whether two iterations of its loop may overlap.
pub(in crate::semantic::tests) const LOOPS: [(&str, bool); 5] = [
    ("own_and_first", false),
    ("own_and_next", false),
    ("own_and_all", true),
    ("replaced_own", true),
    ("replaced_first", false),
];

#[test]
fn a_segments_length_read_is_found_wherever_the_reference_is_formed() {
    let table = permission_of(format!("{FUNCTIONS}{}", super::MAIN).as_bytes());
    let pairs = PAIRS.map(|(name, first, second, _)| {
        let found = table
            .named(name)
            .expect("the function's table")
            .pairs
            .iter()
            .filter(|pair| pair.first.callee_name == first && pair.second.callee_name == second)
            .map(|pair| pair.verdict.is_eligible())
            .collect::<Vec<_>>();
        (name, found)
    });
    assert_eq!(pairs, PAIRS.map(|(name, _, _, granted)| (name, vec![granted])));
}

#[test]
fn a_loop_reads_the_length_of_the_segment_it_forms_and_of_no_other() {
    let table = permission_of(format!("{FUNCTIONS}{}", super::MAIN).as_bytes());
    let loops = LOOPS.map(|(name, _)| {
        let found = &table.named(name).expect("the function's table").loops;
        assert_eq!(found.len(), 1, "{name} has one loop");
        (name, matches!(found[0].verdict, LoopVerdict::PermittedEligible))
    });
    assert_eq!(loops, LOOPS);
}
