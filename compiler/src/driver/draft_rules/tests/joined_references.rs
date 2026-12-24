//! [REF-1, STATE-3] References that name one of several places, under the
//! draft's rules: window rows, paired arguments and exchanges through a
//! reference a join gives, and references a loop rebinds and leaves by
//! `break`, `continue` or an inner loop. Each program's verdict is the one
//! the draft's rules named beside it give; a program accepted against them
//! would divide by zero or pass a window's bounds.

use super::{MAIN, assert_accepted, rejected};
use crate::RuleSet;

fn accepts(items: &str) {
    assert_accepted(&format!("{items}{MAIN}"), RuleSet::Draft);
}

fn rejects(items: &str, rule: &str, at: &str) {
    let source = format!("{items}{MAIN}");
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!((failure.rule_id(), cited), (Some(rule), at), "{failure}");
}

/// [STATE-3, REF-1, STATE-4, OP-10, REL-6, OP-17, CALL-6] each window row
/// through a reference a join gives moves elements of the window that arm
/// names, and both windows meet each requirement [REF-1, STATE-3, OP-10].
#[test]
fn op10_pos_window_rows_through_joined_reference() {
    accepts(
        r"fn take_twice(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 3>();
  let b = slots_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  let w = take_back(window: q);
  return 0_u64;
}

fn take_value(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 2>();
  let b = slots_new::<u64, 2>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  return 10_u64 / v;
}

fn take_place(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 1>();
  let b = slots_new::<u64, 1>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  place_back(window: q, value: 1_u64);
  return 0_u64;
}

fn take_place_by_arm(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 1>();
  let b = slots_new::<u64, 1>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  if left {
    place_back(window: &b, value: 1_u64);
  } else {
    place_back(window: &a, value: 1_u64);
  }
  return 0_u64;
}

fn insert(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 3>();
  let b = slots_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  insert_at(window: q, index: 1_u64, value: 9_u64);
  return 10_u64 / q^[1_u64];
}

fn remove(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 3>();
  let b = slots_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  set b[0_u64] = 0_u64;
  set a[0_u64] = 0_u64;
  let v = remove_at(window: q, index: 0_u64);
  return 10_u64 / q^[0_u64];
}

fn front(left: Bool, deep: Bool) -> result: u64 pure {
  let a = ring_new::<u64, 3>();
  let b = ring_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  place_front(window: q, value: 9_u64);
  let v = take_front(window: q);
  let w = take_front(window: q);
  let x = 10_u64 / v;
  return 10_u64 / w;
}

fn append_room(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 4>();
  let b = slots_new::<u64, 4>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let s = slots_new::<u64, 2>();
  place_back(window: &s, value: 1_u64);
  place_back(window: &s, value: 1_u64);
  append(destination: q, source: &s);
  place_back(window: &s, value: 1_u64);
  let v = take_back(window: q);
  return 0_u64;
}
",
    );
}

/// [STATE-3, REF-1, STATE-4, EFF-5, CALL-6, OP-17] two arguments one join
/// chooses name the places of one arm, and two joins choose apart, so the
/// postcondition relates the places each arm passed [REF-1, CALL-6].
#[test]
fn eff5_pos_arguments_chosen_by_joins() {
    accepts(
        r"fn transfer(from: &u64, to: &u64) -> result: unit reads(from), writes(to) contract {
  ensures to^ == from^;
} {
  set to^ = from^;
  return unit;
}

fn other_arm(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 0_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
    set r = &c;
  }
  transfer(from: r, to: q);
  if left {
    return 1_u64;
  }
  return 10_u64 / b;
}

fn by_arm(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 0_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
    set r = &c;
  }
  transfer(from: r, to: q);
  if left {
    return 10_u64 / b;
  }
  return 10_u64 / a;
}

fn both(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 4_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
    set r = &c;
  }
  transfer(from: r, to: q);
  let x = 10_u64 / q^;
  let y = 10_u64 / a;
  return 10_u64 / b;
}

fn two_joins(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 0_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
  }
  if deep {
    set r = &c;
  }
  transfer(from: r, to: q);
  if deep {
    return 1_u64;
  }
  return 10_u64 / q^;
}
",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-11, REL-6] an exchange of two windows of one
/// root that one join chooses exchanges that arm's pair and leaves the other
/// pair [REF-1, STATE-3].
#[test]
fn op11_pos_exchange_of_two_joined_references() {
    accepts(
        r"struct Four {
  a: Slots<u64, 1>;
  b: Slots<u64, 1>;
  c: Slots<u64, 1>;
  d: Slots<u64, 1>;
}

fn through(left: Bool, w: &Four) -> result: u64 writes(w) contract {
  requires w^.a.len == 0_u64;
  requires w^.b.len == 0_u64;
  requires w^.c.len == 1_u64;
  requires w^.d.len == 1_u64;
} {
  let q = &w^.a;
  let r = &w^.c;
  if left {
    set q = &w^.b;
    set r = &w^.d;
  }
  swap(first: q, second: r);
  place_back(window: r, value: 1_u64);
  return 0_u64;
}

fn by_arm(left: Bool, w: &Four) -> result: u64 writes(w) contract {
  requires w^.a.len == 0_u64;
  requires w^.b.len == 0_u64;
  requires w^.c.len == 1_u64;
  requires w^.d.len == 1_u64;
} {
  let q = &w^.a;
  let r = &w^.c;
  if left {
    set q = &w^.b;
    set r = &w^.d;
  }
  swap(first: q, second: r);
  if left {
    place_back(window: &w^.d, value: 1_u64);
    place_back(window: &w^.a, value: 1_u64);
  } else {
    place_back(window: &w^.c, value: 1_u64);
    place_back(window: &w^.b, value: 1_u64);
  }
  return 0_u64;
}
",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-17, REL-6] a whole struct or enum written
/// through a joined reference is read field by field at the place its arm
/// names, and an arm that returns gives the join no input [STATE-3, STATE-4].
#[test]
fn state3_pos_aggregates_through_joined_reference() {
    accepts(
        r"struct Counter {
  count: u64;
  other: u64;
}

fn field(left: Bool) -> result: u64 pure {
  let s = Counter(count: 1_u64, other: 1_u64);
  let t = Counter(count: 1_u64, other: 1_u64);
  let q = &s;
  if left {
    set q = &t;
  }
  set q^ = Counter(count: 0_u64, other: 5_u64);
  return 10_u64 / s.other;
}

fn copied(left: Bool) -> result: u64 pure {
  let s = Counter(count: 1_u64, other: 1_u64);
  let t = Counter(count: 1_u64, other: 1_u64);
  let q = &s;
  if left {
    set q = &t;
  }
  set q^ = Counter(count: 0_u64, other: 5_u64);
  let whole = t;
  return 10_u64 / whole.other;
}

fn by_arm(left: Bool) -> result: u64 pure {
  let s = Counter(count: 1_u64, other: 1_u64);
  let t = Counter(count: 1_u64, other: 1_u64);
  let q = &s;
  if left {
    set q = &t;
  }
  set q^ = Counter(count: 0_u64, other: 0_u64);
  if left {
    return 10_u64 / s.count;
  }
  return 10_u64 / t.other;
}

fn payload(left: Bool) -> result: u64 pure {
  let a = Some<u64>(value: 5_u64);
  let c = Some<u64>(value: 5_u64);
  let q = &a;
  if left {
    set q = &c;
  }
  set q^ = Some<u64>(value: 3_u64);
  match a {
    Some(value: v) => {
      return 10_u64 / v;
    }
    None() => {
      return 0_u64;
    }
  }
}

fn arm_returns(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 1>();
  let b = slots_new::<u64, 1>();
  let c = slots_new::<u64, 1>();
  place_back(window: &a, value: 1_u64);
  let q = &a;
  if left {
    if deep {
      set q = &b;
    } else {
      return 0_u64;
    }
  } else {
    set q = &c;
  }
  place_back(window: q, value: 1_u64);
  return 0_u64;
}
",
    );
}

/// [STATE-3, REF-1, STATE-4, EFF-5, CALL-6, OP-17] on the branch that pairs `a`
/// with the zero `c`, the call copies zero to `a` [REF-1, CALL-6].
#[test]
fn eff5_neg_arguments_chosen_by_one_join_zero_copied() {
    rejects(
        r"fn transfer(from: &u64, to: &u64) -> result: unit reads(from), writes(to) contract {
  ensures to^ == from^;
} {
  set to^ = from^;
  return unit;
}

fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 0_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
    set r = &c;
  }
  transfer(from: r, to: q);
  if left {
    return 10_u64 / a;
  }
  return 1_u64;
}
",
        "OP-17",
        "10_u64 / a",
    );
}

/// [STATE-3, REF-1, STATE-4, EFF-5, CALL-6, OP-17] the second join chooses the
/// source apart from the first, so `a` may receive the zero `c` [REF-1,
/// CALL-6].
#[test]
fn eff5_neg_arguments_chosen_by_two_joins_zero_copied() {
    rejects(
        r"fn transfer(from: &u64, to: &u64) -> result: unit reads(from), writes(to) contract {
  ensures to^ == from^;
} {
  set to^ = from^;
  return unit;
}

fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 0_u64;
  let d = 5_u64;
  let q = &b;
  let r = &d;
  if left {
    set q = &a;
  }
  if deep {
    set r = &c;
  }
  transfer(from: r, to: q);
  if left {
    return 10_u64 / a;
  }
  return 1_u64;
}
",
        "OP-17",
        "10_u64 / a",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, REL-6] the window one arm names holds one
/// element, so a second `take_back` is not within its length [OP-10].
#[test]
fn op10_neg_take_twice_through_joined_reference() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 2>();
  let b = slots_new::<u64, 2>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  let w = take_back(window: q);
  return 0_u64;
}
",
        "REL-6",
        "take_back(window: q)",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, OP-17] the element taken is the last of the
/// window the arm names, which one arm holds as zero [OP-10].
#[test]
fn op10_neg_taken_value_through_joined_reference_is_zero() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 2>();
  let b = slots_new::<u64, 2>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 0_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let v = take_back(window: q);
  return 10_u64 / v;
}
",
        "OP-17",
        "10_u64 / v",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, OP-17] `remove_at` on the arm that names
/// `b` moves its zero to index 0 [OP-10].
#[test]
fn op10_neg_remove_through_joined_reference_moves_a_zero() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 3>();
  let b = slots_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  set b[1_u64] = 0_u64;
  let v = remove_at(window: q, index: 0_u64);
  return 10_u64 / b[0_u64];
}
",
        "OP-17",
        "10_u64 / b[0_u64]",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, REL-6] the window one arm names has no room
/// for the elements appended [OP-10].
#[test]
fn op10_neg_append_through_joined_reference_without_room() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 4>();
  let b = slots_new::<u64, 4>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  let s = slots_new::<u64, 2>();
  place_back(window: &s, value: 1_u64);
  place_back(window: &s, value: 1_u64);
  append(destination: q, source: &s);
  return 0_u64;
}
",
        "REL-6",
        "append(destination: q, source: &s)",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, OP-17] `insert_at` places zero at index 0
/// of the window the arm names, which the divisor reads [OP-10].
#[test]
fn op10_neg_insert_through_joined_reference_at_zero() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 3>();
  let b = slots_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  insert_at(window: q, index: 0_u64, value: 0_u64);
  return 10_u64 / b[0_u64];
}
",
        "OP-17",
        "10_u64 / b[0_u64]",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-10, OP-17] `place_front` places zero at index 0
/// of the ring the arm names, which the divisor reads [OP-10].
#[test]
fn op10_neg_place_front_through_joined_reference() {
    rejects(
        r"fn probe(left: Bool, deep: Bool) -> result: u64 pure {
  let a = ring_new::<u64, 3>();
  let b = ring_new::<u64, 3>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  if left {
    set q = &b;
  }
  place_front(window: q, value: 0_u64);
  return 10_u64 / b[0_u64];
}
",
        "OP-17",
        "10_u64 / b[0_u64]",
    );
}

/// [OP-10, STATE-3, DER-1, OP-17] `insert_at` places zero at index 0, which the
/// divisor reads, and the element before index 0 is no element [OP-10].
#[test]
fn op10_neg_insert_at_index_zero() {
    rejects(
        r"fn probe(k: u64) -> result: u64 pure {
  let b = slots_new::<u64, 4>();
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  insert_at(window: &b, index: 0_u64, value: 0_u64);
  return 10_u64 / b[0_u64];
}
",
        "OP-17",
        "10_u64 / b[0_u64]",
    );
}

/// [STATE-3, REF-1, STATE-4, OP-11, REL-6] the exchange on the arm of `b` and
/// `d` leaves `c` full [REF-1, STATE-3].
#[test]
fn op11_neg_exchange_of_two_joined_references_other_pair() {
    rejects(
        r"struct Four {
  a: Slots<u64, 1>;
  b: Slots<u64, 1>;
  c: Slots<u64, 1>;
  d: Slots<u64, 1>;
}

fn probe(left: Bool, w: &Four) -> result: u64 writes(w) contract {
  requires w^.a.len == 0_u64;
  requires w^.b.len == 0_u64;
  requires w^.c.len == 1_u64;
  requires w^.d.len == 1_u64;
} {
  let q = &w^.a;
  let r = &w^.c;
  if left {
    set q = &w^.b;
    set r = &w^.d;
  }
  swap(first: q, second: r);
  if left {
    place_back(window: &w^.c, value: 1_u64);
  }
  return 0_u64;
}
",
        "REL-6",
        "place_back(window: &w^.c, value: 1_u64)",
    );
}

/// [STATE-3, REF-1, STATE-4, DER-1, REL-6] one input of a three-input join
/// passed an inner join whose arm names the full window [STATE-4, DER-1].
#[test]
fn state4_neg_joined_window_among_three_inputs_full() {
    rejects(
        r"fn probe(n: u64, deep: Bool, low: Bool) -> result: u64 pure {
  let a = slots_new::<u64, 1>();
  let b = slots_new::<u64, 1>();
  let c = slots_new::<u64, 1>();
  let d = slots_new::<u64, 1>();
  place_back(window: &b, value: 1_u64);
  let q = &a;
  match n {
    0_u64 => {
      if deep {
        set q = &b;
      }
    }
    1_u64 => {
      if low {
        set q = &c;
      }
    }
    else => {
      set q = &d;
    }
  }
  place_back(window: q, value: 1_u64);
  return 0_u64;
}
",
        "REL-6",
        "place_back(window: q, value: 1_u64)",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17] a reference rebound just before a `break`
/// names `b` after the loop [REF-1, STATE-4].
#[test]
fn state5_neg_reference_rebound_before_a_break() {
    rejects(
        r"fn probe(n: u64) -> result: u64 pure {
  let a = 1_u64;
  let b = 2_u64;
  let q = &a;
  for (i in 0_u64..n) {
    if i > 3_u64 {
      set q = &b;
      break;
    }
  }
  set q^ = 0_u64;
  return 10_u64 / b;
}
",
        "OP-17",
        "10_u64 / b",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17, FN-1] an inner loop rebinds the reference
/// and continues the outer loop, whose exit then writes `l.third` through it
/// [REF-1, FN-1].
#[test]
fn state5_neg_reference_rebound_before_an_outer_continue() {
    rejects(
        r"struct Three {
  first: u64;
  second: u64;
  third: u64;
}

fn probe(n: u64, flag: Bool, l: &Three) -> result: u64 writes(l) {
  let q = &l^.first;
  for @outer (i in 0_u64..n) {
    for (j in 0_u64..n) {
      if flag {
        set q = &l^.third;
        continue @outer;
      }
    }
    set q = &l^.second;
  }
  if l^.third != 0_u64 {
    set q^ = 0_u64;
    return 10_u64 / l^.third;
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / l^.third",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17, OWN-7] a cursor and one kept from the
/// previous iteration have unknown tails of their own and may name one node
/// [REF-1, OWN-7].
#[test]
fn state5_neg_reference_kept_from_the_previous_iteration() {
    rejects(
        r"struct Node {
  value: u64;
  other: u64;
  next: Option<Box<Node>>;
}

fn probe(root: &Node) -> result: u64 writes(root) {
  let q = root;
  let old = root;
  for (i in 0_u64..2_u64) {
    if old^.value != 0_u64 {
      set q^.value = 0_u64;
      return 10_u64 / old^.value;
    }
    set old = q;
    match q^.next {
      Some(value: child) => {
        set q = &child^.inner;
      }
      None() => {
        break;
      }
    }
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / old^.value",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17, OWN-7] an element reference carried from
/// the previous iteration has a subscript of its own, which may be this
/// iteration's [REF-1].
#[test]
fn state5_neg_element_reference_of_the_previous_iteration() {
    rejects(
        r"fn probe(n: u64, items: &[u64]) -> result: u64 writes(items) {
  if items^.len > 0_u64 {
    let p = &items^[0_u64];
    for (i in 0_u64..n) {
      if i < items^.len {
        if items^[i] != 0_u64 {
          set p^ = 0_u64;
          return 10_u64 / items^[i];
        }
        set p = &items^[i];
      }
    }
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / items^[i]",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17, REF-4, OWN-7] a range reference the loop
/// rebinds has endpoints of its own, so a write through it may write an element
/// outside the entering range [REF-1, REF-4].
#[test]
fn state5_neg_range_cursor_reaches_another_element() {
    rejects(
        r"fn probe(n: u64, items: &[u64]) -> result: u64 writes(items) {
  if items^.len > 4_u64 {
    let q = &items^[0_u64..1_u64];
    for (i in 0_u64..4_u64) {
      let next = i + 1_u64;
      if n > i {
        set q = &items^[i..next];
      }
    }
    if items^[1_u64] != 0_u64 {
      if q^.len > 0_u64 {
        set q^[0_u64] = 0_u64;
        return 10_u64 / items^[1_u64];
      }
    }
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / items^[1_u64]",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17, OWN-7] the subscript an inner loop leaves
/// selects any element, not the entering one [REF-1].
#[test]
fn state5_neg_index_carried_out_of_an_inner_loop() {
    rejects(
        r"fn probe(n: u64, items: &[u64]) -> result: u64 writes(items) {
  if items^.len > 4_u64 {
    let q = &items^[0_u64];
    for (i in 0_u64..n) {
      let at = 0_u64;
      for (j in 0_u64..4_u64) {
        set at = j;
      }
      if at < items^.len {
        set q = &items^[at];
      }
    }
    if items^[3_u64] != 0_u64 {
      set q^ = 0_u64;
      return 10_u64 / items^[3_u64];
    }
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / items^[3_u64]",
    );
}

/// [REF-1, OWN-7, STATE-5, OP-17] a loop that forms the reference again at the
/// index `i` it never writes captures the same value [OWN-7, STATE-5], so the
/// reference stays at or below `items[i]`, apart from `items[k]` [REF-1].
#[test]
fn ref1_pos_loop_reforms_a_reference_at_an_unchanged_index() {
    accepts(
        r"fn same_shape(flag: Bool, i: u64, k: u64, items: &[u64]) -> result: u64 writes(items) {
  if i < items^.len {
    if k < items^.len {
      if k != i {
        let q = &items^[i];
        for (j in 0_u64..4_u64) {
          if flag {
            set q = &items^[i];
          }
        }
        if items^[k] != 0_u64 {
          set q^ = 0_u64;
          return 10_u64 / items^[k];
        }
      }
    }
  }
  return 0_u64;
}

struct Point {
  x: u64;
  y: u64;
}

fn other_field(flag: Bool, i: u64, k: u64, items: &[Point]) -> result: u64 writes(items) {
  if i < items^.len {
    if k < items^.len {
      if k != i {
        let q = &items^[i].x;
        for (j in 0_u64..4_u64) {
          if flag {
            set q = &items^[i].y;
          }
        }
        if items^[k].x != 0_u64 {
          set q^ = 0_u64;
          return 10_u64 / items^[k].x;
        }
      }
    }
  }
  return 0_u64;
}
",
    );
}

/// [REF-1, STATE-3, STATE-5, OP-17] the loop changes the index through a
/// reference to it, so the subscript it captures on the second iteration is 3,
/// not the entering one [REF-1].
#[test]
fn state5_neg_index_changed_through_a_reference_in_the_loop() {
    rejects(
        r"fn probe(n: u64, items: &[u64]) -> result: u64 writes(items) {
  if items^.len > 4_u64 {
    let at = 0_u64;
    let r = &at;
    let q = &items^[at];
    for (i in 0_u64..n) {
      if at < items^.len {
        set q = &items^[at];
      }
      set r^ = 3_u64;
    }
    if items^[3_u64] != 0_u64 {
      set q^ = 0_u64;
      return 10_u64 / items^[3_u64];
    }
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / items^[3_u64]",
    );
}

/// [REF-1, EFF-5, STATE-5, OP-17] a call in the loop writes the place an
/// earlier iteration gave the reference it passes [STATE-5].
#[test]
fn state5_neg_call_through_a_reference_the_loop_rebinds() {
    rejects(
        r"fn zero(p: &u64) -> result: unit writes(p) {
  set p^ = 0_u64;
  return unit;
}

fn probe(n: u64) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let q = &a;
  for (i in 0_u64..n) {
    zero(p: q);
    set q = &b;
  }
  return 10_u64 / b;
}
",
        "OP-17",
        "10_u64 / b",
    );
}

/// [REF-1, OP-10, STATE-5, REL-6] the second iteration takes the one element
/// of `b`, so none is left after the loop [OP-10, STATE-5].
#[test]
fn state5_neg_take_through_a_reference_the_loop_rebinds() {
    rejects(
        r"fn probe() -> result: u64 pure {
  let a = slots_new::<u64, 2>();
  let b = slots_new::<u64, 2>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  let q = &a;
  for (i in 0_u64..2_u64) {
    if q^.len > 0_u64 {
      let v = take_back(window: q);
    }
    set q = &b;
  }
  let w = take_back(window: &b);
  return 0_u64;
}
",
        "REL-6",
        "take_back(window: &b)",
    );
}

/// [REF-1, EFF-5, STATE-5, OP-17, REL-6] calls through a reference the loop
/// rebinds between two places leave a third as it entered the loop [STATE-5].
#[test]
fn state5_pos_calls_through_a_rebound_reference_leave_another_place() {
    accepts(
        r"fn zero(p: &u64) -> result: unit writes(p) {
  set p^ = 0_u64;
  return unit;
}

fn called(n: u64) -> result: u64 pure {
  let a = 1_u64;
  let b = 1_u64;
  let c = 1_u64;
  let q = &a;
  for (i in 0_u64..n) {
    zero(p: q);
    set q = &b;
  }
  return 10_u64 / c;
}

fn taken() -> result: u64 pure {
  let a = slots_new::<u64, 2>();
  let b = slots_new::<u64, 2>();
  let c = slots_new::<u64, 2>();
  place_back(window: &a, value: 3_u64);
  place_back(window: &b, value: 4_u64);
  place_back(window: &c, value: 4_u64);
  let q = &a;
  for (i in 0_u64..2_u64) {
    if q^.len > 0_u64 {
      let v = take_back(window: q);
    }
    set q = &b;
  }
  let w = take_back(window: &c);
  return 0_u64;
}
",
    );
}

/// [OP-10, STATE-3, DER-1, OP-17] the element read at an index that may be 0
/// is the zero placed there: moving the later elements by one does not make
/// the index at least 1 [OP-10].
#[test]
fn op10_neg_insert_at_zero_read_at_any_index() {
    rejects(
        r"fn probe(j: u64) -> result: u64 pure {
  let b = slots_new::<u64, 4>();
  place_back(window: &b, value: 4_u64);
  place_back(window: &b, value: 4_u64);
  insert_at(window: &b, index: 0_u64, value: 0_u64);
  if j < 3_u64 {
    return 10_u64 / b[j];
  }
  return 0_u64;
}
",
        "OP-17",
        "10_u64 / b[j]",
    );
}

/// Probe of #1908: a loop writes the payload of one variant, and the payload
/// of the other is read after it.
#[test]
fn probe_other_variant_given() {
    accepts(
        r"enum Side {
  One(foo: u64);
  Two(left: u64);
}

fn probe(n: u64, given: Side) -> result: u64 pure {
  let m = given;
  match &m {
    One(foo: a) => {
      if a^ == 0_u64 {
        return 0_u64;
      }
    }
    Two(left: b) => {
      return 0_u64;
    }
  }
  for (i in 0_u64..n) {
    match &m {
      One(foo: c) => {
      }
      Two(left: d) => {
        set d^ = 0_u64;
      }
    }
  }
  match &m {
    One(foo: k) => {
      return 10_u64 / k^;
    }
    Two(left: l) => {
      return 0_u64;
    }
  }
}
",
    );
}

/// Probe of #1908: a loop writes the payload of one variant, and the payload
/// of the other is read after it.
#[test]
fn probe_other_variant_built() {
    accepts(
        r"enum Side {
  One(foo: u64);
  Two(left: u64);
}

fn probe(n: u64, given: Side) -> result: u64 pure {
  let m = One(foo: 1_u64);
  match &m {
    One(foo: a) => {
      if a^ == 0_u64 {
        return 0_u64;
      }
    }
    Two(left: b) => {
      return 0_u64;
    }
  }
  for (i in 0_u64..n) {
    match &m {
      One(foo: c) => {
      }
      Two(left: d) => {
        set d^ = 0_u64;
      }
    }
  }
  match &m {
    One(foo: k) => {
      return 10_u64 / k^;
    }
    Two(left: l) => {
      return 0_u64;
    }
  }
}
",
    );
}

/// Probe of #1908: a loop writes the payload of one variant, and the payload
/// of the other is read after it.
#[test]
fn probe_other_variant_unwritten() {
    accepts(
        r"enum Side {
  One(foo: u64);
  Two(left: u64);
}

fn probe(n: u64, given: Side) -> result: u64 pure {
  let m = given;
  match &m {
    One(foo: a) => {
      if a^ == 0_u64 {
        return 0_u64;
      }
    }
    Two(left: b) => {
      return 0_u64;
    }
  }
  for (i in 0_u64..n) {
    match &m {
      One(foo: c) => {
      }
      Two(left: d) => {
        let z = d^;
      }
    }
  }
  match &m {
    One(foo: k) => {
      return 10_u64 / k^;
    }
    Two(left: l) => {
      return 0_u64;
    }
  }
}
",
    );
}
