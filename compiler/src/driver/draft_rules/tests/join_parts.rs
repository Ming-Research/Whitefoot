//! [STATE-4] the bounds a join records of the parts of a joined value, beside
//! the ledger's cases: what an input states of its holder other than by a call
//! (a checked row's `Ok`, a test after a selection), which inputs a payload's
//! bound is over, the fields of a reference parameter's referent, and an
//! equality with a value at the fork. The verdicts are those of STATE-4's
//! text. Each product has a domain that reads its factors' intervals and that no
//! case split gives, so only the join's bounds prove it [OP-17]. A refused
//! program overflows, or returns a value outside its postcondition, at the input
//! its test names, except where the test says that the interval rule leaves the
//! bound out.

use super::{MAIN, assert_accepted, rejected};
use crate::RuleSet;

fn accepts(items: &[&str]) {
    assert_accepted(&format!("{}{MAIN}", items.concat()), RuleSet::Draft);
}

fn refuses(items: &[&str], rule: &str, at: &str) {
    let source = format!("{}{MAIN}", items.concat());
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!((failure.rule_id(), cited), (Some(rule), at), "{failure}");
}

const READS: &str = "struct Header {
  width: u32;
  height: u32;
}

enum Read {
  Header(value: Header);
  Nothing();
}

fn read(width: u32, height: u32) -> result: Read pure contract {
  requires width <= 100_u32;
  requires height <= 100_u32;
  ensures when Header(value: h): h.width <= 100_u32;
  ensures when Header(value: h): h.height <= 100_u32;
} {
  let header = Header(width: width, height: height);
  return Read::Header(value: header);
}

";

const SLOTS: &str = "enum Slot {
  Found(index: u64);
  Absent();
}

fn find(index: u64) -> result: Slot pure contract {
  ensures when Found(index: at): at <= 7_u64;
} {
  if index <= 7_u64 {
    return Slot::Found(index: index);
  }
  return Slot::Absent();
}

fn wide(index: u64) -> result: Slot pure {
  return Slot::Found(index: index);
}

";

const EXTENT: &str = "struct Extent {
  width: u32;
  height: u32;
}

fn side(seed: u32) -> result: u32 pure contract {
  ensures result <= 100_u32;
} {
  if seed <= 100_u32 {
    return seed;
  }
  return 100_u32;
}

";

const TAGGED: &str = "struct Tagged {
  tag: u64;
  other: u64;
}

fn tagged(tag: u64, other: u64) -> result: Tagged pure contract {
  ensures result.tag == tag;
} {
  return Tagged(tag: tag, other: other);
}

";

/// What `probe` does with the `Read` it holds as `selected`: the product of the
/// header's sides.
const AREA: &str = "  match selected {
    Header(value: h) => {
      let area = h.width * h.height;
      return area;
    }
    Nothing() => {
      return 0_u32;
    }
  }
}
";

/// [STATE-4, OP-17, OP-18] a rule that reads the interval of a value opens no
/// definition, so a value read back through a reference that may name two
/// places has there the bounds stated of itself, and none of the written
/// value's: the product is refused where the value is read back and matched
/// with no join, and so where a join passes it. The control matches the
/// call's own result, whose fields are at most 100.
#[test]
fn a_payload_read_back_has_no_interval_of_the_written_value() {
    const PLACES: &str = "fn probe(left: Bool, flag: Bool) -> result: u32 pure {
  let a = Read::Nothing();
  let b = Read::Nothing();
  let q = &a;
  if left {
    set q = &b;
  }
";
    accepts(&[READS, PLACES, "  set q^ = read(width: 3_u32, height: 4_u32);
  let selected = read(width: 3_u32, height: 4_u32);
", AREA]);
    let refused = |taken: &str| refuses(&[READS, PLACES, taken, AREA], "OP-17", "h.width * h.height");
    refused("  set q^ = read(width: 3_u32, height: 4_u32);
  let selected = q^;
");
    refused("  let selected = if flag {
    give read(width: 1_u32, height: 2_u32);
  } else {
    set q^ = read(width: 3_u32, height: 4_u32);
    let back = q^;
    give back;
  }
");
}

/// [STATE-4] `inner` has its payload's bound from its own join, where one
/// input is built with the payload and the other as `Absent`. The next join
/// passes `inner` beside that same `Absent`, so only `inner` counts there.
#[test]
fn a_built_payload_s_bound_passes_a_second_join_beside_another_variant() {
    accepts(&["enum Held {
  Found(index: u32);
  Absent();
}

fn probe(left: Bool, flag: Bool, x: u32) -> result: u32 pure contract {
  requires x <= 100_u32;
} {
  let empty = Held::Absent();
  let inner = if left {
    give Held::Found(index: x);
  } else {
    give empty;
  }
  let selected = if flag {
    give empty;
  } else {
    give inner;
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u32;
    }
  }
}
"]);
}

/// [STATE-4] the first join leaves `width` alone, so the second one passes for
/// it the value from before both, tested in one input and 4 in the other. The
/// third join has that bound of the second, though no fact speaks of the
/// other field.
#[test]
fn a_field_an_earlier_join_leaves_alone_keeps_its_bound() {
    accepts(&["struct Size {
  width: u32;
  other: u32;
}

fn probe(first: Bool, second: Bool, third: Bool, given: Size, seed: u32) -> result: u32 pure {
  let size = given;
  if first {
    set size.other = seed;
  }
  if second {
    if size.width > 100_u32 {
      return 0_u32;
    }
  } else {
    set size.width = 4_u32;
  }
  let selected = if third {
    give size;
  } else {
    give Size(width: 7_u32, other: seed);
  }
  let square = selected.width * selected.width;
  return square;
}
"]);
}

/// [STATE-4, OP-17] what a checked row states of its `Ok` bounds the payload by 101 and
/// 200, so the square is at most 40,000.
#[test]
fn a_checked_sum_s_payload_is_bounded_after_a_join() {
    accepts(&["fn probe(left: Bool, flag: Bool, x: u32, y: u32) -> result: u32 pure contract {
  requires x <= 100_u32;
  requires y <= 100_u32;
} {
  let selected = if flag {
    give x +checked 1_u32;
  } else {
    give x +checked y;
  }
  match selected {
    Ok(value: sum) => {
      let square = sum * sum;
      return square;
    }
    Err(error: failure) => {
      return 0_u32;
    }
  }
}
"]);
}

/// [STATE-4, OP-17] with `y` 100,000 the sum's square passes `u32`.
#[test]
fn a_wider_checked_sum_s_square_may_overflow() {
    refuses(&["fn probe(left: Bool, flag: Bool, x: u32, y: u32) -> result: u32 pure contract {
  requires x <= 100_u32;
  requires y <= 100000_u32;
} {
  let selected = if flag {
    give x +checked 1_u32;
  } else {
    give x +checked y;
  }
  match selected {
    Ok(value: sum) => {
      let square = sum * sum;
      return square;
    }
    Err(error: failure) => {
      return 0_u32;
    }
  }
}
"], "OP-17", "sum * sum");
}

/// [STATE-4, OP-17, OP-18] as above for what a checked row states of its `Ok`:
/// the sum is at most 200, and its square is refused where the sum is read
/// back, with no join and with one. The control squares the sum itself.
#[test]
fn a_checked_sum_read_back_has_no_interval_of_the_written_value() {
    const PLACES: &str = "fn probe(left: Bool, flag: Bool, x: u32, y: u32) -> result: u32 pure contract {
  requires x <= 100_u32;
  requires y <= 100_u32;
} {
  let a = 1_u32 +checked 1_u32;
  let b = 2_u32 +checked 1_u32;
  let q = &a;
  if left {
    set q = &b;
  }
";
    const SQUARE: &str = "  match selected {
    Ok(value: sum) => {
      let square = sum * sum;
      return square;
    }
    Err(error: failure) => {
      return 0_u32;
    }
  }
}
";
    accepts(&[PLACES, "  set q^ = x +checked y;
  let selected = x +checked y;
", SQUARE]);
    let refused = |taken: &str| refuses(&[PLACES, taken, SQUARE], "OP-17", "sum * sum");
    refused("  set q^ = x +checked y;
  let selected = q^;
");
    refused("  let selected = if flag {
    give x +checked 1_u32;
  } else {
    set q^ = x +checked y;
    let back = q^;
    give back;
  }
");
}

/// [STATE-4, STATE-2] the second input has tested the payload it passes, at most 7, and the
/// arm in which it holds `Absent` has returned.
#[test]
fn a_payload_one_input_tests_is_bounded() {
    accepts(&[SLOTS, "fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let first = wide(index: seed);
  let selected = if flag {
    give find(index: 1_u64);
  } else {
    match first {
      Found(index: at) => {
        if at > 7_u64 {
          return 0_u64;
        }
      }
      Absent() => {
        return 1_u64;
      }
    }
    give first;
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"]);
}

/// [STATE-4, STATE-2] with `seed` 10,000,000,000 and `flag` false the square passes `u64`.
#[test]
fn a_payload_one_input_tests_wider_may_overflow() {
    refuses(&[SLOTS, "fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let first = wide(index: seed);
  let selected = if flag {
    give find(index: 1_u64);
  } else {
    match first {
      Found(index: at) => {
        if at > 10000000000_u64 {
          return 0_u64;
        }
      }
      Absent() => {
        return 1_u64;
      }
    }
    give first;
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"], "OP-17", "at * at");
}

/// [STATE-4, STATE-2] a match selects the second input's value as `Absent`, so the payload's
/// bound is over the first input alone.
#[test]
fn an_input_selected_as_another_variant_is_left_out() {
    accepts(&[SLOTS, "fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let first = wide(index: seed);
  let selected = if flag {
    give find(index: 1_u64);
  } else {
    match first {
      Found(index: at) => {
        return at;
      }
      Absent() => {
        give first;
      }
    }
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"]);
}

/// [STATE-4, STATE-3] the match selected the value before the write, and the value passed
/// holds `Found` with any `seed`.
#[test]
fn an_input_replaced_after_its_selection_counts() {
    refuses(&[SLOTS, "fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let first = wide(index: seed);
  let selected = if flag {
    give find(index: 1_u64);
  } else {
    match first {
      Found(index: at) => {
        return at;
      }
      Absent() => {
        set first = wide(index: seed);
        give first;
      }
    }
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"], "OP-17", "at * at");
}

/// [STATE-4] of the two values the inner join may give, one holds `Found` with any
/// `seed`.
#[test]
fn a_joined_input_that_may_hold_the_variant_counts() {
    refuses(&[SLOTS, "fn probe(flag: Bool, other: Bool, seed: u64) -> result: u64 pure {
  let selected = if other {
    give find(index: 1_u64);
  } else {
    let inner = if flag {
      give Slot::Absent();
    } else {
      give wide(index: seed);
    }
    give inner;
  }
  match selected {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"], "OP-17", "at * at");
}

/// [STATE-4, REF-1] each branch sets both fields of the referent to at most 100.
#[test]
fn the_fields_of_a_referent_are_bounded_after_a_join() {
    accepts(&[EXTENT, "fn area(extent: &Extent, flag: Bool, seed: u32) -> result: u32 writes(extent) {
  if flag {
    set extent^.width = side(seed: seed);
    set extent^.height = side(seed: 3_u32);
  } else {
    set extent^.width = side(seed: 5_u32);
    set extent^.height = side(seed: seed);
  }
  return extent^.width * extent^.height;
}
"]);
}

/// [STATE-4, REF-1] with `flag` false and a large `seed` the width has no bound, and
/// the height is 100.
#[test]
fn a_referent_s_field_one_branch_sets_wider_may_overflow() {
    refuses(&[EXTENT, "fn area(extent: &Extent, flag: Bool, seed: u32) -> result: u32 writes(extent) {
  if flag {
    set extent^.width = side(seed: seed);
    set extent^.height = side(seed: 3_u32);
  } else {
    set extent^.width = seed;
    set extent^.height = side(seed: seed);
  }
  return extent^.width * extent^.height;
}
"], "OP-17", "extent^.width * extent^.height");
}

/// [STATE-4, REL-6] an equality states both of its comparisons, so each join records two
/// relative forms.
#[test]
fn a_field_stays_equal_to_a_parameter() {
    accepts(&[TAGGED, "fn probe(flag: Bool, other: Bool, n: u64) -> result: Tagged pure contract {
  ensures result.tag == n;
} {
  let selected = if other {
    let inner = if flag {
      give tagged(tag: n, other: 1_u64);
    } else {
      give tagged(tag: n, other: 2_u64);
    }
    give inner;
  } else {
    let inner = if flag {
      give tagged(tag: n, other: 3_u64);
    } else {
      give tagged(tag: n, other: 4_u64);
    }
    give inner;
  }
  return selected;
}
"]);
}

/// [STATE-4, REL-6] the fourth call's `tag` is `m`.
#[test]
fn a_field_with_one_input_equal_to_another_parameter_is_refused() {
    refuses(&[TAGGED, "fn probe(flag: Bool, other: Bool, n: u64, m: u64) -> result: Tagged pure contract {
  ensures result.tag == n;
} {
  let selected = if other {
    let inner = if flag {
      give tagged(tag: n, other: 1_u64);
    } else {
      give tagged(tag: n, other: 2_u64);
    }
    give inner;
  } else {
    let inner = if flag {
      give tagged(tag: n, other: 3_u64);
    } else {
      give tagged(tag: m, other: 4_u64);
    }
    give inner;
  }
  return selected;
}
"], "REL-6", "result: Tagged");
}

/// [STATE-4, CALL-6] both fields of the struct are enum values, and `right` is at most 7
/// where it holds `Found`.
#[test]
fn each_of_two_holders_has_its_own_bound() {
    accepts(&[SLOTS, "struct Pair {
  left: Slot;
  right: Slot;
}

fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let selected = if flag {
    let l = find(index: 1_u64);
    let r = find(index: 2_u64);
    give Pair(left: l, right: r);
  } else {
    let l = find(index: 3_u64);
    let r = find(index: seed);
    give Pair(left: l, right: r);
  }
  match selected.right {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"]);
}

/// [STATE-4, CALL-6] `left` is bounded in both inputs and `right` holds any `seed`.
#[test]
fn a_bound_of_one_holder_is_none_of_another() {
    refuses(&[SLOTS, "struct Pair {
  left: Slot;
  right: Slot;
}

fn probe(flag: Bool, seed: u64) -> result: u64 pure {
  let selected = if flag {
    let l = find(index: 1_u64);
    let r = wide(index: 2_u64);
    give Pair(left: l, right: r);
  } else {
    let l = find(index: 3_u64);
    let r = wide(index: seed);
    give Pair(left: l, right: r);
  }
  match selected.right {
    Found(index: at) => {
      let square = at * at;
      return square;
    }
    Absent() => {
      return 0_u64;
    }
  }
}
"], "OP-17", "at * at");
}
