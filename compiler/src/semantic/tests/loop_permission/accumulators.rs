//! Loops with several accumulated cells [PAR-4]. The reference is the
//! sequential meaning of the loop: folding each cell of two halves by its own
//! row reproduces it exactly when no cell's running value is observed anywhere
//! but by its own update. The shapes here observe it through a call argument, a
//! reference, a subscript guard, a nested loop's endpoint and a Boolean
//! condition, or through nothing.

use super::*;

/// `entries` adds the running total of `contexts`, so the
/// result of one half depends on the other's, and no combination of the
/// halves under `+sat` reproduces it.
#[test]
fn an_increment_reading_another_accumulator_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let contexts = 0_u64;
  let paragraphs = 0_u64;
  let entries = 0_u64;
  for @dependent (k in 0_u64..16_u64) {
    set contexts = contexts +sat k;
    set paragraphs = paragraphs +sat 1_u64;
    set entries = entries +sat contexts;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// A local that copies the other accumulator carries the same dependence.
#[test]
fn an_increment_reading_another_accumulator_through_a_local_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  let third = 0_u64;
  for @dependent (i in 0_u64..16_u64) {
    set first = first +sat i;
    let seen = first;
    set second = second +sat seen;
    set third = third +sat i;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// Observing an accumulator in a condition is a read outside its update too.
#[test]
fn an_accumulator_read_in_a_condition_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @dependent (i in 0_u64..16_u64) {
    set first = first +sat i;
    let big = 3_u64 < first;
    if big {
      set second = second +sat 1_u64;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// Each accumulator adds one field of its own
/// element and nothing reads another, so combining the halves per accumulator
/// is the sequential result.
#[test]
fn accumulators_read_only_by_their_own_updates_are_permitted() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let contexts = 0_u64;
  let paragraphs = 0_u64;
  let entries = 0_u64;
  for @natural (k in 0_u64..16_u64) {
    set contexts = contexts +sat k;
    set paragraphs = paragraphs +sat 1_u64;
    set entries = entries +sat k;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let judged = permitted(source, "main");
    assert_eq!(judged.combines, vec!["+sat"; 3]);
}

/// One accumulator updated in both branches of an `if`, read nowhere else,
/// is read once per update and not observed between them: the halves still
/// combine.
#[test]
fn an_accumulator_with_two_updates_nothing_else_reads_is_permitted() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @branches (i in 0_u64..16_u64) {
    let low = iand(i, 1_u64);
    let odd = low == 1_u64;
    if odd {
      set first = first +sat i;
    } else {
      set first = first +sat 1_u64;
    }
    set second = second +sat i;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let judged = permitted(source, "main");
    // One for each write that accumulates: two of `first`, one of `second`.
    assert_eq!(judged.combines, vec!["+sat"; 3]);
}

/// The accumulator passes through a pure call on its way to the other one.
#[test]
fn an_accumulator_passed_to_a_call_is_refused() {
    let source = b"fn twice(x: u64) -> result: u64 pure {
  return x *wrap 2_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @call (i in 0_u64..16_u64) {
    set first = first +sat i;
    let seen = twice(x: first);
    set second = second +sat seen;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// A reference formed to the running value observes it as much as a copy.
#[test]
fn an_accumulator_read_through_a_reference_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @view (i in 0_u64..16_u64) {
    set first = first +sat i;
    let view = &first;
    let seen = view^;
    set second = second +sat seen;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// Two reads of the running value in one local observe it as one does.
#[test]
fn an_accumulator_read_twice_by_another_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @twice (i in 0_u64..16_u64) {
    set first = first +sat i;
    let doubled = first +wrap first;
    set second = second +sat doubled;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// A guarded subscript names the running value twice, in its guard and in the
/// subscript; neither is an update of it.
#[test]
fn an_accumulator_used_as_a_guarded_subscript_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let table = array_filled::<u64, 64>(value: 1_u64);
  let first = 0_u64;
  let second = 0_u64;
  for @pick (i in 0_u64..16_u64) {
    set first = first +sat i;
    let inside = first < 64_u64;
    if inside {
      let picked = table[first];
      set second = second +sat picked;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// A Boolean accumulator observed by a branch condition is read outside its
/// update, whatever its operation.
#[test]
fn a_boolean_accumulator_read_by_a_branch_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let seen = False();
  let count = 0_u64;
  for @flag (i in 0_u64..16_u64) {
    let low = iand(i, 1_u64);
    let bit = low == 0_u64;
    set seen = bor(seen, bit);
    if seen {
      set count = count +sat 1_u64;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}

/// Nested loops: the inner loop's updates are the outer loop's, so both
/// loops carry the dependence.
#[test]
fn a_dependence_inside_a_nested_loop_refuses_both_loops() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @rows (r in 0_u64..4_u64) {
    for @cols (c in 0_u64..4_u64) {
      set first = first +sat c;
      set second = second +sat first;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let table = permission_of(source);
    let judged = loops(&table, "main");
    assert_eq!(judged.len(), 2);
    for item in judged {
        assert!(left_overlapping(item), "{:?}", item.verdict);
    }
}

/// Nesting adds no read of any running value of an independent accumulator.
#[test]
fn independent_accumulators_in_a_nested_loop_permit_both_loops() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @rows (r in 0_u64..4_u64) {
    for @cols (c in 0_u64..4_u64) {
      set first = first +sat c;
      set second = second +sat r;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let table = permission_of(source);
    let judged = loops(&table, "main");
    assert_eq!(judged.len(), 2);
    for item in judged {
        assert_eq!(item.verdict, Verdict::Granted);
    }
}

/// The inner loop's endpoint is the outer accumulator's running value: the
/// outer loop is dependent, the inner loop (one accumulator, which nothing
/// else reads) is permitted.
#[test]
fn an_inner_endpoint_reading_an_outer_accumulator_refuses_only_the_outer_loop() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @rows (r in 0_u64..4_u64) {
    set first = first +sat 1_u64;
    for @cols (c in 0_u64..first) {
      set second = second +sat c;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let table = permission_of(source);
    let judged = loops(&table, "main");
    assert_eq!(judged.len(), 2);
    assert!(left_overlapping(&judged[0]), "{:?}", judged[0].verdict);
    assert_eq!(judged[1].verdict, Verdict::Granted);
}

/// The second cell takes the running value of the first, which no row
/// combines.
#[test]
fn a_cell_that_takes_another_accumulators_running_value_is_refused() {
    let source = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  for @plain (i in 0_u64..16_u64) {
    set first = first +sat i;
    let seen = first;
    set second = seen;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    overlapping(source, "main");
}
