//! The permission ledgers of the Lean model's first case of automatic
//! overlap, of its two controls and of its variant whose first call never
//! returns.
//!
//! The Lean model (`proof/Whitefoot/OverlapCase.lean`) states that its own
//! judgment permits exactly the pair of calls of
//! `par1-pos-two-calls-write-two-bindings.wf` and neither control's pair, and
//! (`proof/Whitefoot/OverlapStall.lean`) that it permits the variant's pair.
//! These tests pin what this compiler's judgment says of the same four
//! programs, line by line, so that a change to either judgment that makes
//! them part is seen here. The controls' and the variant's sources are
//! written once more, as Lean literals, in `proof/Whitefoot/OverlapCase.lean`
//! and `proof/Whitefoot/OverlapStall.lean`.

use super::ledger_of;

/// The case itself: two calls that write two bindings through references.
const CASE: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf");

/// The case with both calls writing `left`; `sameBindingLines` in
/// `proof/Whitefoot/OverlapCase.lean` holds the same lines.
const SAME_BINDING: &[u8] = b"fn store(slot: &u64, value: u64) -> result: unit writes(slot) {
  set slot^ = value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = 0_u64;
  let right = 0_u64;
  store(slot: &left, value: 3_u64);
  store(slot: &left, value: 5_u64);
  let sum = left +wrap right;
  if sum == 8_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
";

/// The case with the later call's value argument reading the binding the
/// earlier call writes; `operandReadLines` in
/// `proof/Whitefoot/OverlapCase.lean` holds the same lines.
const OPERAND_READ: &[u8] = b"fn store(slot: &u64, value: u64) -> result: unit writes(slot) {
  set slot^ = value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = 0_u64;
  let right = 0_u64;
  store(slot: &right, value: 1_u64);
  store(slot: &left, value: right);
  let sum = left +wrap right;
  if sum == 8_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
";

/// The case with its first call's callee a function that loops writing its
/// reference and never returns; `overlapStallLines` in
/// `proof/Whitefoot/OverlapStall.lean` holds the same lines. The loop is the
/// body's last statement: a `return` after a loop with no `break` is
/// unreachable [FN-1].
const STALL: &[u8] = b"fn spin(slot: &u64, value: u64) -> result: unit writes(slot) {
  loop {
    set slot^ = value;
  }
}

fn store(slot: &u64, value: u64) -> result: unit writes(slot) {
  set slot^ = value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = 0_u64;
  let right = 0_u64;
  spin(slot: &left, value: 3_u64);
  store(slot: &right, value: 5_u64);
  let sum = left +wrap right;
  if sum == 8_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
";

/// The pair of calls is permitted and forms a run of its own; the two
/// `let` statements form a run, the second of them may overlap the first
/// call, and the second call may not overlap the sum that reads `right`.
#[test]
fn the_first_overlap_case_permits_its_pair_of_calls() {
    assert_eq!(
        ledger_of("case.wf", CASE),
        vec![
            "PAR chain       case.wf:7  run(a let statement, a let statement)  2 members through line 8"
                .to_owned(),
            "PAR permitted   case.wf:8  pair(a let statement, store)  eligible".to_owned(),
            "PAR permitted   case.wf:9  pair(store, store)  eligible".to_owned(),
            "PAR chain       case.wf:9  run(store, store)  2 members through line 10".to_owned(),
            "PAR denied      case.wf:10  pair(store, a let statement)  condition 1: \
                 the write of s1 overlaps the operand read of s2 at &right vs let sum = left +wrap right;"
                .to_owned(),
        ]
    );
}

/// The variant whose first call never returns compiles, and its ledger is the
/// case's: the pair of `spin` and `store` is permitted, as the pair of calls
/// that both return is. Its non-returning callee changes no condition of
/// PAR-1, whose judgment reads each call's effect row.
#[test]
fn the_first_overlap_case_variant_whose_first_call_never_returns_is_permitted() {
    assert_eq!(
        ledger_of("stall.wf", STALL),
        vec![
            "PAR chain       stall.wf:13  run(a let statement, a let statement)  2 members through line 14"
                .to_owned(),
            "PAR permitted   stall.wf:14  pair(a let statement, spin)  eligible".to_owned(),
            "PAR permitted   stall.wf:15  pair(spin, store)  eligible".to_owned(),
            "PAR chain       stall.wf:15  run(spin, store)  2 members through line 16".to_owned(),
            "PAR denied      stall.wf:16  pair(store, a let statement)  condition 1: \
                 the write of s1 overlaps the operand read of s2 at &right vs let sum = left +wrap right;"
                .to_owned(),
        ]
    );
}

/// Two calls that write one binding through their references are denied
/// under PAR-1's first condition.
#[test]
fn the_first_overlap_case_control_writing_one_binding_is_denied() {
    assert_eq!(
        ledger_of("same.wf", SAME_BINDING),
        vec![
            "PAR chain       same.wf:7  run(a let statement, a let statement)  2 members through line 8"
                .to_owned(),
            "PAR permitted   same.wf:8  pair(a let statement, store)  eligible".to_owned(),
            "PAR denied      same.wf:9  pair(store, store)  condition 1: \
                 the write of s1 overlaps the write of s2 at &left vs &left"
                .to_owned(),
            "PAR denied      same.wf:10  pair(store, a let statement)  condition 1: \
                 the write of s1 overlaps the operand read of s2 at &left vs let sum = left +wrap right;"
                .to_owned(),
        ]
    );
}

/// A later call whose value argument reads what the earlier call writes is
/// denied: the argument's evaluation is part of its statement [PAR-1].
#[test]
fn the_first_overlap_case_control_reading_an_operand_is_denied() {
    assert_eq!(
        ledger_of("operand.wf", OPERAND_READ),
        vec![
            "PAR chain       operand.wf:7  run(a let statement, a let statement)  2 members through line 8"
                .to_owned(),
            "PAR denied      operand.wf:8  pair(a let statement, store)  condition 1: \
                 the write of s1 overlaps the write of s2 at let right = 0_u64; vs &right"
                .to_owned(),
            "PAR denied      operand.wf:9  pair(store, store)  condition 1: \
                 the write of s1 overlaps the operand read of s2 at &right vs right"
                .to_owned(),
            "PAR denied      operand.wf:10  pair(store, a let statement)  condition 1: \
                 the write of s1 overlaps the operand read of s2 at &left vs let sum = left +wrap right;"
                .to_owned(),
        ]
    );
}
