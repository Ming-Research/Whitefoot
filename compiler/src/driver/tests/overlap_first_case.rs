//! The permission ledgers of the Lean model's first case of automatic
//! overlap and of its two controls.
//!
//! The Lean model (`proof/Whitefoot/OverlapCase.lean`) states that its own
//! judgment permits exactly the pair of calls of
//! `par1-pos-two-calls-write-two-bindings.wf` and neither control's pair.
//! These tests pin what this compiler's judgment says of the same three
//! programs, line by line, so that a change to either judgment that makes
//! them part is seen here. The controls' sources are written once more, as
//! Lean literals, in `proof/Whitefoot/OverlapCase.lean`.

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
