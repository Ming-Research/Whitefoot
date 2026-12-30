//! The permission answers for two calls that each write one binding through a
//! reference, for its two controls, and for its variant whose first call never
//! returns [PAR-1].

use super::{assert_answers, ledger_of};

/// The case itself: two calls that write two bindings through references.
const CASE: &[u8] =
    include_bytes!("../../../../tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf");

/// The case with both calls writing `left`.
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
/// earlier call writes.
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

/// The first call loops writing through its reference. A `return` after the
/// loop would be unreachable because it has no `break`.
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

/// The pair of calls is granted. The declaration before may overlap the
/// first call, and the second call may not overlap the sum that reads
/// `right`.
#[test]
fn the_first_overlap_case_permits_its_pair_of_calls() {
    assert_answers(
        &ledger_of("case.wf", CASE),
        &[
            ("PAR-1", 7, "granted"),
            ("PAR-1", 8, "granted"),
            ("PAR-1", 9, "granted"),
            (
                "PAR-1",
                10,
                "not granted: the write `store(slot: &right, value: 5_u64)` (case.wf:10) and the read `right` (case.wf:11) meet",
            ),
        ],
    );
}

/// PAR-1 reads each call's effect row. The variant must compile and retain
/// permission for the pair even though `spin` never returns.
#[test]
fn the_first_overlap_case_variant_whose_first_call_never_returns_is_permitted() {
    assert_answers(
        &ledger_of("stall.wf", STALL),
        &[
            ("PAR-1", 14, "granted"),
            ("PAR-1", 15, "granted"),
            (
                "PAR-1",
                16,
                "not granted: the write `store(slot: &right, value: 5_u64)` (stall.wf:16) and the read `right` (stall.wf:17) meet",
            ),
        ],
    );
}

/// Two calls that write one binding through their references are not granted.
#[test]
fn the_first_overlap_case_control_writing_one_binding_is_denied() {
    assert_answers(
        &ledger_of("same.wf", SAME_BINDING),
        &[
            ("PAR-1", 8, "granted"),
            (
                "PAR-1",
                9,
                "not granted: the write `store(slot: &left, value: 3_u64)` (same.wf:9) and the write `store(slot: &left, value: 5_u64)` (same.wf:10) meet",
            ),
        ],
    );
}

/// A later call whose value argument reads what the earlier call writes is
/// not granted: the argument's evaluation is part of its statement [PAR-1].
#[test]
fn the_first_overlap_case_control_reading_an_operand_is_denied() {
    assert_answers(
        &ledger_of("operand.wf", OPERAND_READ),
        &[(
            "PAR-1",
            9,
            "not granted: the write `store(slot: &right, value: 1_u64)` (operand.wf:9) and the read `right` (operand.wf:10) meet",
        )],
    );
}
