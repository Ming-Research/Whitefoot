//! Judgments of joined references that the programs of `joined_references`
//! do not reach. The reference is the specification: [REF-1] has every check
//! hold for every place a reference may name, so a program whose first arm
//! passes and whose second fails is rejected, and its neighbor whose second
//! arm passes too is accepted. The pinned texts are those of the compiler
//! that compared each pair of listed places.

use super::{CompilerLimits, check};
use crate::SourceInput;

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

const CELLS: &str = "struct Cell {\n  a: u64;\n  b: u64;\n}\n\nfn reset(cell: &Cell) -> result: unit writes(cell) {\n  set cell^.a = 0_u64;\n  return unit;\n}\n\n";

const BUMPED: &str = "fn bumped(current: Box<u64>, by: u64) -> result: Box<u64> pure {\n  set current.inner = current.inner +wrap by;\n  return move current;\n}\n\n";

/// The text of the rejection, or none where the program is accepted.
fn rejection(source: &str) -> Option<String> {
    let source = format!("{source}\n{MAIN}");
    check(
        &[SourceInput::new("later.wf", source.as_bytes())],
        CompilerLimits::default(),
    )
    .err()
    .map(|failure| failure.to_string())
}

/// `source` is accepted, and with `failing` in place of `held` it is rejected
/// with `text`.
fn later_arm_fails(source: &str, (held, failing): (&str, &str), text: &str) {
    assert_eq!(rejection(source), None, "{source}");
    assert_eq!(source.matches(held).count(), 1, "{source}");
    let rejected = source.replace(held, failing);
    assert_eq!(rejection(&rejected).as_deref(), Some(text), "{rejected}");
}

/// [OP-12, OWN-1] the update hands the old value to the call, so a later
/// argument that reads the element reads a value that has moved. That holds
/// whatever run of the array the element is named through, one whose equal
/// literal endpoints make it empty included.
#[test]
fn an_element_an_update_took_is_not_read_again_through_its_range() {
    for (run, by) in [
        ("0_u64..2_u64", "run^[0_u64].inner"),
        ("2_u64..2_u64", "run^[0_u64].inner"),
    ] {
        let source = format!(
            "{BUMPED}fn update(values: &Array<Box<u64>, 4>) -> result: unit writes(values) {{\n  let run = &values^[{run}];\n  if 0_u64 < run^.len {{\n    set run^[0_u64] = bumped(current: move run^[0_u64], by: {by});\n  }}\n  return unit;\n}}\n"
        );
        let text = rejection(&source);
        assert!(
            text.as_deref()
                .is_some_and(|text| text.contains("error[OWN-1]: UseAfterMove")),
            "{source}\n{text:?}"
        );
        let beside = source.replace("by: run^[0_u64].inner", "by: 1_u64");
        assert_eq!(rejection(&beside), None, "{beside}");
    }
}

/// [OP-12, OWN-1] the update of a joined reference may have taken the value
/// of the second arm.
#[test]
fn a_value_an_update_may_have_taken_through_a_later_arm_is_not_read_again() {
    later_arm_fails(
        &format!(
            "struct Row {{\n  left: Box<u64>;\n  right: Box<u64>;\n  other: Box<u64>;\n}}\n\n{BUMPED}fn update(row: &Row, n: u64) -> result: unit writes(row) {{\n  let chosen = &row^.left;\n  if n > 0_u64 {{\n    set chosen = &row^.right;\n  }}\n  set chosen^ = bumped(current: move chosen^, by: row^.other.inner);\n  return unit;\n}}\n"
        ),
        ("row^.other.inner", "row^.right.inner"),
        "",
    );
}

/// [CONST-2] a write may reach the constant the second arm names.
#[test]
fn a_write_through_a_later_arm_that_names_a_constant_is_rejected() {
    later_arm_fails(
        "const first: u64 = 2_u64;\n\nfn store(value: &u64, other: &u64, n: u64) -> result: unit writes(value), writes(other) {\n  let chosen = value;\n  if n > 0_u64 {\n    set chosen = &other^;\n  }\n  set chosen^ = first;\n  set other^ = 1_u64;\n  return unit;\n}\n",
        ("set chosen = &other^;", "set chosen = &first;"),
        "",
    );
}

/// [REF-1, OWN-13] a write to the enum the second arm names ends the variant
/// fact the match gave of it.
#[test]
fn a_payload_is_not_selected_after_a_write_to_a_later_arm() {
    later_arm_fails(
        "struct Row {\n  left: Option<u64>;\n  right: Option<u64>;\n  other: Option<u64>;\n}\n\nfn select(row: &Row, n: u64) -> result: unit writes(row) {\n  let chosen = &row^.left;\n  if n > 0_u64 {\n    set chosen = &row^.right;\n  }\n  match chosen^ {\n    None() => {\n    }\n    Some(..) => {\n      set row^.other = None<u64>();\n      let item = &chosen^.Some.value;\n      set item^ = 5_u64;\n    }\n  }\n  return unit;\n}\n",
        ("set row^.other", "set row^.right"),
        "",
    );
}

/// [REF-2] the local the second arm names leaves scope.
#[test]
fn a_reference_ends_with_the_scope_of_a_later_arms_local() {
    later_arm_fails(
        "struct Cell {\n  a: u64;\n  b: u64;\n}\n\nfn store(cell: &Cell, n: u64) -> result: unit writes(cell) {\n  let outer = Cell(a: 0_u64, b: 0_u64);\n  let chosen = &cell^.a;\n  if n > 0_u64 {\n    let inner = Cell(a: 1_u64, b: 1_u64);\n    set outer.b = inner.a;\n    set chosen = &outer.a;\n  }\n  set chosen^ = 1_u64;\n  return unit;\n}\n",
        ("set chosen = &outer.a;", "set chosen = &inner.a;"),
        "",
    );
}

/// [REF-2, OWN-1] the value of the second arm moves out from under it.
#[test]
fn a_reference_ends_with_the_move_of_a_later_arms_owner() {
    later_arm_fails(
        "fn store(n: u64) -> result: u64 pure {\n  let left = box_new::<u64>(value: 1_u64);\n  let right = box_new::<u64>(value: 2_u64);\n  let other = box_new::<u64>(value: 3_u64);\n  let chosen = &left.inner;\n  if n > 0_u64 {\n    set chosen = &right.inner;\n  }\n  let taken = move other;\n  set chosen^ = taken.inner;\n  return taken.inner;\n}\n",
        ("move other", "move right"),
        "",
    );
}

/// [OP-10] the removal ends the selection the second arm made.
#[test]
fn a_reference_ends_with_a_removal_from_a_later_arms_window() {
    later_arm_fails(
        "fn store(left: &Slots<u64, 4>, right: &Slots<u64, 4>, other: &Slots<u64, 4>, n: u64) -> result: u64 writes(left), writes(right), writes(other) contract {\n  requires 1_u64 < left^.len;\n  requires 1_u64 < right^.len;\n  requires 1_u64 < other^.len;\n} {\n  let chosen = &left^[0_u64];\n  if n > 0_u64 {\n    set chosen = &right^[0_u64];\n  }\n  let taken = take_back(window: other);\n  set chosen^ = taken;\n  set left^[0_u64] = 1_u64;\n  set right^[0_u64] = 1_u64;\n  return taken;\n}\n",
        ("window: other)", "window: right)"),
        "",
    );
}

/// [REF-2, REF-4] a write through a run replaces an element, which lies one
/// level below the array although its path is a step longer.
#[test]
fn a_write_through_a_run_ends_a_reference_below_a_later_arms_element() {
    later_arm_fails(
        &format!(
            "{CELLS}fn keep(cells: &Array<Cell, 4>, n: u64, i: u64, j: u64) -> result: unit writes(cells) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n  requires 2_u64 <= i;\n  requires 2_u64 <= j;\n}} {{\n  let chosen = &cells^[i].a;\n  if n > 0_u64 {{\n    set chosen = &cells^[j].a;\n  }}\n  let run = &cells^[0_u64..2_u64];\n  reset(cell: &run^[1_u64]);\n  set chosen^ = 1_u64;\n  return unit;\n}}\n"
        ),
        ("  requires 2_u64 <= j;\n", ""),
        "",
    );
}
