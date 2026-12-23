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
/// literal endpoints make it empty included: no call meets the contract here,
/// so the element's bound is proved, and ownership is judged all the same.
#[test]
fn an_element_an_update_took_is_not_measured_again_through_its_range() {
    for run in ["0_u64..2_u64", "2_u64..2_u64"] {
        let source = format!(
            "fn cut(current: Slots<u64, 4>, by: u64) -> result: Slots<u64, 4> pure {{\n  clear(window: &current);\n  return move current;\n}}\n\nfn update(values: &Array<Slots<u64, 4>, 4>, n: u64) -> result: unit writes(values) contract {{\n  requires n < 4_u64;\n  requires 5_u64 < n;\n}} {{\n  let run = &values^[{run}];\n  set run^[0_u64] = cut(current: move run^[0_u64], by: run^[0_u64].len);\n  return unit;\n}}\n"
        );
        let text = rejection(&source);
        assert!(
            text.as_deref()
                .is_some_and(|text| text.contains("error[OWN-1]: UseAfterMove")),
            "{source}\n{text:?}"
        );
        let beside = source.replace("by: run^[0_u64].len", "by: 1_u64");
        assert_eq!(rejection(&beside), None, "{beside}");
    }
}

/// [OP-12, OWN-1] the update of a joined reference may have taken the value
/// of the second arm.
#[test]
fn a_value_an_update_may_have_taken_through_a_later_arm_is_not_read_again() {
    later_arm_fails(
        &format!(
            "struct Held {{\n  value: Box<u64>;\n}}\n\nstruct Row {{\n  left: Held;\n  right: Held;\n  other: Held;\n}}\n\n{BUMPED}fn update(row: &Row, n: u64) -> result: unit writes(row) {{\n  let chosen = &row^.left;\n  if n > 0_u64 {{\n    set chosen = &row^.right;\n  }}\n  set chosen^.value = bumped(current: move chosen^.value, by: row^.other.value.inner);\n  return unit;\n}}\n"
        ),
        ("row^.other.value", "row^.right.value"),
        r#"later.wf:21:63: error[OWN-1]: UseAfterMove
  source:   set chosen^.value = bumped(current: move chosen^.value, by: row^.right.value.inner);
  marker:                                                               ^^^^^^^^^^^^^^^^^^^^^^
  mechanical_fix: introduce a new `let` binding before reuse"#,
    );
}

/// [OP-12, OWN-1, SHARE-2] of a move that one arm's update has spent and the
/// other arm's read-only state refuses, the rejection is of the arm that comes
/// first in the joined reference, as where each place was judged in turn.
#[test]
fn a_move_refused_in_both_arms_is_reported_for_the_first() {
    let spent = r#"later.wf:21:71: error[OWN-1]: UseAfterMove
  source:     set row^.left.value = merged(current: move row^.left.value, more: move other^.value);
  marker:                                                                       ^^^^^^^^^^^^^^^^^
  mechanical_fix: introduce a new `let` binding before reuse"#;
    let read_only = r#"later.wf:21:76: error[SHARE-2]: ReadonlyWriteTarget
  source:     set row^.left.value = merged(current: move row^.left.value, more: move other^.value);
  marker:                                                                            ^^^^^^^^^^^^
  spelling: SharedRead state
  mechanical_fix: read this state without writing or consuming it; to update an ordinary shared object, use a target of a mutable Shared handle if one is available; fire cancellation through cancel_fire outside the atomic statement"#;
    for (formed, set, text) in [
        ("&row^.left", "&state^", read_only),
        ("&state^", "&row^.left", spent),
    ] {
        let source = format!(
            "struct Held {{\n  value: Box<u64>;\n}}\n\nstruct Row {{\n  left: Held;\n  right: Held;\n}}\n\nfn merged(current: Box<u64>, more: Box<u64>) -> result: Box<u64> pure {{\n  set current.inner = current.inner +wrap more.inner;\n  return move current;\n}}\n\nfn update(row: &Row, view: &SharedRead<Held>, n: u64) -> result: unit reads(view), writes(row) waits {{\n  atomic state = &view^ {{\n    let other = {formed};\n    if n > 0_u64 {{\n      set other = {set};\n    }}\n    set row^.left.value = merged(current: move row^.left.value, more: move other^.value);\n  }}\n  return unit;\n}}\n"
        );
        assert_eq!(rejection(&source).as_deref(), Some(text), "{source}");
    }
}

/// [CONST-2] a write may reach the constant the second arm names.
#[test]
fn a_write_through_a_later_arm_that_names_a_constant_is_rejected() {
    later_arm_fails(
        "const first: u64 = 2_u64;\n\nfn store(value: &u64, other: &u64, n: u64) -> result: unit writes(value), writes(other) {\n  let chosen = value;\n  if n > 0_u64 {\n    set chosen = &other^;\n  }\n  set chosen^ = first;\n  set other^ = 1_u64;\n  return unit;\n}\n",
        ("set chosen = &other^;", "set chosen = &first;"),
        r#"later.wf:8:7: error[CONST-2]: ImmutableSetTarget
  source:   set chosen^ = first;
  marker:       ^^^^^^^"#,
    );
}

/// [REF-1, OWN-13] a write to the enum the second arm names ends the variant
/// fact the match gave of it.
#[test]
fn a_payload_is_not_selected_after_a_write_to_a_later_arm() {
    later_arm_fails(
        "struct Row {\n  left: Option<u64>;\n  right: Option<u64>;\n  other: Option<u64>;\n}\n\nfn select(row: &Row, n: u64) -> result: unit writes(row) {\n  let chosen = &row^.left;\n  if n > 0_u64 {\n    set chosen = &row^.right;\n  }\n  match chosen^ {\n    None() => {\n    }\n    Some(..) => {\n      set row^.other = None<u64>();\n      let item = &chosen^.Some.value;\n      set item^ = 5_u64;\n    }\n  }\n  return unit;\n}\n",
        ("set row^.other", "set row^.right"),
        r#"later.wf:17:26: error[REF-1]: UnestablishedPayloadVariant
  source:       let item = &chosen^.Some.value;
  marker:                          ^^^^^^^^^^^
  place: chosen^
  variant: Some
  mechanical_fix: match the enum again and select the payload inside its variant arm before any overlapping write"#,
    );
}

/// [REF-1, ENT-3.S15] an arm's variant fact serves a payload selected again
/// through the same subscript of a joined reference, until a write of the
/// subscript's binding or of the element in the second arm.
#[test]
fn a_payload_is_selected_again_through_a_subscript_of_a_joined_reference() {
    let source = |between: &str| {
        format!(
            "struct Row {{\n  left: Array<Option<u64>, 4>;\n  right: Array<Option<u64>, 4>;\n}}\n\nfn again(row: &Row, at: u64, other: u64, n: u64) -> result: unit writes(row) contract {{\n  requires at < 4_u64;\n  requires other < 4_u64;\n}} {{\n  let chosen = &row^.left;\n  if n > 0_u64 {{\n    set chosen = &row^.right;\n  }}\n  match &chosen^[at] {{\n    Some(..) => {{\n      {between}\n      set chosen^[at].Some.value = 1_u64;\n    }}\n    None() => {{\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    let ends = "later.wf:17:22: error[REF-1]: UnestablishedPayloadVariant";
    let kept = source("let seen = n;");
    assert_eq!(rejection(&kept), None, "{kept}");
    for write in ["set at = other;", "set row^.right[other] = None<u64>();"] {
        let ended = source(write);
        let text = rejection(&ended);
        assert!(
            text.as_deref().is_some_and(|text| text.starts_with(ends)),
            "{ended}\n{text:?}"
        );
    }
}

/// [REF-2] the local the second arm names leaves scope.
#[test]
fn a_reference_ends_with_the_scope_of_a_later_arms_local() {
    later_arm_fails(
        "struct Cell {\n  a: u64;\n  b: u64;\n}\n\nfn store(cell: &Cell, n: u64) -> result: unit writes(cell) {\n  let outer = Cell(a: 0_u64, b: 0_u64);\n  let chosen = &cell^.a;\n  if n > 0_u64 {\n    let inner = Cell(a: 1_u64, b: 1_u64);\n    set outer.b = inner.a;\n    set chosen = &outer.a;\n  }\n  set chosen^ = 1_u64;\n  return unit;\n}\n",
        ("set chosen = &outer.a;", "set chosen = &inner.a;"),
        r#"later.wf:14:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = 1_u64;
  marker:       ^^^^^^^
  binder: chosen
  event: the scope of the local variable the path starts at ended
  mechanical_fix: form the reference again after that event"#,
    );
}

/// [REF-2, OWN-1] the value of the second arm moves out from under it.
#[test]
fn a_reference_ends_with_the_move_of_a_later_arms_owner() {
    later_arm_fails(
        "fn store(n: u64) -> result: u64 pure {\n  let left = box_new::<u64>(value: 1_u64);\n  let right = box_new::<u64>(value: 2_u64);\n  let other = box_new::<u64>(value: 3_u64);\n  let chosen = &left.inner;\n  if n > 0_u64 {\n    set chosen = &right.inner;\n  }\n  let taken = move other;\n  set chosen^ = taken.inner;\n  return taken.inner;\n}\n",
        ("move other", "move right"),
        r#"later.wf:10:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = taken.inner;
  marker:       ^^^^^^^
  binder: chosen
  event: the reference's path or a prefix of it was moved out of
  mechanical_fix: form the reference again after that event"#,
    );
}

/// [OP-10] the removal ends the selection the second arm made.
#[test]
fn a_reference_ends_with_a_removal_from_a_later_arms_window() {
    later_arm_fails(
        "fn store(left: &Slots<u64, 4>, right: &Slots<u64, 4>, other: &Slots<u64, 4>, n: u64) -> result: u64 writes(left), writes(right), writes(other) contract {\n  requires 1_u64 < left^.len;\n  requires 1_u64 < right^.len;\n  requires 1_u64 < other^.len;\n} {\n  let chosen = &left^[0_u64];\n  if n > 0_u64 {\n    set chosen = &right^[0_u64];\n  }\n  let taken = take_back(window: other);\n  set chosen^ = taken;\n  set left^[0_u64] = 1_u64;\n  set right^[0_u64] = 1_u64;\n  return taken;\n}\n",
        ("window: other)", "window: right)"),
        r#"later.wf:11:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = taken;
  marker:       ^^^^^^^
  binder: chosen
  event: a window operation moved the boundary or origin the reference was formed under
  mechanical_fix: form the reference again after that event"#,
    );
}

/// [REF-2, REF-4] a write through a run replaces an element, which lies one
/// level below the array although its path is a step longer.
#[test]
fn a_write_through_a_run_ends_a_reference_below_a_later_arms_element() {
    later_arm_fails(
        &format!(
            "{CELLS}fn keep(cells: &Array<Cell, 4>, n: u64) -> result: unit writes(cells) {{\n  let chosen = &cells^[2_u64].a;\n  if n > 0_u64 {{\n    set chosen = &cells^[3_u64].a;\n  }}\n  let run = &cells^[0_u64..2_u64];\n  reset(cell: &run^[1_u64]);\n  set chosen^ = 1_u64;\n  return unit;\n}}\n"
        ),
        ("cells^[3_u64]", "cells^[1_u64]"),
        r#"later.wf:18:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = 1_u64;
  marker:       ^^^^^^^
  binder: chosen
  event: a call wrote a proper prefix of the reference's path
  mechanical_fix: form the reference again after that event"#,
    );
}

const NODES: &str = "struct Node {\n  value: u64;\n  next: Option<Box<Node>>;\n}\n\n";

/// A loop that takes `cursor` down an owned list, so it may name any node.
fn descent(indent: &str) -> String {
    [
        "for (round in 0_u64..2_u64) {",
        "  match cursor^.next {",
        "    Some(value: child) => {",
        "      set cursor = &child^.inner;",
        "    }",
        "    None() => {",
        "      break;",
        "    }",
        "  }",
        "}",
    ]
    .map(|line| format!("{indent}{line}\n"))
    .concat()
}

/// A store of one `u64` through a reference that may name each of `arms`.
fn leaf_store(arms: &[&str]) -> String {
    let joined = (0..)
        .zip(arms)
        .map(|(at, arm)| match at {
            0 => format!("        let target = {arm};\n"),
            _ => format!("        if n > {at}_u64 {{\n          set target = {arm};\n        }}\n"),
        })
        .collect::<String>();
    format!("{joined}        set target^ = 3_u64;\n")
}

/// [REF-2] a store of one leaf preserves pointers, also where another arm
/// names a leaf inside a map entry, whichever comes first.
#[test]
fn a_leaf_store_beside_an_entry_arm_keeps_an_unknown_depth_cursor() {
    for arms in [["&root^.value", "&kept^"], ["&kept^", "&root^.value"]] {
        let source = format!(
            "{NODES}fn inspect(root: &Node, store: &Shared<ConcurrentHashMap<u64>>, key: &[u8], n: u64) -> result: u64 reads(store), reads(key), writes(root) waits {{\n  let cursor = root;\n{}  atomic t = &store^ {{\n    match t^[key] {{\n      Some(value: kept) => {{\n{}      }}\n      None() => {{\n      }}\n    }}\n  }}\n  return cursor^.value;\n}}\n",
            descent("  "),
            leaf_store(&arms)
        );
        assert_eq!(rejection(&source), None, "{source}");
    }
}

/// [REF-2] the arm in the entry is judged on its own beside the leaves of the
/// others, in each order of the three.
#[test]
fn an_entry_arm_beside_leaf_arms_is_judged_on_its_own() {
    let (leaf, index, entry) = ("&root^.value", "&slot", "&kept^[1_u64].value");
    for arms in [
        [leaf, index, entry],
        [leaf, entry, index],
        [index, leaf, entry],
        [index, entry, leaf],
        [entry, leaf, index],
        [entry, index, leaf],
    ] {
        let source = format!(
            "{NODES}fn inspect(root: &Node, store: &Shared<ConcurrentHashMap<Array<Node, 2>>>, key: &[u8], i: u64, n: u64) -> result: unit reads(store), reads(key), writes(root) waits contract {{\n  requires i < 2_u64;\n}} {{\n  atomic t = &store^ {{\n    match t^[key] {{\n      Some(value: kept) => {{\n        let slot = i;\n        let cursor = &kept^[slot];\n{}{}        set root^.value = cursor^.value;\n      }}\n      None() => {{\n      }}\n    }}\n  }}\n  return unit;\n}}\n",
            descent("        "),
            leaf_store(&arms)
        );
        assert_eq!(
            rejection(&source).as_deref(),
            Some(
                r#"later.wf:32:27: error[REF-2]: InvalidReferenceUse
  source:         set root^.value = cursor^.value;
  marker:                           ^^^^^^^^^^^^^
  binder: cursor
  event: a proper prefix of the reference's path was written
  mechanical_fix: form the reference again after that event"#
            ),
            "{source}"
        );
    }
}
