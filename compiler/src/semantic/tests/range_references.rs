//! [REF-4] range references, and [CALL-3]'s transport of a write through one.
//!
//! This module replaces `tests/slices.rs` (30 tests), whose subject was
//! v0.59's slice and view values. Every rule it exercised is retired, and each
//! retirement has a named successor:
//!
//! - [VIEW-1] view formation and the `slice_of` / `mut_slice_of` formers
//!   retire. The successor is [REF-4]'s `&x[lo..hi]`, a place form under the
//!   obligation `lo <= hi` and `hi <= x.len`, and re-slicing
//!   `&part^[a..b]`.
//! - [VIEW-2] range separation retires as a judgment of its own. The successor
//!   is [OWN-7]'s range-step relation, whose four non-strict orderings are
//!   submitted by [EFF-5] at a call and reported as
//!   `UndischargedCallSeparation` citing EFF-5.
//! - [VIEW-4] the slice type and [VIEW-6] the slice return ceiling retire.
//!   `Slice<T>` and `MutSlice<T>` are not types at all: `&[T]` is a reference
//!   KIND admitted only in parameter position [TYPE-8, GRAM-2], is never a
//!   stored value, never a result and never a generic type argument, and a
//!   returned reference is refused by [REF-3].
//! - The exclusive/shared distinction over a view retires with the permission
//!   markers: there is one reference kind, and whether a callee writes through
//!   it is stated by its effect row [EFF-1].
//! - Region-scoped loan lifetimes retire with regions [OWN-3, OWN-4, OWN-10,
//!   FORM-8]; the successor is [REF-2] validity, exercised in
//!   `tests/references.rs`.
//!
//! The [OP-4] cases slices.rs carried — the data-dependent scatter and the
//! scalar count bound — keep their live subject rule and belong with the other
//! subscript tests, not with the retired view apparatus.

use crate::{
    CallRequirementDisposition, SemanticIssueKind, SemanticLocation, SemanticOutcome, SemanticRule,
};

use super::{assert_accepts, assert_rule_kind, with_semantics};

/// Asserts that one source is refused by [FN-8] with the exact disposition and
/// the exact instantiated goal text the call owes.
fn assert_call_goal(source: &[u8], disposition: CallRequirementDisposition, goal: &str) {
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the call requirement must be refused: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Fn8);
        let SemanticIssueKind::UndischargedCallRequirement(detail) = issue.kind() else {
            panic!("FN-8 must identify the failing requirement: {issue:?}");
        };
        assert_eq!(detail.instantiated_goal, goal);
        assert_eq!(detail.disposition, disposition);
    });
}

/// [REF-4] `&x[lo..hi]` over an indexable place, re-slicing over another range
/// reference, and the kind's one measure `len` equal to `hi - lo`.
#[test]
fn a_range_reference_forms_and_reslices() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/ref4-pos-range-reference-and-reslice.wf"
    ));
}

/// [TYPE-7, DIAG-1] refusals cite the complete place (excluding the borrow
/// marker) and retain all three prescribed restructuring choices.
#[test]
fn range_referent_diagnostics_cite_complete_places_and_offer_repairs() {
    for (source, cited) in [
        (
            include_bytes!(
                "../../../../tests/conformance/cases/type7-neg-range-referent-borrow-parameter.wf"
            )
            .as_slice(),
            "r^",
        ),
        (
            include_bytes!("../../../../tests/conformance/cases/type7-neg-range-referent-field.wf")
                .as_slice(),
            "r^.field",
        ),
    ] {
        with_semantics(source, |outcome| {
            let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
                panic!("expected TYPE-7 at {cited:?}, got {outcome:?}");
            };
            assert_eq!(issue.rule(), SemanticRule::Type7);
            let SemanticIssueKind::RangeReferentUse { mechanical_fix } = issue.kind() else {
                panic!("expected a range-referent repair, got {issue:?}");
            };
            for repair in ["let q = r;", "&r^[i]", "&r^[a..b]"] {
                assert!(mechanical_fix.contains(repair), "missing repair {repair:?}");
            }
            let SemanticLocation::SourceNode(_, coordinate) = issue.location();
            let start = usize::try_from(coordinate.start().value()).expect("offset fits");
            let end = usize::try_from(coordinate.end().value()).expect("offset fits");
            assert_eq!(&source[start..end], cited.as_bytes());
        });
    }
}

/// [REF-4] a range reference over a `Ring` is a hard error: a wrapped window is
/// two extents and `&[T]` has one `len`.
#[test]
fn a_range_reference_over_a_ring_is_refused() {
    let source = include_bytes!("../../../../tests/conformance/cases/ref4-neg-range-over-ring.wf");
    assert_rule_kind(source, SemanticRule::Ref4, |kind| {
        matches!(kind, SemanticIssueKind::RangeOverRing { .. })
    });
}

/// [ENT-2, OP-15] a measure place may carry an ordinary subscript projection,
/// including one through a range reference. [OP-4] discharges the element
/// selection before the measure is read. The nested case keeps the real
/// `Box.inner` projection between the selected range element and the `Slots`
/// descriptor; borrowing the element into a separate reference must not be
/// required just to name either measure.
#[test]
fn a_range_element_measure_is_an_ordinary_subscripted_measure_place() {
    let source = br#"fn direct(items: &[Slots<u64, 2>]) -> length: u64 reads(items) contract {
  requires 0_u64 < items^.len;
} {
  return items^[0_u64].len;
}

fn nested(items: &[Box<Slots<u64, 2>>]) -> length: u64 reads(items) contract {
  requires 0_u64 < items^.len;
} {
  return items^[0_u64].inner.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [REF-4, OP-4, SET-1] a range may contain composite elements. Every
/// subscript below the selected outer element is an ordinary typed place step:
/// its offset is evaluated in source order, its own bound is discharged, and
/// read, write and borrow all name the same final scalar storage.
#[test]
fn nested_range_element_subscripts_are_complete_places() {
    let source = br#"fn exercise(rows: &[Array<u64, 2>], outer: u64, inner: u64) -> result: u64 writes(rows) contract {
  requires outer < rows^.len;
  requires inner < 2_u64;
} {
  let before = rows^[outer][inner];
  let changed = before +wrap 1_u64;
  set rows^[outer][inner] = changed;
  let selected = &rows^[outer][inner];
  return selected^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// Both positions of a nested range element path owe their own [OP-4]
/// judgment. The outer failure is reported before the inner position is
/// considered, following the source's base-outward evaluation order.
#[test]
fn an_out_of_bounds_outer_nested_range_index_is_an_op4_rejection() {
    let source = br#"fn invalid(rows: &[Array<u64, 2>]) -> result: u64 reads(rows) contract {
  requires rows^.len == 1_u64;
} {
  return rows^[1_u64][0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
    });
}

/// Discharging the outer range position does not authorize a nested Array
/// position. The inner suffix keeps its own base type and obligation.
#[test]
fn an_out_of_bounds_inner_nested_range_index_is_an_op4_rejection() {
    let source = br#"fn invalid(rows: &[Array<u64, 2>]) -> result: u64 reads(rows) contract {
  requires 0_u64 < rows^.len;
} {
  return rows^[0_u64][2_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
    });
}

/// [REF-1, ENT-2, ENT-3.S1] a nested path may extend a joined range after
/// the selected holder's own length has been proved sufficient. The branch
/// supplies that fact without equating either input's measure to the joined
/// holder or reducing the holder to one possible origin.
#[test]
fn a_nested_range_element_path_preserves_joined_origins() {
    let source = br#"fn inspect(left: &[Array<u64, 2>], right: &[Array<u64, 2>], flag: Bool) -> result: u64 reads(left), reads(right) {
  let rows = if flag {
    give left;
  } else {
    give right;
  }
  if rows^.len > 0_u64 {
    return rows^[0_u64][1_u64];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [ENT-2, ENT-3, ENT-6] the two incoming range measures and the joined
/// holder's measure are distinct terms. The fixed fact sources have no
/// reference-valued delivery rule that transports the former bounds to the
/// latter. Preserve this source as an unproved OP-4 control: mathematical
/// safety alone must not authorize an extra alias-based proof route.
#[test]
fn incoming_range_bounds_do_not_invent_a_joined_holder_length_fact() {
    let source = br#"fn inspect(left: &[Array<u64, 2>], right: &[Array<u64, 2>], flag: Bool) -> result: u64 reads(left), reads(right) contract {
  requires 0_u64 < left^.len;
  requires 0_u64 < right^.len;
} {
  let rows = if flag {
    give left;
  } else {
    give right;
  }
  return rows^[0_u64][1_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
    });
}

/// [REF-2] replacing the outer composite element writes a proper prefix of a
/// reference to one of its nested scalars. Keeping only the outer range index
/// or dropping the suffix would incorrectly leave this reference valid.
#[test]
fn replacing_a_range_element_invalidates_a_nested_element_reference() {
    let source = br#"fn invalid(rows: &[Array<u64, 2>]) -> result: u64 writes(rows) contract {
  requires 0_u64 < rows^.len;
} {
  let selected = &rows^[0_u64][0_u64];
  let replacement = array_filled::<u64, 2>(value: 9_u64);
  set rows^[0_u64] = replacement;
  return selected^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Ref2, |_| true);
}

/// The subscript inside a measure place owes the same [OP-4] bound as every
/// other subscript. A one-element range cannot admit element one, even though
/// the selected element's `len` would itself be a total [OP-15] read.
#[test]
fn an_out_of_bounds_range_element_measure_is_an_op4_rejection() {
    let source = br#"fn invalid(items: &[Slots<u64, 2>]) -> length: u64 reads(items) contract {
  requires items^.len == 1_u64;
} {
  return items^[1_u64].len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
    });
}

/// [REF-1, MSR-2] a measure through a joined range holder reads the element
/// selected at run time. Its own guard is sufficient for a downstream use on
/// either incoming path. Without that guard, a fact about the first possible
/// referent must not hide the second referent's contradictory length.
#[test]
fn a_joined_range_element_measure_checks_every_possible_target() {
    let source = |check: &str| {
        format!(
            r#"fn needs_one(value: u64) -> result: unit pure contract {{
  requires value == 1_u64;
}} {{
  return unit;
}}

fn examine(flag: Bool) -> result: unit pure {{
  let left_row = slots_new::<u64, 2>();
  place_back(window: &left_row, value: 11_u64);
  let right_row = slots_new::<u64, 2>();
  let left = slots_new::<Slots<u64, 2>, 1>();
  place_back(window: &left, value: move left_row);
  let right = slots_new::<Slots<u64, 2>, 1>();
  place_back(window: &right, value: move right_row);
  let items = if flag {{
    give &left[0_u64..1_u64];
  }} else {{
    give &right[0_u64..1_u64];
  }}
{check}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}

fn opaque_u64(value: u64) -> result: u64 pure {{
  return value;
}}
"#,
        )
    };
    let guarded = source(
        "  let count = opaque_u64(value: items^.len);\n  if 0_u64 < count {\n    let observed = items^[0_u64].len;\n    if observed == 1_u64 {\n      let answer = needs_one(value: items^[0_u64].len);\n    }\n  }",
    );
    assert_accepts(guarded.as_bytes());
    let conflicting = source(
        "  let count = opaque_u64(value: items^.len);\n  if 0_u64 < count {\n    if left[0_u64].len == 1_u64 {\n      if right[0_u64].len == 0_u64 {\n        let answer = needs_one(value: items^[0_u64].len);\n      }\n    }\n  }",
    );
    assert_rule_kind(conflicting.as_bytes(), SemanticRule::Fn8, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedCallRequirement(_))
    });
}

/// [MSR-2, ENT-5] replacing a measured range element through a second alias
/// kills the guarded fact about that element's old descriptor. The range
/// itself remains a valid view of the outer window, but its newly empty inner
/// window cannot use the stale length to discharge a downstream requirement
/// [FN-8].
#[test]
fn a_range_element_measure_dies_on_a_write_through_an_alias() {
    let source = br#"fn needs_one(value: u64) -> result: unit pure contract {
  requires value == 1_u64;
} {
  return unit;
}

fn wipe(window: &Slots<u64, 2>) -> result: unit writes(window) {
  let empty = slots_new::<u64, 2>();
  set window^ = move empty;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let row = slots_new::<u64, 2>();
  place_back(window: &row, value: 17_u64);
  let outer = slots_new::<Slots<u64, 2>, 1>();
  place_back(window: &outer, value: move row);
  let items = &outer[0_u64..1_u64];
  if items^[0_u64].len == 1_u64 {
    let aliased = &items^[0_u64];
    let cleared = wipe(window: aliased);
    let invalid = needs_one(value: items^[0_u64].len);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Fn8, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedCallRequirement(_))
    });
}

/// [REF-4] formation submits `lo <= hi` and `hi <= x.len` to [MSR-4]. An
/// endpoint above the base's length discharges neither, and the rejection
/// carries the residual and the rule's own restructuring.
#[test]
fn an_endpoint_above_the_length_leaves_the_formation_undischarged() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u64, 4>(value: 0_u64);
  let hi = 9_u64;
  let part = &a[0_u64..hi];
  let seen = part^.len;
  if seen == 9_u64 {
  } else {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Ref4, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedRangeFormationObligation { .. }
        )
    });
}

/// [CALL-3] a write through a range reference reaches the range's element
/// storage and no measure of the origin place itself, so after the call the
/// caller still holds both lengths and the bytes the callee wrote.
#[test]
fn a_write_through_a_range_reference_keeps_both_lengths() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths.wf"
    ));
}

/// Asserts the [OP-4] rejection of the `cells[c]` read whose bound a killed
/// element-measure fact would otherwise have supplied.
///
/// The conformance verdict names only the rule. These fixtures also subscript
/// the origin in their guard and loop endpoint, so an [OP-4] rejection there,
/// from a write that wrongly killed the origin's own length, would satisfy
/// the rule alone; the residual pins the rejection to the stale element fact.
fn assert_cells_read_unproved(source: &[u8]) {
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedBoundsObligation { residual, .. }
                if residual == "c < cells.len"
        )
    });
}

/// [CALL-3, EFF-5] a range formed at the call, `&rows[1..3]` or the re-slice
/// `&view^[1..3]`, names its source's path extended by the formation's
/// own range step, the path a bound range reference names. Its projected write
/// therefore kills the guarded measure of an element the range may contain,
/// and the rejection lands on the read that measure bounded.
#[test]
fn a_write_through_an_inline_range_kills_the_element_measure_it_may_reach() {
    assert_cells_read_unproved(include_bytes!(
        "../../../../tests/conformance/cases/call3-neg-inline-range-write-kills-element-measure.wf"
    ));
    assert_cells_read_unproved(include_bytes!(
        "../../../../tests/conformance/cases/call3-neg-inline-reslice-write-kills-element-measure.wf"
    ));
}

/// [OWN-7] separates an index step from a range step once the index is
/// proved outside the range, here by written literals: element 1 lies before
/// the range `2..3`. A write through that range therefore keeps the guarded
/// measure of `rows[1]`, and the bound and inline spellings of the range reach
/// the same verdict; a range that contains the element still kills it.
#[test]
fn an_index_outside_a_written_range_is_separated_from_it() {
    let body = |call: &str| {
        format!(
            "fn refill(part: &[Slots<u64, 8>], at: u64) -> result: unit writes(part) contract {{
  requires at < part^.len;
}} {{
  let fresh = slots_new::<u64, 8>();
  set part^[at] = move fresh;
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  let rows = slots_new::<Slots<u64, 8>, 4>();
  let first = slots_new::<u64, 8>();
  let second = slots_new::<u64, 8>();
  let third = slots_new::<u64, 8>();
  place_back(window: &rows, value: move first);
  place_back(window: &rows, value: move second);
  place_back(window: &rows, value: move third);
  let cells = array_filled::<u64, 3>(value: 7_u64);
  let total = 0_u64;
  if rows[1_u64].len <= cells.len {{
{call}    for (c in 0_u64..rows[1_u64].len) {{
      let cell = cells[c];
      set total = total +wrap cell;
    }}
  }}
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    };
    assert_accepts(body("    refill(part: &rows[2_u64..3_u64], at: 0_u64);\n").as_bytes());
    assert_accepts(
        body("    let tail = &rows[2_u64..3_u64];\n    refill(part: tail, at: 0_u64);\n")
            .as_bytes(),
    );
    assert_cells_read_unproved(
        body("    refill(part: &rows[1_u64..3_u64], at: 0_u64);\n").as_bytes(),
    );
    // Control: with no write the guard discharges the read.
    assert_accepts(body("").as_bytes());
}

/// [REF-4, MSR-2] overlapping views still carry distinct immutable range
/// descriptors. A direct element commit and a projected callee element write
/// through the wider view therefore preserve the narrower view's formed
/// length. Whole-origin replacement remains the [REF-2] rejection exercised
/// by `references::a_reslice_of_a_joined_range_is_invalidated_by_either_origin_replacement`.
#[test]
fn overlapping_range_element_writes_preserve_each_formed_length() {
    let source = br#"fn needs_two(part: &[u8]) -> result: unit reads(part) contract {
  requires part^.len == 2_u64;
} {
  let observed = part^.len;
  return unit;
}

fn write_first(part: &[u8]) -> result: unit writes(part) contract {
  requires 0_u64 < part^.len;
} {
  set part^[0_u64] = 9_u8;
  return unit;
}

fn exercise(values: &Slots<u8, 4>) -> result: unit writes(values) contract {
  requires values^.len == 3_u64;
} {
  let wider = &values^[0_u64..3_u64];
  let narrower = &values^[1_u64..3_u64];
  set wider^[1_u64] = 7_u8;
  let after_direct = needs_two(part: narrower);
  let written = write_first(part: wider);
  let after_call = needs_two(part: narrower);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

const CONDITIONAL_RANGE_SEPARATION_HELPERS: &str = r#"fn touch(left: &[Slots<u64, 2>], right: &[Slots<u64, 2>]) -> result: unit writes(left), writes(right) contract {
  requires 0_u64 < left^.len;
  requires 0_u64 < right^.len;
} {
  wipe(window: &left^[0_u64]);
  wipe(window: &right^[0_u64]);
  return unit;
}

fn wipe(window: &Slots<u64, 2>) -> result: unit writes(window) {
  let empty = slots_new::<u64, 2>();
  set window^ = move empty;
  return unit;
}
"#;

/// [OWN-7, EFF-5] a range-separation proof is available under the guard that
/// establishes it. This is the positive control for the flow-sensitive
/// non-leak cases below.
#[test]
fn a_range_separation_is_available_in_its_dominating_guard() {
    let source = format!(
        "{CONDITIONAL_RANGE_SEPARATION_HELPERS}
fn inspect(values: &Array<Slots<u64, 2>, 2>, hi: u64, lo: u64) -> result: unit writes(values) contract {{
  requires 1_u64 <= hi;
  requires hi <= 2_u64;
  requires lo <= 1_u64;
}} {{
  let left = &values^[0_u64..hi];
  let right = &values^[lo..2_u64];
  if hi <= lo {{
    touch(left: left, right: right);
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    assert_accepts(source.as_bytes());
}

/// [OWN-7, ENT-5] a proof established only in one arm is unavailable after
/// the join. Otherwise the write through `right` can retain the stale length
/// of the overlapping slot selected through `left`.
#[test]
fn a_conditional_range_separation_does_not_escape_its_join() {
    let source = format!(
        "{CONDITIONAL_RANGE_SEPARATION_HELPERS}
fn inspect(values: &Array<Slots<u64, 2>, 2>, hi: u64, lo: u64) -> result: u64 writes(values) contract {{
  requires 1_u64 <= hi;
  requires hi <= 2_u64;
  requires lo <= 1_u64;
}} {{
  let left = &values^[0_u64..hi];
  let right = &values^[lo..2_u64];
  if hi <= lo {{
    touch(left: left, right: right);
  }}
  let selected = &left^[0_u64];
  if selected^.len == 1_u64 {{
    wipe(window: &right^[0_u64]);
    return selected^[0_u64];
  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |_| true);
}

/// The sibling arm has the opposite guard, so a proof recorded while walking
/// the first arm must not affect its overlap judgments.
#[test]
fn a_range_separation_does_not_leak_into_a_sibling_arm() {
    let source = format!(
        "{CONDITIONAL_RANGE_SEPARATION_HELPERS}
fn inspect(values: &Array<Slots<u64, 2>, 2>, hi: u64, lo: u64) -> result: u64 writes(values) contract {{
  requires 1_u64 <= hi;
  requires hi <= 2_u64;
  requires lo <= 1_u64;
}} {{
  let left = &values^[0_u64..hi];
  let right = &values^[lo..2_u64];
  if hi <= lo {{
    touch(left: left, right: right);
  }} else {{
    let selected = &left^[0_u64];
    if selected^.len == 1_u64 {{
      wipe(window: &right^[0_u64]);
      return selected^[0_u64];
    }}
  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |_| true);
}

/// A counted loop has a zero-trip predecessor. A separation proved in its
/// body therefore cannot be available after loop exhaustion.
#[test]
fn a_range_separation_does_not_escape_a_maybe_zero_trip_loop() {
    let source = format!(
        "{CONDITIONAL_RANGE_SEPARATION_HELPERS}
fn inspect(values: &Array<Slots<u64, 2>, 2>, hi: u64, lo: u64, count: u64) -> result: u64 writes(values) contract {{
  requires 1_u64 <= hi;
  requires hi <= 2_u64;
  requires lo <= 1_u64;
}} {{
  let left = &values^[0_u64..hi];
  let right = &values^[lo..2_u64];
  for (i in 0_u64..count) {{
    if hi <= lo {{
      touch(left: left, right: right);
    }}
  }}
  let selected = &left^[0_u64];
  if selected^.len == 1_u64 {{
    wipe(window: &right^[0_u64]);
    return selected^[0_u64];
  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |_| true);
}

/// [REF-4, OP-10] a range reference captures its own immutable descriptor.
/// Growing its backing Slots writes `next` and `len`, but neither write
/// changes the range's formed length or the bound for an element inside it.
#[test]
fn growing_the_backing_window_preserves_a_formed_range_length() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let values = slots_new::<u8, 4>();
  place_back(window: &values, value: 11_u8);
  let part = &values[0_u64..1_u64];
  place_back(window: &values, value: 22_u8);
  let first = part^[0_u64];
  return std::process::exit_status(code: first);
}
"#;
    assert_accepts(source);
}

/// [CALL-1] a reference parameter the callee only reads contributes no write,
/// so with no other writing argument every fact survives.
#[test]
fn a_read_only_reference_argument_keeps_every_fact() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/call1-pos-a-shared-borrow-keeps-every-fact.wf"
    ));
}

/// [OWN-7] two index steps whose offsets the fixed [ENT-6] families prove
/// distinct select two different storages, which is the acceptance half the
/// overlap relation must keep.
#[test]
fn proved_distinct_indices_do_not_overlap() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/own7-pos-distinct-noverlap.wf"
    ));
}

/// One callee whose requirement is stated over the range its parameter names.
///
/// [REF-4]: a range reference's "one measure is `len`, equal to `hi - lo`
/// [MSR-1]". [MSR-1] gives `&[T]` its own row, `len` = "range elements,
/// exact", and [OP-15] spells the read `part^.len`. So at every call the
/// requirement is instantiated over the actual range's own length and never
/// over the length of the storage that range was formed from: the range
/// `a[2..4]` of a four-element array has two elements, and an offset judged
/// against `a.len` would be admitted and would read outside the range.
const RANGE_OFFSET_CALLEE: &str = r#"fn at(part: &[u8], offset: u64) -> result: u8 reads(part) contract {
  requires offset < part^.len;
} {
  return part^[offset];
}
"#;

/// A range a binding names: the requirement is that binding's own `len`, and
/// the goal names the place the writer wrote, `view^` [REF-1, OP-15].
#[test]
fn a_requirement_over_a_bound_range_is_that_ranges_length() {
    let body = |offset: &str| {
        format!(
            "{RANGE_OFFSET_CALLEE}
fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 4>(value: 1_u8);
  let view = &a[2_u64..4_u64];
  let x = at(part: view, offset: {offset});
  return std::process::exit_status(code: x);
}}
"
        )
    };
    assert_accepts(body("1_u64").as_bytes());
    assert_call_goal(
        body("3_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "3_u64 < view^.len",
    );
}

/// A range formed at the call names no binding, so it has no [ENT-2] place of
/// its own. Its goal keeps the formation's range step over the storage path,
/// which is what holds its `len` apart from that storage's own `len`
/// (compiler/checker-facts, pending: "A `&[T]` actual that forms its range at
/// the call keeps that formation's range step over the resolved storage path,
/// as one ordered projection of the goal datum"). The length is the
/// mathematical difference of the two captured endpoints [REF-4], so `a[2..4]`
/// is two elements although `a` is four.
#[test]
fn a_requirement_over_a_range_formed_at_the_call_is_that_ranges_length() {
    let body = |offset: &str| {
        format!(
            "{RANGE_OFFSET_CALLEE}
fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 4>(value: 1_u8);
  let x = at(part: &a[2_u64..4_u64], offset: {offset});
  return std::process::exit_status(code: x);
}}
"
        )
    };
    assert_accepts(body("1_u64").as_bytes());
    assert_call_goal(
        body("3_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "3_u64 < a[2_u64..4_u64].len",
    );
}

/// [REF-4]: "Re-slicing is admitted: `&part^[a..b]` under
/// `a <= b <= part^.len`." The inner range's `len` is its own `b - a`,
/// not the outer range's and not the array's.
#[test]
fn a_requirement_over_a_reslice_is_the_inner_ranges_length() {
    let body = |offset: &str| {
        format!(
            "{RANGE_OFFSET_CALLEE}
fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 4>(value: 1_u8);
  let view = &a[0_u64..4_u64];
  let sub = &view^[2_u64..4_u64];
  let x = at(part: sub, offset: {offset});
  return std::process::exit_status(code: x);
}}
"
        )
    };
    assert_accepts(body("1_u64").as_bytes());
    assert_call_goal(
        body("3_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "3_u64 < sub^.len",
    );
}

/// A range forwarded through a `&[T]` parameter: [REF-1] makes "passing a bare
/// reference variable where a `&T` or `&[T]` parameter is expected passes that
/// reference", so the inner call's requirement instantiates over the
/// forwarding function's own parameter and is discharged, or refuted, from
/// that function's entry facts alone [ENT-3.S4].
#[test]
fn a_requirement_over_a_forwarded_range_is_the_forwarded_ranges_length() {
    let body = |offset: &str| {
        format!(
            "{RANGE_OFFSET_CALLEE}
fn forward(part: &[u8]) -> result: u8 reads(part) contract {{
  requires part^.len == 2_u64;
}} {{
  return at(part: part, offset: {offset});
}}

fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 4>(value: 1_u8);
  let view = &a[2_u64..4_u64];
  let x = forward(part: view);
  return std::process::exit_status(code: x);
}}
"
        )
    };
    assert_accepts(body("1_u64").as_bytes());
    assert_call_goal(
        body("3_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "3_u64 < part^.len",
    );
}

/// [ENT-3.S6]: "`let part = &P[lo..hi];` for a tracked P establishes
/// `part^.len = hi - lo` after [REF-4]'s domain goals discharge, over
/// the exact current-value images captured where the endpoints are evaluated."
/// It is an ordinary fact of the state, so a caller that has just formed the
/// range discharges an equality over its length and refutes a different one.
/// `&table[4_u64..24_u64]` is twenty elements however long `table` is.
#[test]
fn a_range_formation_establishes_its_length_equality() {
    let body = |length: &str| {
        format!(
            "fn expects(part: &[u8]) -> result: u64 reads(part.len) contract {{
  requires part^.len == {length};
}} {{
  return part^.len;
}}

fn main() -> status: std::process::ExitStatus pure {{
  let table = array_filled::<u8, 32>(value: 0_u8);
  let view = &table[4_u64..24_u64];
  let n = expects(part: view);
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    };
    assert_accepts(body("20_u64").as_bytes());
    assert_call_goal(
        body("32_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "view^.len == 32_u64",
    );
}

/// [ENT-3.S6] carries the current endpoint images into an inline range actual,
/// so an ordinary ordering fact proves that the formed range is nonempty.
#[test]
fn dynamic_inline_range_length_discharge_uses_its_endpoint_ordering() {
    let source = br#"fn nonempty(part: &[u8]) -> result: u64 reads(part.len) contract {
  requires 0_u64 < part^.len;
} {
  return part^.len;
}

fn examine(lo: u64) -> result: unit pure {
  let a = array_filled::<u8, 4>(value: 0_u8);
  let hi = 3_u64;
  if lo < hi {
    let n = nonempty(part: &a[lo..hi]);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  examine(lo: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// Rebinding a range reference replaces its captured measure. The requirement
/// after the assignment therefore sees the new four-element range.
#[test]
fn rebinding_a_range_reference_replaces_its_captured_length() {
    let source = format!(
        "{RANGE_OFFSET_CALLEE}
fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 4>(value: 0_u8);
  let part = &a[2_u64..3_u64];
  set part = &a[0_u64..4_u64];
  let x = at(part: part, offset: 3_u64);
  return std::process::exit_status(code: x);
}}
"
    );
    assert_accepts(source.as_bytes());
}

/// [REF-4, ENT-5] assigning a new range to the holder replaces its captured
/// descriptor. A window-part preservation rule must not retain the old
/// one-element length across this whole-holder write.
#[test]
fn rebinding_a_range_reference_does_not_retain_the_old_length() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 2>(value: 0_u8);
  let part = &a[0_u64..1_u64];
  set part = &a[0_u64..0_u64];
  let first = part^[0_u64];
  return std::process::exit_status(code: first);
}
"#;
    assert_rule_kind(source, SemanticRule::Op4, |_| true);
}

/// Endpoint bindings are evaluated when a range is formed. Later assignments
/// cannot rewrite the length already stored in the reference descriptor.
#[test]
fn a_bound_range_keeps_the_endpoint_images_captured_at_formation() {
    let body = |length: &str| {
        format!(
            "fn expects(part: &[u8]) -> result: u64 reads(part.len) contract {{
  requires part^.len == {length};
}} {{
  return part^.len;
}}

fn main() -> status: std::process::ExitStatus pure {{
  let a = array_filled::<u8, 6>(value: 0_u8);
  let lo = 1_u64;
  let hi = 3_u64;
  let part = &a[lo..hi];
  set lo = 0_u64;
  set hi = 6_u64;
  let n = expects(part: part);
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    };
    assert_accepts(body("2_u64").as_bytes());
    assert_call_goal(
        body("6_u64").as_bytes(),
        CallRequirementDisposition::Refuted,
        "part^.len == 6_u64",
    );
}

/// Two inline ranges reuse the same endpoint binding spellings but evaluate
/// them at different times, so their call goals retain distinct lengths.
#[test]
fn inline_ranges_separated_by_endpoint_mutation_keep_distinct_lengths() {
    let source = br#"fn below_three(part: &[u8]) -> result: u64 reads(part.len) contract {
  requires part^.len < 3_u64;
} {
  return part^.len;
}

fn above_three(part: &[u8]) -> result: u64 reads(part.len) contract {
  requires part^.len > 3_u64;
} {
  return part^.len;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 6>(value: 0_u8);
  let lo = 1_u64;
  let hi = 3_u64;
  let first = below_three(part: &a[lo..hi]);
  set lo = 0_u64;
  set hi = 4_u64;
  let second = above_three(part: &a[lo..hi]);
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [OWN-7, REF-2] a reference into an element outside a range a callee
/// writes survives the call once the call's entry state proves the index at
/// or after the range's end; a reference the entry state may put inside the
/// range dies with the element the callee may replace.
#[test]
fn a_reference_outside_a_written_range_survives_the_write() {
    let program = |bound: &str| {
        format!(
            "struct Pair {{
  x: u64;
  y: u64;
}}

fn zero(part: &[Pair], at: u64) -> result: unit writes(part) contract {{
  requires at < part^.len;
}} {{
  let fresh = Pair(x: 0_u64, y: 0_u64);
  set part^[at] = fresh;
  return unit;
}}

fn run(values: &Array<Pair, 8>, lo: u64, hi: u64, k: u64) -> result: u64 writes(values) contract {{
  requires lo < hi;
  requires {bound};
  requires k < 8_u64;
}} {{
  let observed_state = &values^[k].x;
  zero(part: &values^[lo..hi], at: 0_u64);
  let seen = observed_state^;
  return seen;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    };
    assert_accepts(program("hi <= k").as_bytes());
    assert_rule_kind(
        program("hi <= 8_u64").as_bytes(),
        SemanticRule::Ref2,
        |kind| matches!(kind, SemanticIssueKind::InvalidReferenceUse { .. }),
    );
}

/// Every selector recorded inside a proof-only measure must be answered,
/// even when the measure's value is nonnegative without any additional fact.
/// These proof-only reads exhibit no body effect [EFF-2].
#[test]
fn direct_run_measures_judge_selectors_in_requirements_and_invariants() {
    for (storage, selector, outer_bound) in [
        ("Segments<u64>", "values^[item]", "values^.len"),
        ("Paged<u64>", "values^.pages[item]", "values^.pages.len"),
    ] {
        for in_requirement in [true, false] {
            for bound in ["<", "<="] {
                let (requirement, invariant) = if in_requirement {
                    (
                        format!("  requires 0_u64 <= {selector}.len;\n"),
                        String::new(),
                    )
                } else {
                    (
                        String::new(),
                        format!("  invariant nonnegative: 0_u64 <= {selector}.len;\n"),
                    )
                };
                let source = format!(
                    r#"fn inspect(values: &{storage}, item: u64) -> result: unit pure contract {{
  requires item {bound} {outer_bound};
{requirement}}} {{
{invariant}  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
                );
                if bound == "<" {
                    assert_accepts(source.as_bytes());
                } else {
                    with_semantics(source.as_bytes(), |outcome| {
                        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
                            panic!("selector bound must be rejected: {outcome:?}");
                        };
                        assert_eq!(issue.rule(), SemanticRule::Op4);
                        let SemanticIssueKind::UndischargedBoundsObligation { residual, .. } =
                            issue.kind()
                        else {
                            panic!("expected the selector's bounds obligation: {issue:?}");
                        };
                        assert_eq!(residual, &format!("item < {outer_bound}"));
                    });
                }
            }
        }
    }
}

/// A page index in a contract is a formal ordinal, not a captured subscript.
/// Formation, body checking and call substitution must retain its page path;
/// the caller deliberately gives the value parameters different ordinals.
#[test]
fn page_measure_requirements_substitute_the_page_parameter() {
    let source = |bound| {
        format!(
            r#"fn at(values: &Paged<u64>, item: u64, slot: u64) -> result: u64 reads(values) contract {{
  requires item < values^.pages.len;
  requires slot < values^.pages[item].len;
}} {{
  return values^.pages[item][slot];
}}

fn forward(offset: u64, pages: &Paged<u64>, selected: u64) -> result: u64 reads(pages) contract {{
  requires selected < pages^.pages.len;
  requires offset {bound} pages^.pages[selected].len;
}} {{
  return at(values: pages, item: selected, slot: offset);
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert_accepts(source("<").as_bytes());
    assert_call_goal(
        source("<=").as_bytes(),
        CallRequirementDisposition::Unproved,
        "offset < pages^.pages[selected].len",
    );
}

/// [ENT-3.S6] an inline page borrow's call proof retains the formation
/// equality between distinct captured and direct length terms. A segment
/// borrow instead reuses the direct length's ordinary index identity [ENT-2].
#[test]
fn run_borrow_length_keeps_page_formation_evidence_and_segment_identity() {
    use crate::semantic::entailment::{DerivationNode, FlowEventKind, Relation, TermKind};
    use crate::semantic::model::CheckedMeasure;
    use crate::semantic::places::PlaceStep;

    with_semantics(
        include_bytes!(
            "../../../../tests/conformance/cases/ent2-pos-run-borrow-length-at-formation.wf"
        ),
        |outcome| {
            let SemanticOutcome::Complete(program) = outcome else {
                panic!("{outcome:?}");
            };
            let page = &program
                .data
                .functions
                .iter()
                .find(|function| function.name == "inspect_page")
                .expect("page helper")
                .entailment;
            assert_eq!(page.call_goals.len(), 1);
            let root = page.call_goals[0].derivation.expect("discharged call goal");
            let mut pending = vec![root];
            let mut seen = vec![false; page.derivations.nodes.len()];
            let mut found_formation = false;
            while let Some(id) = pending.pop() {
                if std::mem::replace(&mut seen[id.0 as usize], true) {
                    continue;
                }
                let node = &page.derivations.nodes[id.0 as usize];
                pending.extend(node.parent_ids());
                let DerivationNode::SourceBound {
                    relation:
                        Relation::Equal {
                            left,
                            right,
                            difference: 0,
                        },
                    event,
                    ..
                } = node
                else {
                    continue;
                };
                if page.derivations.events[event.0 as usize].kind != FlowEventKind::S6 {
                    continue;
                }
                let (
                    TermKind::Measure(CheckedMeasure::Length, captured),
                    TermKind::Measure(CheckedMeasure::Length, direct),
                ) = (
                    &page.inventory.terms[left.0 as usize],
                    &page.inventory.terms[right.0 as usize],
                )
                else {
                    continue;
                };
                let mut current = captured.clone();
                let Some(PlaceStep::Page(index)) = current.path.last_mut() else {
                    continue;
                };
                *index = index.goal_identity();
                if captured != direct && &current == direct {
                    found_formation = true;
                }
            }
            assert!(
                found_formation,
                "the call proof must use the page's S6 equality"
            );

            let segment = &program
                .data
                .functions
                .iter()
                .find(|function| function.name == "inspect_segment")
                .expect("segment helper")
                .entailment;
            assert_eq!(segment.call_goals.len(), 1);
            assert!(segment.call_goals[0].derivation.is_some());
            let segment_lengths = segment
                .inventory
                .terms
                .iter()
                .filter(|term| {
                    matches!(term, TermKind::Measure(CheckedMeasure::Length, place)
                    if matches!(place.path.last(), Some(PlaceStep::Index(_))))
                })
                .count();
            assert_eq!(
                segment_lengths, 1,
                "direct and borrowed segment lengths share one term"
            );
        },
    );
}

/// [ENT-2, FN-8] the direct guard on the Segments descriptor below a page
/// supplies the same length term as a callee's borrowed referent. The element
/// write between guard and call preserves that descriptor fact [MSR-2].
#[test]
fn a_borrow_below_a_direct_page_selector_reuses_the_guarded_length() {
    use crate::semantic::entailment::TermKind;
    use crate::semantic::model::CheckedMeasure;
    use crate::semantic::places::PlaceStep;

    with_semantics(
        include_bytes!("../../../../tests/conformance/cases/op4-pos-nested-run-places.wf"),
        |outcome| {
            let SemanticOutcome::Complete(program) = outcome else {
                panic!("the earlier direct guards must discharge the borrowed call: {outcome:?}");
            };
            let selected = program
                .data
                .functions
                .iter()
                .find(|function| function.name == "read_selected")
                .expect("borrowed Segments helper");
            let main = &program
                .data
                .functions
                .iter()
                .find(|function| function.name == "main")
                .expect("caller")
                .entailment;
            let requirements = main
                .call_goals
                .iter()
                .filter(|goal| goal.callee == selected.id)
                .collect::<Vec<_>>();
            assert_eq!(requirements.len(), 2);
            assert!(requirements.iter().all(|goal| goal.derivation.is_some()));
            let lengths = main
                .inventory
                .terms
                .iter()
                .filter_map(|term| match term {
                    TermKind::Measure(CheckedMeasure::Length, place)
                        if matches!(
                            place.path.as_slice(),
                            [
                                PlaceStep::Deref,
                                PlaceStep::Page(_),
                                PlaceStep::Index(_),
                                PlaceStep::Deref
                            ]
                        ) =>
                    {
                        Some(place)
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(
                lengths.len(),
                1,
                "direct and borrowed inner.len must share one term"
            );
            let PlaceStep::Page(offset) = lengths[0].path[1] else {
                unreachable!("filtered page step");
            };
            assert_eq!(offset, offset.goal_identity());
        },
    );
}

/// [MSR-2] canonical identity does not make a direct page length immutable:
/// place_back writes the owner's length and kills the earlier equality.
#[test]
fn direct_page_length_fact_dies_after_place_back() {
    assert_call_goal(
        include_bytes!(
            "../../../../tests/conformance/cases/msr2-neg-direct-page-length-after-append.wf"
        ),
        CallRequirementDisposition::Unproved,
        "p^.pages[0_u64].len == 1_u64",
    );
}

/// [REF-4, MSR-2] a guard on the borrow's captured length survives append
/// and discharges the later requirement on that same captured length.
#[test]
fn borrowed_page_length_survives_append() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/ent2-pos-borrowed-page-length-after-append.wf"
    ));
}

/// [ENT-3.S6, MSR-2] append kills the formation equality's direct term while
/// the captured-length fact survives; the later direct read remains unproved.
#[test]
fn borrowed_page_length_does_not_identify_a_direct_read_after_append() {
    assert_call_goal(
        include_bytes!(
            "../../../../tests/conformance/cases/ent2-neg-borrowed-page-length-as-current.wf"
        ),
        CallRequirementDisposition::Unproved,
        "p^.pages[0_u64].len == 1_u64",
    );
}

/// [ENT-5, MSR-2] grow_paged preserves initialized-length support, including
/// a direct page length derived from that length and an unchanged page offset.
#[test]
fn direct_page_length_fact_survives_grow_paged() {
    assert_accepts(include_bytes!(
        "../../../../tests/conformance/cases/msr2-pos-direct-page-length-after-grow.wf"
    ));
}

/// [MSR-2] removal reaches direct length support through take_back's len
/// write. The later page selector is bounded again, so the failed obligation
/// is the element's bound against the page length, not the page-count bound.
#[test]
fn direct_page_element_bound_dies_after_take_back() {
    with_semantics(
        include_bytes!(
            "../../../../tests/conformance/cases/op4-neg-paged-page-place-stale-length.wf"
        ),
        |outcome| {
            let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
                panic!("the stale element bound must be refused: {outcome:?}");
            };
            assert_eq!(issue.rule(), SemanticRule::Op4);
            let SemanticIssueKind::UndischargedBoundsObligation { residual, .. } = issue.kind()
            else {
                panic!("expected the element's bounds obligation: {issue:?}");
            };
            assert_eq!(residual, "1_u64 < values^.pages[0_u64].len");
        },
    );
}

/// The checked paths, rather than merely acceptance, must identify the same
/// storage under direct access and a bound range, with ordinary OWN-7 answers.
#[test]
fn direct_segment_elements_retain_borrowed_place_identity() {
    use crate::semantic::model::{CheckedExpression, CheckedSetTarget, CheckedStatement};
    use crate::semantic::places::{PlaceMap, PlaceRoot, UnprovedSeparations, places_overlap};
    let source =
        br#"fn inspect_runs(runs: &Segments<u64>, slot: u64) -> result: u64 writes(runs) contract {
  requires 1_u64 < runs^.len;
  requires slot < runs^[1_u64].len;
} {
  doc "Direct elements and borrowed elements carry one checked storage path.";
  let first_run = &runs^[0_u64];
  if slot >= first_run^.len {
    return 0_u64;
  }
  let direct_first = runs^[0_u64][slot];
  let borrowed_first = first_run^[slot];
  let direct_second = runs^[1_u64][slot];
  set runs^[0_u64][slot] = borrowed_first;
  return direct_second;
}

fn main() -> status: std::process::ExitStatus pure {
  doc "Inspect the helper's checked identities without executing it.";
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("{outcome:?}")
        };
        let function = program
            .data
            .functions
            .iter()
            .find(|f| f.name == "inspect_runs")
            .expect("helper");
        let places = PlaceMap::for_function(function);
        let body = function.body.as_deref().expect("body");
        let elements = body
            .iter()
            .filter_map(|statement| match statement {
                CheckedStatement::Let {
                    value: CheckedExpression::RangeIndex { place, .. },
                    ..
                } => Some(place),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(elements.len(), 3);
        let resolved = elements
            .iter()
            .map(|place| {
                places.resolve(PlaceRoot::Binding(place.root.binding), &place.place_path())[0]
                    .clone()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            resolved[0].clone().term_identity(),
            resolved[1].clone().term_identity()
        );
        assert!(!places_overlap(
            &UnprovedSeparations,
            &resolved[0],
            &resolved[2]
        ));
        let run = &elements[0].root;
        let whole = places.resolve(PlaceRoot::Binding(run.binding), &run.place_path());
        assert!(places_overlap(
            &UnprovedSeparations,
            &resolved[0],
            &whole[0]
        ));
        let target = body
            .iter()
            .find_map(|statement| match statement {
                CheckedStatement::Set {
                    target: CheckedSetTarget::RangeIndex(place),
                    ..
                } => Some(place),
                _ => None,
            })
            .expect("direct set target");
        let written = places.resolve(
            PlaceRoot::Binding(target.root.binding),
            &target.place_path(),
        );
        assert_eq!(
            written[0].clone().term_identity(),
            resolved[1].clone().term_identity()
        );
    });
}

/// Negative conformance verdicts must come from the missing inner bound,
/// not from the old rejection of a run selector as an element base.
#[test]
fn direct_run_elements_report_the_undischarged_inner_bound() {
    for source in [
        include_bytes!(
            "../../../../tests/conformance/cases/op4-neg-segment-place-element-bound.wf"
        )
        .as_slice(),
        include_bytes!(
            "../../../../tests/conformance/cases/op4-neg-paged-page-place-element-bound.wf"
        )
        .as_slice(),
        include_bytes!(
            "../../../../tests/conformance/cases/op4-neg-segment-count-is-not-element-length.wf"
        )
        .as_slice(),
        include_bytes!(
            "../../../../tests/conformance/cases/op4-neg-paged-page-place-offset-written.wf"
        )
        .as_slice(),
    ] {
        assert_rule_kind(source, SemanticRule::Op4, |kind| {
            matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
        });
    }
}

/// The scalar stored by `let` retains the diagnostic origin of this read;
/// the source program is valid, but the canonical store lacks this frame's
/// suffix precision. That limitation must not become an OP-4 rejection.
#[test]
fn a_same_range_field_loss_is_explicit_for_a_deferred_bound() {
    for read_index in [
        "let index = part^[0_u64].f;",
        "let index = part^[0_u64].f;\n    if 1_u64 < rows^.len {\n    }",
    ] {
        let source = same_frame_projection_program(read_index);
        super::assert_unsupported(
            source.as_bytes(),
            crate::UnsupportedSemanticFeature::RangeCallFootprint,
        );
    }
}

/// Two occurrences can intern the same mathematical read while only one
/// comes through the captured range. An unused slice read must not change
/// the root read's normative OP-4 failure into a capability result.
#[test]
fn an_unused_same_range_read_does_not_taint_a_root_bound() {
    let source = same_frame_projection_program(
        "let ignored = part^[0_u64].f;\n    let index = rows^[0_u64].f;",
    );
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { .. })
    });
}

/// Restoring a forgotten sibling relationship is not evidence for a bound
/// that never held. The diagnostic must prove the original failed query.
#[test]
fn a_same_range_write_does_not_hide_a_missing_entry_fact() {
    let source = r#"struct Pair {
  f: u64;
  g: u64;
}

fn set_g(row: &Pair) -> result: unit writes(row.g) {
  set row^.g = 9_u64;
  return unit;
}

fn need_small(part: &[Pair]) -> result: unit pure contract {
  requires forall small(k in 0_u64..part^.len): part^[k].f <= 7_u64;
} {
  return unit;
}

fn probe(rows: &[Pair]) -> result: unit writes(rows) contract {
  requires 1_u64 <= rows^.len;
} {
  let part = &rows^[0_u64..1_u64];
  set_g(row: &part^[0_u64]);
  need_small(part: part);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source.as_bytes(), SemanticRule::Range3, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedRangeFact { .. })
    });
}

/// Only the actual substituted for a requirement contributes its source
/// path. Another actual can intern the same read without participating.
#[test]
fn an_unused_same_range_actual_does_not_taint_a_root_requirement() {
    let source = same_frame_call_program("rows^[0_u64].f", "part^[0_u64].f");
    assert_rule_kind(source.as_bytes(), SemanticRule::Fn8, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedCallRequirement(_))
    });
}

/// Selecting the range-framed actual in the same argument list must still
/// expose the implementation's missing frame precision explicitly.
#[test]
fn a_used_same_range_actual_keeps_its_requirement_provenance() {
    let source = same_frame_call_program("part^[0_u64].f", "rows^[0_u64].f");
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// A different comparison cannot lend its range spelling to the failed
/// root comparison, even when both actuals have the same read atom.
#[test]
fn a_same_range_conjunct_does_not_taint_a_root_conjunct() {
    for conjunction in [
        "band(index_small, unused_small)",
        "band(unused_small, index_small)",
    ] {
        let source = same_frame_call_program("rows^[0_u64].f", "part^[0_u64].f").replace(
            "  requires index < 1_u64;",
            &format!(
                "  define index_small = index < 1_u64;\n  define unused_small = unused <= 7_u64;\n  requires {conjunction};",
            ),
        );
        assert_rule_kind(source.as_bytes(), SemanticRule::Fn8, |kind| {
            matches!(kind, SemanticIssueKind::UndischargedCallRequirement(_))
        });
    }
}

/// Every failed comparison must recover from its own range source. A
/// comparison already proved from its type needs no restored definition.
#[test]
fn same_range_conjuncts_retain_their_independent_requirement_provenance() {
    for (unused, bound) in [
        ("part^[0_u64].f", "7_u64"),
        ("rows^[0_u64].f", "18446744073709551615_u64"),
    ] {
        let source = same_frame_call_program("part^[0_u64].f", unused).replace(
            "  requires index < 1_u64;",
            &format!(
                "  define index_small = index < 1_u64;\n  define unused_small = unused <= {bound};\n  requires band(index_small, unused_small);",
            ),
        );
        super::assert_unsupported(
            source.as_bytes(),
            crate::UnsupportedSemanticFeature::RangeCallFootprint,
        );
    }
}

/// The read that makes the quantified range empty appears only in its
/// endpoint. Restoring its same-frame sibling definition diagnoses a checker
/// limitation even though the conclusion itself contains no read.
#[test]
fn a_same_range_bound_loss_is_explicit_for_a_quantified_requirement() {
    let source = same_frame_requirement_program(
        "forall empty(k in 0_u64..part^[0_u64].f): 1_u64 <= 0_u64",
        "part",
        "",
    );
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// The unchanged f is zero, so this guard admits no tuple. Its read belongs
/// to the failed query independently of the read-free false conclusion.
#[test]
fn a_same_range_guard_loss_is_explicit_for_a_quantified_requirement() {
    let source = same_frame_requirement_program(
        "forall empty(k in 0_u64..1_u64) when 0_u64 < part^[0_u64].f: 1_u64 <= 0_u64",
        "part",
        "",
    );
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// A scalar copy of the same-frame read remains the source of the callee's
/// quantified endpoint. Passing the copied value must not erase that origin.
#[test]
fn a_same_range_scalar_bound_loss_is_explicit_for_a_quantified_requirement() {
    let source =
        same_frame_scalar_requirement_program("forall empty(k in 0_u64..bound): 1_u64 <= 0_u64");
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// The false guard uses a copied scalar actual rather than a place read in
/// the callee's clause. That actual retains its own range-frame provenance.
#[test]
fn a_same_range_scalar_guard_loss_is_explicit_for_a_quantified_requirement() {
    let source = same_frame_scalar_requirement_program(
        "forall empty(k in 0_u64..1_u64) when 0_u64 < bound: 1_u64 <= 0_u64",
    );
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// A locally formed loop clause gets the copied endpoint's provenance from
/// its live binding, without a callee's actual-to-formal substitution.
#[test]
fn a_same_range_scalar_bound_loss_is_explicit_for_a_local_loop_invariant() {
    let source = same_frame_body_program(
        "let bound = part^[0_u64].f;\n    for (\n      j in 0_u64..1_u64,\n      invariant forall empty(q in 0_u64..bound): 1_u64 <= 0_u64\n    ) {\n      return unit;\n    }",
    );
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// RANGE-1 admits the named scalar result as a quantified endpoint. The
/// single unrouted return retains the source of its same-frame read, so an
/// empty postcondition range diagnoses lost precision rather than RANGE-3.
#[test]
fn a_same_range_scalar_return_bound_loss_is_explicit_for_a_postcondition() {
    let source = br#"struct Pair {
  f: u64;
  g: u64;
}

fn set_g(row: &Pair) -> result: unit writes(row.g) {
  set row^.g = 9_u64;
  return unit;
}

fn probe(rows: &[Pair]) -> bound: u64 writes(rows) contract {
  requires forall initial(k in 0_u64..rows^.len): rows^[k].f < 1_u64;
  requires 1_u64 <= rows^.len;
  ensures forall empty(k in 0_u64..bound): 1_u64 <= 0_u64;
} {
  let part = &rows^[0_u64..1_u64];
  for (
    k in 0_u64..1_u64,
    invariant forall framed(q in 0_u64..part^.len): part^[q].f < 1_u64
  ) {
    set_g(row: &part^[0_u64]);
    return part^[0_u64].f;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    super::assert_unsupported(
        source,
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// Two scalar actuals can carry one mathematical atom with distinct source
/// origins. A callee endpoint rooted in the containing run must not acquire
/// the unused actual's more precise range-frame provenance.
#[test]
fn an_unused_same_range_scalar_actual_does_not_taint_a_root_quantified_bound() {
    let source =
        same_frame_scalar_requirement_program("forall empty(k in 0_u64..bound): 1_u64 <= 0_u64")
            .replace("let bound = part^[0_u64].f;", "let bound = rows^[0_u64].f;")
            .replace(
                "need_empty(bound: bound);",
                "need_empty(bound: bound, unused: part^[0_u64].f);",
            )
            .replace(
                "fn need_empty(bound: u64)",
                "fn need_empty(bound: u64, unused: u64)",
            );
    assert_rule_kind(source.as_bytes(), SemanticRule::Range3, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedRangeFact { fact, site, .. }
                if fact == "empty" && *site == "a call"
        )
    });
}

/// The inner f read is one and the run has one element. The outer read at
/// f is therefore undefined, so RANGE-1 asserts no conclusion there.
/// The outer read selects g, which the call writes, so no same-frame sibling
/// definition can restore it. Only the inner f read can prove the empty domain.
#[test]
fn a_same_range_read_domain_loss_is_explicit_for_a_quantified_requirement() {
    let source = same_frame_requirement_program(
        "forall absent(k in 0_u64..1_u64): part^[part^[0_u64].f].g < 0_u64",
        "part",
        "",
    )
    .replace(".f < 1_u64", ".f == 1_u64");
    super::assert_unsupported(
        source.as_bytes(),
        crate::UnsupportedSemanticFeature::RangeCallFootprint,
    );
}

/// A bound over the containing run owes its own root read. An unused
/// same-frame read cannot repair that root's normative range/index barrier,
/// even when the mathematical atom is shared by the two source occurrences.
#[test]
fn an_unused_same_range_read_does_not_taint_a_root_quantified_bound() {
    let source = same_frame_requirement_program(
        "forall empty(k in 0_u64..part^[0_u64].f): 1_u64 <= 0_u64",
        "rows",
        "let ignored = part^[0_u64].f;\n    ",
    );
    assert_rule_kind(source.as_bytes(), SemanticRule::Range3, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedRangeFact { fact, site, .. }
                if fact == "empty" && *site == "a call"
        )
    });
}

/// Unresolved formal index and range captures must not turn an independent
/// false range requirement into an unsupported capability.
#[test]
fn unresolved_formal_writes_keep_an_unrelated_range_failure() {
    for source in [
        include_bytes!(
            "../../../../tests/conformance/cases/range3-neg-unrelated-formal-index-write.wf"
        )
        .as_slice(),
        include_bytes!(
            "../../../../tests/conformance/cases/range3-neg-unrelated-formal-range-write.wf"
        )
        .as_slice(),
    ] {
        assert_rule_kind(source, SemanticRule::Range3, |kind| {
            matches!(
                kind,
                SemanticIssueKind::UndischargedRangeFact { fact, site, .. }
                    if fact == "impossible" && *site == "a call"
            )
        });
    }
}

/// The formal write row names its selector by the formal's own parameter, so
/// the call's argument for it says which elements the call may have written: a
/// later fact over them is lost, and one over the others is kept.
#[test]
fn a_formal_write_row_loses_only_the_elements_its_argument_selects() {
    for source in [
        include_str!(
            "../../../../tests/conformance/cases/range3-neg-unrelated-formal-index-write.wf"
        ),
        include_str!(
            "../../../../tests/conformance/cases/range3-neg-unrelated-formal-range-write.wf"
        ),
    ] {
        let read = source
            .replace(
                "requires forall impossible(k in 0_u64..1_u64): 1_u64 <= 0_u64",
                "requires 1_u64 <= rows^.len;\n  requires forall impossible(k in 0_u64..1_u64): rows^[k] <= 7_u64",
            )
            .replace("rows^.len == 1_u64", "rows^.len == 2_u64")
            .replace("array_filled::<u64, 1>", "array_filled::<u64, 2>")
            .replace("&rows[0_u64..1_u64]", "&rows[0_u64..2_u64]");
        assert_rule_kind(read.as_bytes(), SemanticRule::Range3, |kind| {
            matches!(
                kind,
                SemanticIssueKind::UndischargedRangeFact { fact, site, .. }
                    if fact == "impossible" && *site == "a call"
            )
        });
        let apart = read.replace("lo: 0_u64, hi: 1_u64", "lo: 1_u64, hi: 2_u64");
        assert_ne!(read, apart);
        super::assert_accepts(apart.as_bytes());
    }
}

fn same_frame_requirement_program(requirement: &str, actual: &str, prefix: &str) -> String {
    same_frame_body_program(&format!("{prefix}need_requirement(part: {actual});")).replace(
        "fn probe(",
        &format!(
            "fn need_requirement(part: &[Pair]) -> result: unit pure contract {{\n  requires {requirement};\n}} {{\n  return unit;\n}}\n\nfn probe(",
        ),
    )
}

fn same_frame_scalar_requirement_program(requirement: &str) -> String {
    same_frame_body_program(
        "let bound = part^[0_u64].f;\n    need_empty(bound: bound);",
    )
    .replace(
        "fn probe(",
        &format!(
            "fn need_empty(bound: u64) -> result: unit pure contract {{\n  requires {requirement};\n}} {{\n  return unit;\n}}\n\nfn probe(",
        ),
    )
}

fn same_frame_call_program(index: &str, unused: &str) -> String {
    same_frame_body_program(&format!("check_index(index: {index}, unused: {unused});")).replace(
        "fn probe(",
        r#"fn check_index(index: u64, unused: u64) -> result: unit pure contract {
  requires index < 1_u64;
} {
  return unit;
}

fn probe("#,
    )
}

fn same_frame_projection_program(read_index: &str) -> String {
    same_frame_body_program(&format!(
        "{read_index}\n    let data = array_filled::<u8, 1>(value: 0_u8);\n    let observed = data[index];",
    ))
}

fn same_frame_body_program(body: &str) -> String {
    r#"struct Pair {
  f: u64;
  g: u64;
}

fn set_g(row: &Pair) -> result: unit writes(row.g) {
  set row^.g = 9_u64;
  return unit;
}

fn probe(rows: &[Pair]) -> result: unit writes(rows) contract {
  requires forall initial(k in 0_u64..rows^.len): rows^[k].f < 1_u64;
  requires 1_u64 <= rows^.len;
} {
  let part = &rows^[0_u64..1_u64];
  for (
    k in 0_u64..1_u64,
    invariant forall framed(q in 0_u64..part^.len): part^[q].f < 1_u64
  ) {
    set_g(row: &part^[0_u64]);
    BODY
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#
    .replace("BODY", body)
}
