//! Static integer-domain obligations for exact `/` and `%` operations [OP-17,
//! DER-1]. Every exact site must establish its complete typed `.defined`
//! predicate, including nonzero-divisor and signed `MIN / -1` safety. A proof
//! discharges the obligation without adding an effect; an unproved or refuted
//! obligation rejects under OP-17.

use crate::semantic::DerivedDisposition;
use crate::{SemanticIssueKind, SemanticLocation, SemanticOutcome, SemanticRule};

use super::assert_accepts;
use super::judged::operation_flags;
use super::with_semantics;

/// [OP-17] one rejection's residual and disposition, and the fragment of its
/// repair that shows which routes the goal's disposition and terms selected
/// [DIAG-1]. The complete sentences are pinned with repaired programs in
/// `driver::pinned_repairs`.
fn assert_integer_domain(
    kind: &SemanticIssueKind,
    expected_residual: &str,
    expected_disposition: DerivedDisposition,
    route: &str,
) {
    let SemanticIssueKind::UnprovedObligation {
        obligation: residual,
        disposition,
        mechanical_fix,
    } = kind
    else {
        panic!("expected an OP-17 domain rejection, got {kind:?}");
    };
    assert_eq!(
        (residual.as_str(), *disposition),
        (expected_residual, expected_disposition)
    );
    assert!(mechanical_fix.contains(route), "{mechanical_fix}");
}

/// A positive-divisor requirement enters the body through S4 and discharges
/// the zero-divisor conjunct of an unsigned exact site.
#[test]
fn a_positive_requirement_discharges_an_unsigned_site() {
    let source = br#"fn ratio(n: u64, divisor: u64) -> result: u64 pure contract {
  requires divisor > 0_u64;
} {
  let q = n / divisor;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "ratio"), [true]);
}

/// A dominating branch spells the divisor's canonical disequality and
/// discharges the exact operation only on the taken edge.
#[test]
fn a_canonical_branch_discharges_the_site() {
    let source = br#"fn ratio(n: u64, divisor: u64) -> result: u64 pure {
  if divisor != 0_u64 {
    let q = n / divisor;
    return q;
  } else {
    return 0_u64;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "ratio"), [true]);
}

/// A divisor nothing bounds leaves the zero-divisor conjunct underivable:
/// the program rejects citing OP-17 at the `infix` node with the exact
/// residual `d != 0`. Exact division contributes no runtime effect, so the
/// `pure` row is correct for this body.
#[test]
fn an_unconstrained_divisor_rejects_citing_op2_with_the_exact_residual() {
    let source = br#"fn ratio(n: u64, d: u64) -> result: u64 pure {
  let q = n / d;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an unconstrained divisor must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "n /defined d",
            DerivedDisposition::Unproved,
            "add `requires n /defined d;` to the function",
        );
        let SemanticLocation::SourceNode(_, coordinate) = issue.location();
        let start = usize::try_from(coordinate.start().value()).expect("offset fits");
        let end = usize::try_from(coordinate.end().value()).expect("offset fits");
        assert_eq!(
            std::str::from_utf8(&source[start..end]).expect("cited bytes are text"),
            "n / d",
            "the rejection lands on the infix node",
        );
    });
}

/// The remainder row carries the identical obligation: both `/` and `%`
/// fail on exactly the same two inputs, so one class and one pair of
/// conjuncts serve both.
#[test]
fn the_remainder_row_carries_the_same_obligation() {
    let source = br#"fn residue(n: u64, d: u64) -> result: u64 pure {
  let r = n % d;
  return r;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an unconstrained remainder divisor must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "n %defined d",
            DerivedDisposition::Unproved,
            "add `requires n %defined d;` to the function",
        );
    });
}

/// A nonzero constant divisor makes the zero-divisor conjunct ground true
/// and, over a signed type, decides the `-1` half of the exceptional pair, so
/// the site discharges with no fact source.
#[test]
fn a_nonzero_constant_divisor_discharges_with_no_fact_source() {
    let source = br#"fn halve(n: i32) -> result: i32 pure {
  let q = n / 2_i32;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "halve"), [true]);
}

/// A constant zero divisor instantiates a ground false zero-divisor
/// conjunct and is therefore rejected at every non-contradictory point.
#[test]
fn a_constant_zero_divisor_is_rejected_everywhere() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 10_i32;
  let q = x / 0_i32;
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("a constant zero divisor must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "x /defined 0_i32",
            DerivedDisposition::Refuted,
            "so that `x /defined 0_i32` holds there",
        );
    });
}

/// The one expressible signed-overflow shape: a constant `-1` divisor
/// reduces the disjunction to `dividend != iK::MIN`, one disequality the
/// fragment states. Nothing bounds the dividend, so conjunct one is the
/// rejection.
#[test]
fn a_minus_one_divisor_demands_the_dividend_disequality() {
    let source = br#"fn negate(n: i32) -> result: i32 pure {
  let q = n / -1_i32;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an unconstrained dividend over -1 must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "n /defined -1_i32",
            DerivedDisposition::Unproved,
            "add `requires n /defined -1_i32;` to the function",
        );
    });
}

/// The same site with a verified entry requirement that bounds the dividend
/// away from the type minimum discharges both conjuncts.
#[test]
fn a_bounded_dividend_over_minus_one_discharges() {
    let source = br#"fn negate(n: i32) -> result: i32 pure contract {
  requires n > -100_i32;
} {
  let q = n / -1_i32;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "negate"), [true]);
}

/// `/checked` is total: no exact-domain obligation attaches, the row stays a
/// `Result`-returning operation, and a zero divisor remains a recoverable
/// value rather than a source rejection.
#[test]
fn a_checked_division_attaches_no_obligation() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let n = 10_i64;
  let d = 0_i64;
  match n /checked d {
    Ok(value: v) => {
      return std::process::exit_status(code: 0_u8);
    }
    Err(error: e) => {
      return std::process::exit_status(code: 0_u8);
    }
  }
}
"#;
    assert!(
        operation_flags(source, "main").is_empty(),
        "no obligation attaches to a checked site"
    );
}

/// On the default checker, a declared effect entry the body does not exhibit
/// is judged under EFF-2 before the undischarged exact-division obligation is
/// reported. v0.59 wrote that entry `allocates(heap)`; v0.60 has no allocation
/// category [EFF-1, STOR-8], so it is an ordinary unexhibited `writes`.
#[test]
fn effect_mismatch_precedes_static_division_rejection() {
    let source = br#"fn ratio(cell: &u64, n: u64, d: u64) -> result: u64 writes(cell) {
  let q = n / d;
  let r = n % d;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("exact division does not exhibit the declared write: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Eff2);
    });
}

/// The default checker reaches the same ground-false zero-divisor conjunct as
/// the obligation-focused test entry.
#[test]
fn the_default_checker_rejects_a_constant_zero_divisor() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 10_i32;
  let q = x / 0_i32;
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the default path rejects a constant zero divisor: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "x /defined 0_i32",
            DerivedDisposition::Refuted,
            "so that `x /defined 0_i32` holds there",
        );
    });
}

#[test]
fn unsigned_literal_division_publishes_the_quotient_bound() {
    let source = br#"fn half_floor(count: u64) -> result: u64 pure contract {
  ensures result <= count;
} {
  let quotient = count / 2_u64;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn runtime_division_publishes_its_quotient_bound_without_a_later_product() {
    for transfer in [
        "let quotient = count / divisor;",
        "let quotient = 0_u64;\n  set quotient = count / divisor;",
    ] {
        let source = format!(
            "fn quotient_bound(count: u64, divisor: u64) -> result: u64 pure contract {{
  requires 1_u64 <= divisor;
  ensures result <= count;
}} {{
  {transfer}
  return quotient;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        assert_accepts(source.as_bytes());
    }
}

#[test]
fn unsigned_literal_division_publishes_the_scaled_quotient_image() {
    let source = br#"fn doubled_floor(count: u64) -> result: u64 pure contract {
  ensures result <= count;
} {
  let quotient = count / 2_u64;
  let doubled = quotient * 2_u64;
  return doubled;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// The scaled quotient image proves the doubled midpoint relation `2*mid + 1 <= 2*hi`
/// automatically, and halving that fact over the integers proves the bound, so the midpoint
/// subscript needs no written certificate.
#[test]
fn the_scaled_quotient_image_halves_into_an_automatic_midpoint_bound() {
    let source = br#"fn probe(table: &[u8], lo: u64, hi: u64) -> found: u8 reads(table) contract {
  define spare = table^.len;
  requires lo < hi;
  requires hi <= spare;
} {
  let span = hi - lo;
  let half = span / 2_u64;
  let mid = lo + half;
  invariant inside: 2_u64 * mid + 1_u64 <= 2_u64 * hi;
  let byte = table^[mid];
  return byte;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn signed_literal_division_does_not_publish_unsigned_ordering_images() {
    let source = br#"fn signed_half(value: i32) -> result: i32 pure contract {
  ensures result <= value;
} {
  let quotient = value / 2_i32;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("signed truncation does not imply quotient <= dividend: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Rel6);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UndischargedRelation {
                place: crate::RelationPlace::Postcondition,
                ..
            }
        ));
    });
}

#[test]
fn unsigned_zero_literal_still_fails_the_division_domain() {
    let source = br#"fn invalid_divisor(value: u64) -> result: u64 pure {
  let quotient = value / 0_u64;
  return quotient;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("zero remains outside the exact unsigned division domain: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        let SemanticIssueKind::UnprovedObligation {
            obligation,
            disposition,
            ..
        } = issue.kind()
        else {
            panic!("{issue:?}");
        };
        assert_eq!(
            (obligation.as_str(), *disposition),
            ("value /defined 0_u64", DerivedDisposition::Unproved)
        );
    });
}

#[test]
fn replacing_the_dividend_does_not_retarget_the_old_division_image() {
    let source = br#"fn replace_dividend(count: u64, replacement: u64) -> result: u64 pure {
  let quotient = count / 2_u64;
  set count = replacement;
  let doubled = quotient * 2_u64;
  let difference = count - doubled;
  return difference;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the old dividend value must not constrain its replacement: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        let SemanticLocation::SourceNode(_, coordinate) = issue.location();
        let start = usize::try_from(coordinate.start().value()).expect("offset fits");
        let end = usize::try_from(coordinate.end().value()).expect("offset fits");
        assert_eq!(&source[start..end], b"count - doubled");
    });
}

/// [OP-17]'s mechanical fixes are writable at a signed type. A verified
/// requirement establishes the complete body fact through S4, while a branch
/// establishes the original divisor's disequality on its taken edge.
#[test]
fn the_signed_zero_divisor_conjunct_is_discharged_by_its_own_mechanical_fix() {
    let required = br#"fn ratio(divisor: i32) -> result: i32 pure contract {
  requires divisor != 0_i32;
} {
  let q = 100_i32 / divisor;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(required, "ratio"), [true]);
    let branched = br#"fn ratio(d: i32) -> result: i32 pure {
  if d != 0_i32 {
    let q = 100_i32 / d;
    return q;
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(branched, "ratio"), [true]);
    let unproved = br#"fn ratio(d: i32) -> result: i32 pure {
  let q = 100_i32 / d;
  return q;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(unproved, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("without either route the conjunct must stay undischarged: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "100_i32 /defined d",
            DerivedDisposition::Unproved,
            "add `requires 100_i32 /defined d;` to the function",
        );
    });
}

#[test]
fn active_invariants_prove_signed_division_and_remainder_domains() {
    let source = br#"fn exact_pairs(dividend_start: i32, divisor_start: i32, limit: u64) -> result: unit pure contract {
  requires -10_i32 <= dividend_start;
  requires dividend_start <= 100_i32;
  requires 1_i32 <= divisor_start;
  requires divisor_start <= 100_i32;
  requires limit <= 10_u64;
} {
  let dividend = dividend_start;
  let divisor = divisor_start;
  for @items (
    i in 0_u64..limit,
    invariant dividend_lower: -10_i32 <= dividend,
    invariant dividend_progress: dividend <= dividend_start + i,
    invariant divisor_positive: 1_i32 <= divisor,
    invariant divisor_progress: divisor <= divisor_start + i
  ) {
    let quotient_positive = -2147483648_i32 / divisor;
    let remainder_positive = -2147483648_i32 % divisor;
    let quotient_negative_one = dividend / -1_i32;
    let remainder_negative_one = dividend % -1_i32;
    set dividend = dividend + 1_i32;
    set divisor = divisor + 1_i32;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn a_fixed_run_indexed_defined_guard_discharges_the_same_structural_exact_operation() {
    // A `Slots<u8, 1>` window is the v0.60 spelling of the run this case used
    // to write `FixedVector<u8, 1>`. A window's length is a descriptor word
    // rather than a fact of its type [WIN-1], so the subscript's [OP-4] domain
    // is stated as a requirement; the subject, one canonical index goal reused
    // by the `+defined` guard and the exact addition, is unchanged, and the
    // goal row is still `RunIndex`. An `own` parameter carries no effect entry
    // [EFF-1], so the row is `pure` where it declared a read.
    let source = br#"fn increment(values: Slots<u8, 1>) -> result: u8 pure contract {
  requires values.len >= 1_u64;
} {
  if values[0_u64] +defined 1_u8 {
    let result = values[0_u64] + 1_u8;
    return result;
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let filled = array_filled::<u8, 1>(value: 0_u8);
  let values = slots_from_array::<u8, 1>(values: filled);
  let result = increment(values: move values);
  return std::process::exit_status(code: result);
}
"#;
    assert_accepts(source);
}

#[test]
fn writing_the_indexed_collection_invalidates_its_old_defined_fact() {
    let source = br#"fn increment_after_write(values: Slots<u8, 1>) -> result: u8 pure contract {
  requires values.len >= 1_u64;
} {
  if values[0_u64] +defined 1_u8 {
    set values[0_u64] = 255_u8;
    let result = values[0_u64] + 1_u8;
    return result;
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let filled = array_filled::<u8, 1>(value: 0_u8);
  let values = slots_from_array::<u8, 1>(values: filled);
  let result = increment_after_write(values: move values);
  return std::process::exit_status(code: result);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("a collection write must kill the old indexed goal: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UnprovedObligation {
                disposition: crate::DerivedDisposition::Refuted,
                ..
            }
        ));
    });
}

#[test]
fn a_referenced_run_indexed_defined_guard_discharges_the_same_structural_exact_operation() {
    // The run reached through a reference parameter replaces the retiring
    // store-resident `&Vector<'heap, u8>`. A constant `Array` takes the
    // `ArrayIndex` row where the window above takes `RunIndex` [MSR-1], so
    // the two cases still pin two distinct index rows.
    let source = br#"fn increment(values: &Array<u8, 2>) -> result: u8 reads(values) {
  let spare = values^.len;
  if values^[0_u64] +defined 1_u8 {
    let result = values^[0_u64] + 1_u8;
    return result;
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn a_range_reference_indexed_defined_guard_discharges_the_same_structural_exact_operation() {
    // The [REF-4] range reference `&[T]` replaces the retiring `Slice<T>`
    // view: the parameter kind is a reference kind and not a type, its one
    // measure is `len`, and its element is reached through `^` [REF-1].
    // Its measured kind is `Range`, which is the third index row this file
    // pins beside the constant window and the constant array.
    let source = br#"fn increment(values: &[u8]) -> result: u8 reads(values) {
  let spare = values^.len;
  if 0_u64 < spare {
    if values^[0_u64] +defined 1_u8 {
      let result = values^[0_u64] + 1_u8;
      return result;
    } else {
      return 0_u8;
    }
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn different_index_offsets_do_not_share_a_defined_fact() {
    let source = br#"fn increment_other(values: Array<u8, 2>) -> result: u8 pure {
  if values[0_u64] +defined 1_u8 {
    let result = values[1_u64] + 1_u8;
    return result;
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("different index identities must not share a defined fact: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UnprovedObligation {
                disposition: crate::DerivedDisposition::Unproved,
                obligation: residual,
                ..
            } if residual == "values[1_u64] +defined 1_u8"
        ));
    });
}

#[test]
fn writing_the_index_binding_invalidates_its_old_indexed_defined_fact() {
    let source = br#"fn increment_after_index_write(values: Array<u8, 2>) -> result: u8 pure {
  let offset = 1_u64;
  if values[offset] +defined 1_u8 {
    set offset = 0_u64;
    let result = values[offset] + 1_u8;
    return result;
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an index write must kill the old indexed goal: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UnprovedObligation {
                disposition: crate::DerivedDisposition::Unproved,
                obligation: residual,
                ..
            } if residual == "values[offset] +defined 1_u8"
        ));
    });
}

#[test]
fn runtime_unsigned_division_retains_the_checked_product_bound_in_either_order() {
    for product in ["quotient * divisor", "divisor * quotient"] {
        let source = format!(
            r#"fn covered(count: u64, divisor: u64) -> result: u64 pure contract {{
  requires count <= 16777216_u64;
  requires 1_u64 <= divisor;
  requires divisor <= 65536_u64;
  ensures result <= count;
}} {{
  let quotient = count / divisor;
  let product = {product};
  return product;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        assert_accepts(source.as_bytes());
    }
}

#[test]
fn captured_runtime_division_values_survive_only_in_their_unchanged_aliases() {
    let source = br#"fn covered(count: u64, divisor: u64) -> result: u64 pure contract {
  requires count <= 4096_u64;
  requires 1_u64 <= divisor;
  requires divisor <= 64_u64;
} {
  let quotient = count / divisor;
  let old_count = count;
  let old_divisor = divisor;
  let old_quotient = quotient;
  set count = 0_u64;
  set divisor = 1_u64;
  set quotient = 4096_u64;
  let product = old_divisor * old_quotient;
  invariant covered_input: product <= old_count;
  return product;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// The range fact has no fixed divisor until its read is instantiated at 0.
/// Even with that same selecting read, admitting zero must leave x unrestricted.
#[test]
fn domain_fact_at_selected_element() {
    for (bound, proves) in [("== 2_u64", true), ("== 0_u64", false), ("<= 2_u64", false)] {
        let program = format!(
            r#"fn need(x: u64) -> result: unit pure contract {{
  requires x <= 4_u64;
}} {{
  return unit;
}}

fn pass(v: &[u64], x: u64) -> result: unit pure contract {{
  requires v^.len == 1_u64;
  requires v^[0_u64] {bound};
  requires forall fits(k in 0_u64..v^.len): bor(bnot(5_u64 %defined v^[k]), x <= 4_u64);
}} {{
  let done = need(x: x);
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        let check = |program: &str, proves: bool| {
            if proves {
                assert_accepts(program.as_bytes());
            } else {
                with_semantics(program.as_bytes(), |outcome| {
                    let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
                        panic!("expected an unproved requirement for {bound}, got {outcome:?}");
                    };
                    assert_eq!(issue.rule(), SemanticRule::Rel6);
                    assert!(
                        matches!(issue.kind(), SemanticIssueKind::UndischargedRelation {
                            place: crate::RelationPlace::Requirement, instance, ..
                        } if instance == "x <= 4_u64")
                    );
                });
            }
        };
        check(&program, proves);
        // Both guard polarities require a produced Bool. At zero only the
        // negated guard fires. An interval containing both fixes neither.
        for (guard, active) in [
            ("5_u64 %defined v^[k]", proves),
            ("bnot(5_u64 %defined v^[k])", bound == "== 0_u64"),
        ] {
            let guarded = program.replace(
                ": bor(bnot(5_u64 %defined v^[k]), x <= 4_u64);",
                &format!(" when {guard}: x <= 4_u64;"),
            );
            check(&guarded, active);
        }
    }
}

/// [OP-17, OP-18] Each trial fixes y, but the state before trials does
/// not. The negative domain atom in a fact therefore stays symbolic.
#[test]
fn trial_divisors_cannot_fold_a_domain_fact() {
    let source = r#"fn need(x: u64) -> result: unit pure contract {
  requires x <= 4_u64;
} {
  return unit;
}

fn probe(x: u64, y: u64) -> result: unit pure contract {
  requires bor(y == 2_u64, y == 3_u64);
  requires bor(bnot(5_u64 /defined y), x <= 4_u64);
} {
  need(x: x);
  return unit;
}
"#;
    let issue = super::undischarged(source.as_bytes());
    assert_eq!(issue.place, crate::RelationPlace::Requirement);
    assert_eq!(issue.instance, "x <= 4_u64");
    assert_eq!(issue.disposition, DerivedDisposition::Unproved);
    for choice in ["y == 2_u64", "y == 3_u64"] {
        let fixed = source.replace("bor(y == 2_u64, y == 3_u64)", choice);
        assert_accepts(fixed.as_bytes());
    }
}
