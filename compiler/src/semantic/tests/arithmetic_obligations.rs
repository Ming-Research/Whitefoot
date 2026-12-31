//! Static integer-domain obligations for exact `+`, `-`, and `*` operations
//! [OP-17, DER-1]. Every exact site must establish its canonical `.defined`
//! predicate. A proof discharges the obligation without adding an effect; an
//! unproved or refuted obligation rejects under OP-17. Total suffixed modes do
//! not carry this obligation.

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

/// A verified callable-boundary requirement enters the body as an ordinary S4
/// fact and discharges both conjuncts of the exact addition.
#[test]
fn a_verified_requirement_discharges_the_literal_site() {
    let source = br#"fn bump(x: u64) -> result: u64 pure contract {
  requires x < 1000_u64;
} {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// R1 bridges the ordinary true-edge difference fact `right <= left` into
/// the affine domain goal for two nonconstant subtraction operands.
#[test]
fn a_guarded_two_value_subtraction_uses_the_l0_affine_bridge() {
    let source = br#"fn distance(left: u64, right: u64) -> result: u64 pure {
  let ordered = right <= left;
  if ordered {
    let difference = left - right;
    return difference;
  } else {
    return 0_u64;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    let unguarded = br#"fn distance(left: u64, right: u64) -> result: u64 pure {
  let difference = left - right;
  return difference;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(unguarded, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the unguarded subtraction must remain unproved: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UnprovedObligation {
                disposition: crate::DerivedDisposition::Unproved,
                ..
            }
        ));
    });
}

/// The loop-counter shape from the recorded measurements: the counted
/// binder's `binder < upper_capture` body fact plus the capture's implicit
/// type bound discharge `i + 1_u64` by the same transitive closure the
/// index obligation uses.
#[test]
fn the_counted_binder_increment_discharges_by_transitive_closure() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let n = 10_u64;
  for @steps (i in 0_u64..n) {
    let next = i + 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// An operand nothing bounds leaves the binding conjunct underivable: the
/// program rejects citing OP-17 at the `infix` node with the exact folded
/// residual. Exact arithmetic contributes no runtime effect, so `pure` is the
/// correct row for this body.
#[test]
fn an_unbounded_literal_site_rejects_citing_op2_with_the_folded_residual() {
    let source = br#"fn bump(x: u64) -> result: u64 pure {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an unbounded literal site must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "x +defined 1_u64",
            DerivedDisposition::Unproved,
            "add `requires x +defined 1_u64;` to the function",
        );
        let SemanticLocation::SourceNode(_, coordinate) = issue.location();
        let start = usize::try_from(coordinate.start().value()).expect("offset fits");
        let end = usize::try_from(coordinate.end().value()).expect("offset fits");
        assert_eq!(
            std::str::from_utf8(&source[start..end]).expect("cited bytes are text"),
            "x + 1_u64",
            "the rejection lands on the infix node",
        );
    });
}

/// The taken edge of a written comparison is an ordinary S1 fact, so the
/// exact operation is accepted only in the branch where its domain holds.
#[test]
fn a_dominating_branch_discharges_the_site() {
    let source = br#"fn bump(x: u64) -> result: u64 pure {
  if x <= 100_u64 {
    let y = x + 1_u64;
    return y;
  } else {
    return 0_u64;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// `.wrap` is total: no exact-domain obligation attaches, the operation stays
/// pure, and the checked program keeps its wrap identity.
#[test]
fn a_wrap_site_attaches_no_obligation() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 6_u64;
  let y = x +wrap 1_u64;
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(
        operation_flags(source, "main").is_empty(),
        "no domain is owed by a wrapping sum"
    );
}

/// Two local operands retain their exact affine values, so a fixed in-range
/// sum discharges without a written goal. Unbounded parameters retain no such
/// upper interval and still require proof at the exact site.
#[test]
fn exact_local_values_discharge_a_two_variable_sum_but_parameters_remain_bounded() {
    let exact_locals = br#"fn main() -> status: std::process::ExitStatus pure {
  let a = 6_u64;
  let b = 7_u64;
  let c = a + b;
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(exact_locals);

    let unbounded_parameters = br#"fn add(a: u64, b: u64) -> result: u64 pure {
  let result = a + b;
  return result;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(unbounded_parameters, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("unbounded parameter intervals cannot prove the sum: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
    });
}

/// Two constant operands make the obligation ground: an in-range result
/// discharges, while an inevitable overflow is a compile-time rejection.
#[test]
fn a_ground_obligation_discharges_in_range_and_rejects_on_inevitable_overflow() {
    let in_range = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 254_u8 + 1_u8;
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(in_range);
    let overflowing = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 255_u8 + 1_u8;
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(overflowing, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an inevitable constant overflow must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "255_u8 +defined 1_u8",
            DerivedDisposition::Refuted,
            "so that `255_u8 +defined 1_u8` holds there",
        );
    });
}

/// A subscripted class operand is outside STATE-1's term vocabulary: the
/// relation is underivable, never ill-formed, and the rejection renders the
/// subscripted operand exactly — the one-`let` rebinding fallback then
/// makes the operand a term, mirroring the subscript-offset fallback.
#[test]
fn a_constant_element_is_a_value_an_obligation_reads() {
    let source = br#"const a: Array<u8, 2> =[7_u8, 7_u8];

fn main() -> status: std::process::ExitStatus pure {
  let y = a[0_u64] + 1_u8;
  return std::process::exit_status(code: 0_u8);
}
"#;
    super::assert_accepts(source);
}

/// [TYPE-9] a `Box`'s content is its field `inner`, reached and rendered by
/// that ordinary field step. The indexed operand remains no term.
#[test]
fn a_boxed_element_keeps_the_value_its_fill_gave() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 2>(value: 7_u8);
  let boxed = box_new::<Array<u8, 2>>(value: values);
  let result = boxed.inner[0_u64] + 1_u8;
  return std::process::exit_status(code: 0_u8);
}
"#;
    super::assert_accepts(source);
}

/// [REF-1] "A reference variable denotes the reference, and the storage it
/// names is reached only through `^` [TYPE-7]: every place expression,
/// subscript, field selection, payload step, and measure read that goes
/// through a reference variable `p` is written under that step -- `p^`,
/// `p^.field`, `part^[i]`, `part^.len`, and
/// `p^.Some.value`." The residual therefore spells the indexed operand
/// under its `^` step, which is what the writer wrote and the only
/// spelling the writer can write. Resolving that step away is what [OWN-7]
/// does to decide overlap, not what a diagnostic prints. The operand is still
/// no term, which is what the rejection states.
#[test]
fn a_reference_parameter_index_renders_under_its_deref_step() {
    let source = br#"fn increment(values: &Array<u8, 2>) -> result: u8 reads(values) {
  return values^[0_u64] + 1_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the indexed operand remains no term: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "values^[0_u64] +defined 1_u8",
            DerivedDisposition::Unproved,
            "add `requires values^[0_u64] +defined 1_u8;` to the function",
        );
    });
}

/// Rule precedence is stable on the default semantic path: a declared effect
/// entry the body does not exhibit rejects under EFF-2 before an unproved
/// exact-site obligation, while the matching `pure` row reaches OP-17.
///
/// v0.59 wrote that unexhibited entry as `allocates(heap)`. There is no
/// allocation category in v0.60: allocation and release carry no effect entry
/// at all [EFF-1, STOR-8], so the unexhibited entry is an ordinary
/// `writes(cell)` of a reference parameter the body never writes.
#[test]
fn effect_mismatch_precedes_static_integer_domain_rejection() {
    let extra_effect_row = br#"fn bump(cell: &u64, x: u64) -> result: u64 writes(cell) {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(extra_effect_row, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an exact site does not exhibit the declared write: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Eff2);
        assert!(
            matches!(issue.kind(), SemanticIssueKind::EffectMismatch { .. }),
            "expected EffectMismatch, got {:?}",
            issue.kind()
        );
    });
    let pure_row = br#"fn bump(x: u64) -> result: u64 pure {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(pure_row, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the unbounded class site must reject on OP-17: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
        assert_integer_domain(
            issue.kind(),
            "x +defined 1_u64",
            DerivedDisposition::Unproved,
            "add `requires x +defined 1_u64;` to the function",
        );
    });
    let ground = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 255_u8 + 1_u8;
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(ground, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("an inevitable constant overflow must reject: {outcome:?}");
        };
        assert_eq!(
            issue.rule(),
            SemanticRule::Op17,
            "there is no accepted always-trapping bare spelling",
        );
    });
}

#[test]
fn a_defined_guard_reuses_the_complete_identity_of_an_exact_let_operand() {
    let source = br#"fn combine(start: u64, parent: u64) -> result: u64 pure contract {
  requires parent <= 9223372036854775807_u64;
} {
  let doubled = parent * 2_u64;
  let addition_defined = start +defined doubled;
  if addition_defined {
    let result = start + doubled;
    return result;
  } else {
    return 0_u64;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [OP-17, DER-1, REL-3, DIAG-1] A body operand nothing bounds leaves its own
/// `.defined` obligation underivable, and DER-1 then forms the binding it
/// initializes as a fresh full-range atom. That demoted value is what breaks
/// the enclosing header invariant at the backedge, so two obligations fail for
/// one cause.
///
/// DIAG-1 admits exactly one rule and one location, and the one reported is
/// the cause rather than its consequence: every judgment is ordered where the
/// checker decides it, and REL-3's backedge judgment is decided only after the
/// entire loop body has been walked.
#[test]
fn a_body_domain_failure_precedes_the_backedge_it_breaks() {
    let source = br#"fn accumulate(step: u32) -> total: u32 pure {
  let sum = 0_u32;
  for (
    i in 0_u64..4_u64,
    invariant carried: sum <= 255_u32
  ) {
    let doubled = step + step;
    set sum = doubled;
  }
  return sum;
}

fn main() -> status: std::process::ExitStatus pure {
  let total = accumulate(step: 1_u32);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the unbounded body addition must reject: {outcome:?}");
        };
        assert_eq!(
            issue.rule(),
            SemanticRule::Op17,
            "the body obligation that demoted the value is the reported rejection",
        );
        assert_integer_domain(
            issue.kind(),
            "step +defined step",
            DerivedDisposition::Unproved,
            "add `requires step +defined step;` to the function",
        );
        let SemanticLocation::SourceNode(_, coordinate) = issue.location();
        let start = usize::try_from(coordinate.start().value()).expect("offset fits");
        let end = usize::try_from(coordinate.end().value()).expect("offset fits");
        assert_eq!(
            std::str::from_utf8(&source[start..end]).expect("cited bytes are text"),
            "step + step",
            "the rejection lands on the body infix node, not on the loop header",
        );
    });
}

#[test]
fn a_call_bridge_domain_retains_one_exact_goal_and_ordered_component_parents() {
    let source = include_bytes!(
        "../../../../tests/conformance/cases/msr4-pos-integer-domain-call-bridge.wf"
    );
    assert_accepts(source);
}
