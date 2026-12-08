//! [PRF-1, DER-1, STATE-3] certificates at corners the other fixtures leave
//! out, each verdict read from the draft's rules: a multiplied step's
//! relation is n * e for e as DER-1 writes the comparison, before the theory
//! step tightens it; two steps repeat only where DER-1 writes them as one
//! comparison; and a product folds to an application on a path to the step,
//! whatever applications follow the step.

use super::verdict;
use crate::semantic::kernel::certificate::Outcome;
use crate::semantic::kernel::certificate::rejection::{Condition, Rejection};

/// `p` and `q` are `n * a` and `n * b`, every corner of each within u64,
/// and `a <= b`; the target `p <= q` follows from `n * (a - b) <= 0` and
/// from nothing the state holds without a step.
fn products(step: &str) -> String {
    format!(
        "fn inner(a: u64, b: u64, n: u64) -> r: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires b <= 1000_u64;\n  requires a <= b;\n}} {{\n  let q = n * b;\n  let p = n * a;\n  invariant fits: p <= q {{\n    {step}\n  }}\n  return p;\n}}\n"
    )
}

/// [PRF-1, DER-1] `use n times (a + a <= b + b + 1_u64);` relates n * e
/// for e = 2a - 2b - 1 as DER-1 writes it: `2p - 2q - n <= 0`, whose
/// coefficients have no common divisor, so the theory step tightens nothing
/// and `p - q >= 1` stays consistent with it for any n from 2 to 1000. The
/// target is not derived with the step, and the local invariant rejects
/// [REL-6]. Scaling the comparison after it is divided by 2 and its bound
/// rounded, `a - b <= 0`, would give `p - q <= 0`, a relation the step does
/// not state. Written as `(a <= b)`, the step does state it, and the
/// certificate holds.
#[test]
fn a_multiplied_step_scales_the_comparison_as_written() {
    assert_eq!(verdict(&products("use n times (a <= b);")), Outcome::Holds);
    let outcome = verdict(&products("use n times (a + a <= b + b + 1_u64);"));
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "n * (2a - 2b - 1) <= 0 does not give p <= q: {outcome:?}"
    );
}

/// [PRF-1, DER-1] DER-1 writes `a <= b` as `a - b <= 0` and `a + a <= b + b`
/// as `a + a - b - b <= 0`, two comparisons, so the certificate has no
/// repeated step. Both steps are derived from the requirement, and `a <= c`
/// is not derived with them: the target is not derived, which the local
/// invariant rejects [REL-6], never a repeat [PRF-1].
#[test]
fn steps_repeat_only_as_der_1_writes_them() {
    let items = "fn inner(a: u64, b: u64, c: u64) -> r: u64 pure contract {\n  requires a <= b;\n} {\n  invariant fits: a <= c {\n    use (a <= b);\n    use (a + a <= b + b);\n  }\n  return a;\n}\n";
    let outcome = verdict(items);
    if let Outcome::Rejected(Rejection::Prf1(payload)) = &outcome {
        assert!(
            !matches!(payload.condition, Condition::Repeated { .. }),
            "two comparisons DER-1 writes apart are no repeat: {outcome:?}"
        );
    }
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "{outcome:?}");
}

/// [PRF-1, STATE-3] a product folds to the result of an application of the
/// exact multiplication on every path to the step: `base = n * p` before
/// the invariant. The application `p * n` after it lies on no path to the
/// step, and STATE-3 makes it no value of `base`'s, its operands being in
/// the other order; it changes nothing of the fold, and the certificate
/// holds as it does without it (F1).
#[test]
fn an_application_after_the_step_leaves_the_fold_alone() {
    let items = "fn inner(p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n} {\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base + j < span {\n    use n times (p < k);\n    use (j < n);\n  }\n  let again = p * n;\n  return again;\n}\n";
    assert_eq!(verdict(items), Outcome::Holds);
}
