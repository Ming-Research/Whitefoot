//! [PRF-1, DER-1, STATE-3] certificates at corners the other fixtures leave out, each verdict read
//! from the specification's rules: a multiplied step's relation is n * e for e as DER-1 writes the
//! comparison, before the theory step tightens it; two steps repeat only where DER-1 writes them as
//! one comparison; and a product folds to an application on a path to the step, whatever
//! applications follow the step.

use super::{fixture, named_step, prf1, verdict};
use crate::semantic::kernel::certificate::rejection::{Condition, Disposition, Rejection};
use crate::semantic::kernel::certificate::{Outcome, Premise, Step};
use crate::semantic::kernel::derive::Outcome as Derived;
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::relation::{CompareOp, Formed, Written, WrittenComparison};

/// [PRF-1, DER-1] Substituting 0 leaves x - 10 and 2x - 20.
/// Only the theory step divides by the common factor. In contrast,
/// x < 11 already states x - 10 <= 0 before the theory step.
#[test]
fn range_steps_repeat_before_integer_tightening() {
    let items = "fn inner(a: &Array<u64, 1>) -> r: u64 reads(a) contract {
  requires forall low(k in 0_u64..1_u64): a^[k] <= 10_u64;
  requires forall also(k in 0_u64..1_u64): a^[k] + a^[k] <= 20_u64;
} {
  let x = a^[0_u64];
  invariant bounded: x <= 10_u64 {
    use low(0_u64);
    use also(0_u64);
  }
  return x;
}
";
    let same = items.replace("a^[k] + a^[k] <= 20_u64", "a^[k] < 11_u64");
    assert_eq!(
        prf1(&verdict(&same)).condition,
        Condition::Repeated {
            earlier: "use low(0_u64);".to_owned(),
        }
    );
    assert_eq!(verdict(items), Outcome::Holds);
}

/// [PRF-1, DER-1] The conclusions match, but the guards have
/// different coefficients. Neither instance bounds x when x is 11.
#[test]
fn range_step_repetition_retains_the_guard_coefficients() {
    let items = "fn inner(a: &Array<u64, 1>) -> r: u64 reads(a) contract {
  requires forall low(k in 0_u64..1_u64) when a^[k] <= 10_u64: a^[k] <= 9_u64;
  requires forall also(k in 0_u64..1_u64) when a^[k] + a^[k] <= 20_u64: a^[k] <= 9_u64;
} {
  let x = a^[0_u64];
  invariant bounded: x <= 9_u64 {
    use low(0_u64);
    use also(0_u64);
  }
  return x;
}
";
    let outcome = verdict(items);
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}

/// [REL-3, REL-4, PRF-1] The argument is read at the local invariant,
/// outside the range clause. A valid but out-of-range value makes
/// the instance vacuous. An undefined argument cannot give a value.
#[test]
fn a_named_argument_owes_its_own_subscript() {
    let items = "fn inner(a: &Array<u64, 1>) -> r: u64 reads(a) contract {
  requires forall low(k in 0_u64..1_u64): a^[k] <= 10_u64;
} {
  let x = a^[0_u64];
  invariant bounded: x <= 10_u64 {
    use low(a^[1_u64]);
  }
  return x;
}
";
    assert_eq!(
        verdict(&items.replace("a^[1_u64]", "a^[0_u64]")),
        Outcome::Holds
    );
    let outcome = verdict(items);
    let failure = prf1(&outcome);
    assert_eq!(failure.step.as_deref(), Some("use low(a^[1_u64]);"));
    assert_eq!(failure.condition, Condition::Derivation);
    let judgment = failure
        .derivation
        .as_ref()
        .expect("the argument's read failed");
    assert_eq!(judgment.goal, "1_u64 < a^.len");
    assert_eq!(judgment.disposition, Disposition::Refuted);
    assert_eq!(judgment.residual, ["1_u64 < a^.len"]);
}

/// [STATE-1, PRF-2] The entry clause still supports the step, but
/// its element and the one read after the writing call can differ.
#[test]
fn an_entry_instance_cannot_bound_a_replacement_element() {
    let items = "fn change(a: &Array<u64, 1>) -> r: unit writes(a) {
  set a^[0_u64] = 11_u64;
  return unit;
}

fn inner(a: &Array<u64, 1>) -> r: u64 writes(a) contract {
  requires forall low(k in 0_u64..1_u64): a^[k] <= 10_u64;
} {
  change(a: a);
  let x = a^[0_u64];
  invariant bounded: x <= 10_u64 {
    use low(0_u64);
  }
  return x;
}
";
    let outcome = verdict(items);
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
    let before = items
        .replace("  change(a: a);\n", "")
        .replace("  invariant", "  change(a: a);\n  invariant");
    assert_eq!(verdict(&before), Outcome::Holds);
}

/// [REL-4, PRF-2] The first conclusion is undefined at 1. The
/// second still bounds x, and moving the same read into a guard
/// makes both conclusions conditional on the shorter array's length.
#[test]
fn a_sibling_conclusion_does_not_guard_a_named_instance() {
    let items = "fn inner(a: &Array<u64, 2>, b: &Array<u64, 1>) -> r: u64 reads(a) contract {
  requires forall low(k in 0_u64..2_u64): b^[k] <= 10_u64, a^[k] <= 10_u64;
} {
  let x = a^[1_u64];
  invariant bounded: x <= 10_u64 {
    use low(1_u64);
  }
  return x;
}
";
    assert_eq!(verdict(items), Outcome::Holds);
    let guarded = items.replace("): b^[k] <= 10_u64,", ") when b^[k] <= 10_u64:");
    let outcome = verdict(&guarded);
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}

/// [PRF-1, DER-1] The middle link can prove the target but cannot
/// help a second step which independently owes that same comparison.
#[test]
fn a_named_step_supplies_only_the_target() {
    let items = "fn inner(a: &Array<u64, 4>) -> r: u64 reads(a) contract {
  requires forall sorted(j in 0_u64..4_u64, k in 0_u64..4_u64) when j + 1_u64 == k: a^[j] <= a^[k];
} {
  let x = a^[0_u64];
  let y = a^[3_u64];
  invariant far: x <= y {
    use sorted(1_u64, 2_u64);
    use (x <= y);
  }
  return x;
}
";
    let outcome = verdict(items);
    let failure = prf1(&outcome);
    assert_eq!(failure.condition, Condition::Derivation);
    assert_eq!(failure.step.as_deref(), Some("use (x <= y);"));
}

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
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}

/// The earlier step a certificate's repeated step repeats, where the
/// outcome is that rejection.
fn repeats(outcome: &Outcome) -> Option<&str> {
    match outcome {
        Outcome::Rejected(Rejection::Prf1(payload)) => match &payload.condition {
            Condition::Repeated { earlier } => Some(earlier),
            _ => None,
        },
        _ => None,
    }
}

/// [PRF-1, DER-1] DER-1 writes `a == b` as `a - b == 0` and `b == a` as
/// `b - a == 0`, each expression the negation of the other: one equality,
/// and so with two disequalities. Two comparisons of other values, an
/// equality beside a disequality, and the bounds `a <= b` and `b <= a`,
/// whose expressions are also negations of each other, are two. Today's
/// front end refuses `==` in any step before an analysis phase, so the
/// operators are set on recorded steps.
#[test]
fn an_equality_step_repeats_with_its_sides_swapped() {
    let items = "fn inner(p: u64, a: u64, b: u64, c: u64, q: u64) -> r: u64 pure contract {\n  requires a <= b;\n  requires b <= a;\n  requires b <= c;\n  requires p <= q;\n} {\n  invariant fits: p < q {\n    use (a <= b);\n    use (b <= a);\n    use (b <= c);\n    use (a + a <= b + b);\n  }\n  return p;\n}\n";
    let test = fixture(items, "inner");
    let (eq, ne, le) = (
        (CompareOp::Eq, Written::Equal),
        (CompareOp::Ne, Written::NotEqual),
        (CompareOp::Le, Written::LessEqual),
    );
    for (keep, operators, one) in [
        ([0, 1], [eq, eq], true),
        ([1, 0], [ne, ne], true),
        ([0, 0], [eq, eq], true),
        ([0, 1], [eq, ne], false),
        ([0, 2], [eq, eq], false),
        ([0, 3], [eq, eq], false),
        ([0, 1], [le, le], false),
    ] {
        let mut earlier = String::new();
        let (outcome, _) = test.judge("fits", |steps| {
            *steps = keep.map(|index| steps[index].clone()).to_vec();
            for (step, (op, written)) in steps.iter_mut().zip(operators) {
                let Premise::Comparison {
                    shape:
                        Some(WrittenComparison {
                            written: held,
                            bound: Some(bound),
                        }),
                    ..
                } = &mut step.premise
                else {
                    panic!("a comparison of integers");
                };
                *held = written;
                bound.op = op;
            }
            earlier.clone_from(&steps[0].spelling);
        });
        assert_eq!(
            repeats(&outcome),
            one.then_some(earlier.as_str()),
            "{keep:?} {operators:?}: {outcome:?}"
        );
    }
}

/// [PRF-1] two Bools' `==` is one relation in either order, and so is
/// their `!=`; the comparisons are taken from requirements, since today's
/// front end refuses them in a step before an analysis phase.
#[test]
fn a_bool_equality_step_repeats_with_its_sides_swapped() {
    for (first, second, one) in [
        ("a == b", "b == a", true),
        ("a != b", "b != a", true),
        ("a == b", "b != a", false),
        ("a == b", "b == e", false),
    ] {
        let items = format!(
            "fn inner(p: u64, q: u64, c: u64, d: u64, a: Bool, b: Bool, e: Bool) -> r: u64 pure contract {{\n  requires {first};\n  requires {second};\n  requires c <= d;\n}} {{\n  invariant fits: p <= q {{\n    use (c <= d);\n  }}\n  return p;\n}}\n"
        );
        let test = fixture(&items, "inner");
        let found = test
            .relations
            .iter()
            .filter(|record| record.site == Site::Requires)
            .filter_map(|record| match &record.new {
                Ok(found @ Formed::Plain(relation)) => Some(Step {
                    premise: Premise::Comparison {
                        relation: Ok(relation.clone()),
                        shape: Some(WrittenComparison {
                            written: Written::Equal,
                            bound: None,
                        }),
                        multiplicity: None,
                        subscripts: Vec::new(),
                        payloads: Vec::new(),
                    },
                    ..named_step(found, true, false, 0)
                }),
                _ => None,
            })
            .take(2)
            .collect::<Vec<_>>();
        assert_eq!(found.len(), 2, "both requirements form");
        let (outcome, _) = test.judge("fits", |steps| steps.clone_from(&found));
        assert_eq!(
            repeats(&outcome).is_some(),
            one,
            "{first} beside {second}: {outcome:?}"
        );
    }
}

/// [PRF-1, REL-1] an equality of two structs or enums, and their
/// disequality, whose parts are alternatives, are each one relation in
/// either order. Taken from requirements as for two Bools.
#[test]
fn a_nominal_equality_step_repeats_with_its_sides_swapped() {
    let mut wrong = Vec::new();
    for (name, declaration) in [
        ("Pair", "struct Pair {\n  x: u64;\n  y: u64;\n}\n\n"),
        ("Way", "enum Way {\n  One();\n  Two();\n  Three();\n}\n\n"),
        (
            "Maybe",
            "enum Maybe {\n  Absent();\n  Present(value: u64);\n}\n\n",
        ),
    ] {
        for (first, second, one) in [
            ("a == b", "b == a", true),
            ("a != b", "b != a", true),
            ("a == b", "b != a", false),
            ("a != b", "b != e", false),
        ] {
            let items = format!(
                "{declaration}fn inner(p: u64, q: u64, c: u64, d: u64, a: {name}, b: {name}, e: {name}) -> r: u64 pure contract {{\n  requires {first};\n  requires {second};\n  requires c <= d;\n}} {{\n  invariant fits: p <= q {{\n    use (c <= d);\n  }}\n  return p;\n}}\n"
            );
            let test = fixture(&items, "inner");
            let found = test
                .relations
                .iter()
                .filter(|record| record.site == Site::Requires)
                .filter_map(|record| match &record.new {
                    Ok(found @ Formed::Plain(relation)) => Some(Step {
                        premise: Premise::Comparison {
                            relation: Ok(relation.clone()),
                            shape: Some(WrittenComparison {
                                written: Written::Equal,
                                bound: None,
                            }),
                            multiplicity: None,
                            subscripts: Vec::new(),
                            payloads: Vec::new(),
                        },
                        ..named_step(found, true, false, 0)
                    }),
                    _ => None,
                })
                .take(2)
                .collect::<Vec<_>>();
            assert_eq!(found.len(), 2, "both requirements form");
            let (outcome, _) = test.judge("fits", |steps| steps.clone_from(&found));
            if repeats(&outcome).is_some() != one {
                wrong.push(format!("{name}: {first} beside {second}: {outcome:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PRF-1, DER-1] the instances of two range facts are one where a guard
/// or a conclusion that is an equality or a disequality differs by its
/// sides' order alone, and two where a comparison of values changes.
#[test]
fn a_range_step_repeats_with_an_equality_swapped() {
    for (first, second, one) in [
        ("a^[k] == b^[k]", "b^[k] == a^[k]", true),
        ("a^[k] != b^[k]", "b^[k] != a^[k]", true),
        ("a^[k] == b^[k]", "b^[k] != a^[k]", false),
        ("a^[k] <= b^[k]", "b^[k] <= a^[k]", false),
    ] {
        for guarded in [false, true] {
            let clause = |written: &str| {
                if guarded {
                    format!("when {written}: a^[k] <= 9_u64")
                } else {
                    format!(": {written}")
                }
            };
            let range = |name: &str, written: &str| {
                let clause = clause(written);
                let gap = if guarded { " " } else { "" };
                format!("  requires forall {name}(k in 0_u64..1_u64){gap}{clause};\n")
            };
            let items = format!(
                "fn inner(a: &Array<u64, 1>, b: &Array<u64, 1>, p: u64, q: u64) -> r: u64 pure contract {{\n{}{}}} {{\n  invariant fits: p <= q {{\n    use one(0_u64);\n    use two(0_u64);\n  }}\n  return p;\n}}\n",
                range("one", first),
                range("two", second)
            );
            let outcome = verdict(&items);
            let earlier = one.then_some("use one(0_u64);");
            assert_eq!(
                repeats(&outcome),
                earlier,
                "{first} and {second}, guarded {guarded}: {outcome:?}"
            );
        }
    }
}

/// [PRF-1, STATE-3] a product folds to the result of an application of the
/// exact multiplication on every path to the step: `base = n * p` before
/// the invariant. The application `p * n` after it lies on no path to the
/// step, though STATE-3 makes its result the value `base`; it changes
/// nothing of the fold, and the certificate holds as it does without it
/// (F1).
#[test]
fn an_application_after_the_step_leaves_the_fold_alone() {
    let items = "fn inner(p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n} {\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base + j < span {\n    use n times (p < k);\n    use (j < n);\n  }\n  let again = p * n;\n  return again;\n}\n";
    assert_eq!(verdict(items), Outcome::Holds);
}

/// `fits` of `n <= span`, its step `use n times (p < k);` folding `n * p`,
/// with `then` and `otherwise` the two arms of a branch before it.
fn arms(then: &str, otherwise: &str) -> String {
    format!(
        "fn inner(p: u64, k: u64, n: u64, flag: Bool) -> at: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n}} {{\n  let span = n * k;\n  if flag {{\n    {then}\n  }} else {{\n    {otherwise}\n  }}\n  invariant fits: n <= span {{\n    use n times (p < k);\n  }}\n  return span;\n}}\n"
    )
}

/// [PRF-1, STATE-3] `n * p` in each arm is one value, one row applied to
/// operands that are one, so the applications of that one result lie on
/// every path to the step: `n * (p - k + 1) <= 0` folds to
/// `base - span + n <= 0`, which with `base >= 0` gives `n <= span`, and
/// the certificate holds.
#[test]
fn one_product_in_each_arm_covers_every_path() {
    assert_eq!(
        verdict(&arms("let base = n * p;", "let other = n * p;")),
        Outcome::Holds
    );
}

/// [PRF-1, STATE-3] `n * p` in one arm and `p * n` in the other are one
/// value too, the operands of an exact multiplication standing in either
/// order, so the certificate holds as it does with one order.
#[test]
fn a_product_in_each_order_in_each_arm_covers_every_path() {
    assert_eq!(
        verdict(&arms("let base = n * p;", "let other = p * n;")),
        Outcome::Holds
    );
}

/// The answer the walk gives the invariant `a == b` after `products`, over
/// `n`, `p` and `k` of at most 1000.
fn same(products: &str, a: &str, b: &str) -> Derived {
    let items = format!(
        "fn inner(n: u64, p: u64, k: u64) -> r: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires p <= 1000_u64;\n  requires k <= 1000_u64;\n}} {{\n{products}  let a = {a};\n  let b = {b};\n  invariant same: a == b;\n  return a;\n}}\n"
    );
    super::fixture(&items, "inner").invariant_outcome("same")
}

/// [STATE-3] the operands of an exact multiplication are themselves compared
/// as values, so a product by a product is one value however either is
/// written. A regrouped product applies the row to other operands, and the
/// wrapping row fixes its operands' order, so neither gives one value.
#[test]
fn a_product_of_a_product_is_one_value_in_every_order() {
    let both = "  let np = n * p;\n  let pn = p * n;\n";
    for (a, b, proved) in [
        ("np *wrap k", "pn *wrap k", true),
        ("np *wrap k", "k *wrap pn", false),
        ("np -wrap k", "pn -wrap k", true),
        ("np -wrap k", "k -wrap pn", false),
    ] {
        let outcome = same(both, a, b);
        assert_eq!(
            outcome == Derived::Proved,
            proved,
            "{a} and {b}: {outcome:?}"
        );
    }
}

/// [PRF-1, STATE-3] a multiplicity that is a side of its own comparison folds
/// to its square; a false target over the square stays unproved.
#[test]
fn a_multiplicity_times_itself_folds_to_its_square() {
    let of = |target: &str| {
        format!(
            "fn inner(k: u64, n: u64) -> at: u64 pure contract {{\n  requires k <= 1000_u64;\n  requires n < k;\n}} {{\n  let square = n * n;\n  let span = k * n;\n  invariant fits: {target} {{\n    use n times (n < k);\n  }}\n  return square;\n}}\n"
        )
    };
    assert_eq!(verdict(&of("square + n <= span")), Outcome::Holds);
    let outcome = verdict(&of("span <= square"));
    assert!(
        matches!(outcome, Outcome::TargetNotDerived(_)),
        "{outcome:?}"
    );
}
