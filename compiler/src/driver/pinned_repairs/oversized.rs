//! The repairs of a relation over the count of nodes [REL-2, REL-5], by what of it is over the
//! count and the place that states it, and of a certificate step over it [PRF-1], printed and
//! pinned with one program for each alternative.

use super::RepairPair;

/// A program whose one function has the parameters and the contract given.
macro_rules! contract {
    ($parameters:literal, $($clauses:tt)+) => {
        concat!(
            "fn probe(",
            $parameters,
            ") -> result: unit pure contract {\n",
            $($clauses)+,
            "} {\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        )
        .as_bytes()
    };
}

/// A program whose one function's body states the invariants given.
macro_rules! body {
    ($($statements:tt)+) => {
        concat!(
            "fn probe(i: u64, j: u64) -> result: unit pure contract {\n  requires i <= 9_u64;\n  requires j <= 9_u64;\n} {\n",
            $($statements)+,
            "  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        )
        .as_bytes()
    };
}

/// A program whose one type carries the invariants given.
macro_rules! carried {
    ($($invariants:tt)+) => {
        concat!(
            "struct Span {\n  low: u64;\n  high: u64;\n",
            $($invariants)+,
            "}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        )
        .as_bytes()
    };
}

/// A program whose certificate has a step that proves its target and the
/// text given after it.
macro_rules! step {
    ($($step:tt)+) => {
        concat!(
            "fn probe(a: u64, b: u64, w: u64) -> result: unit pure contract {\n  requires a <= 65536_u64;\n  requires b <= 4294967296_u64;\n  requires w <= 1024_u64;\n  requires 4096_u64 * a + 1_u64 <= b;\n} {\n  let p = w * b;\n  let q = w * a;\n  invariant scaled: 4096_u64 * q + w <= p {\n    use w times (4096_u64 * a + 1_u64 <= b);\n",
            $($step)+,
            "  }\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"
        )
        .as_bytes()
    };
}

/// `$term` added to itself.
macro_rules! twice {
    ($($term:tt)+) => {
        concat!($($term)+, " + ", $($term)+)
    };
}

/// The sum of 1024 times `$term`, of 2047 nodes where that is a name.
macro_rules! sum_of_1024 {
    ($term:literal) => {
        twice!(twice!(twice!(twice!(twice!(twice!(twice!(twice!(
            twice!(twice!($term))
        ))))))))
    };
}

/// The step's comparison, of 4097 nodes and 2049 terms.
macro_rules! long_step {
    () => {
        concat!("use (", twice!(sum_of_1024!("a")), " <= b);")
    };
}

/// Two conjunctions, `c10` and `e10`, of 4095 nodes each.
macro_rules! conjunctions {
    () => {
        concat!(
            "  define c0 = i <= 9_u64;\n",
            "  define c1 = band(c0, c0);\n",
            "  define c2 = band(c1, c1);\n",
            "  define c3 = band(c2, c2);\n",
            "  define c4 = band(c3, c3);\n",
            "  define c5 = band(c4, c4);\n",
            "  define c6 = band(c5, c5);\n",
            "  define c7 = band(c6, c6);\n",
            "  define c8 = band(c7, c7);\n",
            "  define c9 = band(c8, c8);\n",
            "  define c10 = band(c9, c9);\n",
            "  define e0 = j <= 9_u64;\n",
            "  define e1 = band(e0, e0);\n",
            "  define e2 = band(e1, e1);\n",
            "  define e3 = band(e2, e2);\n",
            "  define e4 = band(e3, e3);\n",
            "  define e5 = band(e4, e4);\n",
            "  define e6 = band(e5, e5);\n",
            "  define e7 = band(e6, e6);\n",
            "  define e8 = band(e7, e7);\n",
            "  define e9 = band(e8, e8);\n",
            "  define e10 = band(e9, e9);\n",
        )
    };
}

pub(super) const OVERSIZED: &[RepairPair] = &[
    RepairPair {
        name: "relation-too-many-nodes.wf",
        rejected: contract!(
            "i: u64",
            concat!(
                "  define d0 = i;\n",
                "  define d1 = d0 + d0;\n",
                "  define d2 = d1 + d1;\n",
                "  define d3 = d2 + d2;\n",
                "  define d4 = d3 + d3;\n",
                "  define d5 = d4 + d4;\n",
                "  define d6 = d5 + d5;\n",
                "  define d7 = d6 + d6;\n",
                "  define d8 = d7 + d7;\n",
                "  define d9 = d8 + d8;\n",
                "  define d10 = d9 + d9;\n",
                "  define d11 = d10 + d10;\n",
                "  requires d11 <= d11;\n",
            )
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  form: d11\n",
            "\n  mechanical_fix: where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`; where it reads only the parameters, take it as a parameter of its own, which the caller computes\n",
        ],
        repaired: &[
            contract!("i: u64", "  requires 2048_u64 * i <= 2048_u64 * i;\n"),
            contract!("i: u64, d11: u64", "  requires d11 <= d11;\n"),
        ],
    },
    RepairPair {
        name: "range-end-too-many-nodes.wf",
        rejected: contract!(
            "i: u64, xs: &[u64]",
            concat!(
                "  define d0 = i;\n",
                "  define d1 = d0 + d0;\n",
                "  define d2 = d1 + d1;\n",
                "  define d3 = d2 + d2;\n",
                "  define d4 = d3 + d3;\n",
                "  define d5 = d4 + d4;\n",
                "  define d6 = d5 + d5;\n",
                "  define d7 = d6 + d6;\n",
                "  define d8 = d7 + d7;\n",
                "  define d9 = d8 + d8;\n",
                "  define d10 = d9 + d9;\n",
                "  define d11 = d10 + d10;\n",
                "  define d12 = d11 + d11;\n",
                "  requires forall small(k in 0_u64..d12): xs^[k] <= 9_u64;\n",
            )
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`; where it reads only the parameters, take it as a parameter of its own, which the caller computes\n",
        ],
        repaired: &[
            contract!(
                "i: u64, xs: &[u64]",
                "  requires forall small(k in 0_u64..4096_u64 * i): xs^[k] <= 9_u64;\n"
            ),
            contract!(
                "stop: u64, xs: &[u64]",
                "  requires forall small(k in 0_u64..stop): xs^[k] <= 9_u64;\n"
            ),
        ],
    },
    RepairPair {
        name: "clause-conjunction-too-many-nodes.wf",
        rejected: contract!(
            "i: u64, j: u64",
            concat!(conjunctions!(), "  requires band(c10, e10);\n")
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: write each conjunct as a clause of its own\n",
        ],
        repaired: &[contract!(
            "i: u64, j: u64",
            concat!(conjunctions!(), "  requires c10;\n  requires e10;\n")
        )],
    },
    RepairPair {
        name: "guard-conjunction-too-many-nodes.wf",
        rejected: contract!(
            "i: u64, j: u64, xs: &[u64]",
            concat!(
                conjunctions!(),
                "  requires forall small(k in 0_u64..xs^.len) when band(c10, e10): xs^[k] <= 9_u64;\n"
            )
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: write each conjunct as a guard of its own, separated by commas\n",
        ],
        repaired: &[contract!(
            "i: u64, j: u64, xs: &[u64]",
            concat!(
                conjunctions!(),
                "  requires forall small(k in 0_u64..xs^.len) when c10, e10: xs^[k] <= 9_u64;\n"
            )
        )],
    },
    RepairPair {
        name: "conclusion-conjunction-too-many-nodes.wf",
        rejected: contract!(
            "i: u64, j: u64, xs: &[u64]",
            concat!(
                conjunctions!(),
                "  requires forall small(k in 0_u64..xs^.len): band(c10, e10);\n"
            )
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: write each conjunct as a conclusion of its own, separated by commas\n",
        ],
        repaired: &[contract!(
            "i: u64, j: u64, xs: &[u64]",
            concat!(
                conjunctions!(),
                "  requires forall small(k in 0_u64..xs^.len): c10, e10;\n"
            )
        )],
    },
    RepairPair {
        name: "disjunction-too-many-nodes.wf",
        rejected: contract!(
            "i: u64",
            concat!(
                "  define c0 = i <= 9_u64;\n",
                "  define c1 = bor(c0, c0);\n",
                "  define c2 = bor(c1, c1);\n",
                "  define c3 = bor(c2, c2);\n",
                "  define c4 = bor(c3, c3);\n",
                "  define c5 = bor(c4, c4);\n",
                "  define c6 = bor(c5, c5);\n",
                "  define c7 = bor(c6, c6);\n",
                "  define c8 = bor(c7, c7);\n",
                "  define c9 = bor(c8, c8);\n",
                "  define c10 = bor(c9, c9);\n",
                "  define c11 = bor(c10, c10);\n",
                "  requires c11;\n",
            )
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: where the truth value over the limit reads only the parameters, take it as a `Bool` parameter, which the caller computes, and write `is True` after its name\n",
        ],
        repaired: &[contract!(
            "i: u64, near: Bool",
            "  requires near is True;\n"
        )],
    },
    RepairPair {
        name: "invariant-sum-too-many-nodes.wf",
        rejected: body!(
            "  invariant small: ",
            twice!(sum_of_1024!("i")),
            " <= 18432_u64;\n"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`\n",
        ],
        repaired: &[body!("  invariant small: 2048_u64 * i <= 18432_u64;\n")],
    },
    RepairPair {
        name: "invariant-conjunction-too-many-nodes.wf",
        rejected: body!(
            "  invariant small: band(",
            sum_of_1024!("i"),
            " <= 9216_u64, ",
            sum_of_1024!("j"),
            " <= 9216_u64);\n"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: write each conjunct as an invariant of its own\n",
        ],
        repaired: &[body!(
            "  invariant first: ",
            sum_of_1024!("i"),
            " <= 9216_u64;\n  invariant second: ",
            sum_of_1024!("j"),
            " <= 9216_u64;\n"
        )],
    },
    RepairPair {
        name: "type-invariant-conjunction-too-many-nodes.wf",
        rejected: carried!(
            "  invariant small(span): band(",
            sum_of_1024!("span.low"),
            " <= 9216_u64, ",
            sum_of_1024!("span.high"),
            " <= 9216_u64);\n"
        ),
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: TooManyNodes\n",
            "\n  mechanical_fix: where each conjunct reads the invariant's binder, write each as an invariant of its own\n",
        ],
        repaired: &[carried!(
            "  invariant first(span): ",
            sum_of_1024!("span.low"),
            " <= 9216_u64;\n  invariant second(span): ",
            sum_of_1024!("span.high"),
            " <= 9216_u64;\n"
        )],
    },
    // [PRF-1] the step is true and the target does not need it, so either
    // alternative alone repairs the certificate.
    RepairPair {
        name: "step-too-many-nodes.wf",
        rejected: step!("    ", long_step!(), "\n"),
        rule: "PRF-1",
        sentences: &[
            "]: RejectedCertificate\n",
            "\n  condition: the step does not form\n",
            concat!(
                "\n  mechanical_fix: in the step `",
                long_step!(),
                "`, where the value over the limit adds one value to itself, write the sum as one product by a constant, such as `4_u64 * x` for `x + x + x + x`; or delete the step `",
                long_step!(),
                "`\n"
            ),
        ],
        repaired: &[step!("    use (2048_u64 * a <= b);\n"), step!("")],
    },
];
