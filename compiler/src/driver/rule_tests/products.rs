//! A product one of whose factors is a constant expression over const
//! generics [REL-2]: one value for its factors, in a contract, in a type's
//! const expression and in the body, distributed over the other factor's
//! terms. A product of two run-time values stays a value of its own. Each
//! accepted program stands beside one that breaks the one fact it rests on.

use super::contract_subscript_corners::Expected::{Accepted, Rejected};
use super::contract_subscript_corners::{assert_programs, laid_out};
use super::{MAIN, judge};
use crate::semantic::kernel::tallies::{Counting, Tally};

/// `need`, which requires `bound`, and `probe`, which calls it and requires
/// `given`.
fn passed(bound: &str, given: &str) -> String {
    format!(
        "fn need<const n: u64>(x: u64) -> r: unit pure contract {{\n  requires {bound};\n}} {{\n  return unit;\n}}\n\nfn probe<const n: u64>(x: u64) -> r: unit pure contract {{\n  requires {given};\n}} {{\n  need::<n>(x: x);\n  return unit;\n}}\n"
    )
}

/// [REL-2, REL-6] two products of the same factors are one value, in either
/// order, and one by a sum is the sum of the products.
#[test]
fn a_product_by_a_const_generic_is_one_value_for_its_factors() {
    let call = "need::<n>(x: x)";
    let programs = [
        (
            "the same product",
            "n * x <= 100_u64",
            "n * x <= 100_u64",
            Accepted,
        ),
        (
            "a greater bound",
            "n * x <= 100_u64",
            "n * x <= 101_u64",
            Rejected("REL-6", call),
        ),
        (
            "the factors swapped",
            "n * x <= 100_u64",
            "x * n <= 100_u64",
            Accepted,
        ),
        (
            "another factor",
            "n * x <= 100_u64",
            "n * n <= 100_u64",
            Rejected("REL-6", call),
        ),
        (
            "distributed",
            "n * (x + 1_u64) <= 100_u64",
            "n * x + n <= 100_u64",
            Accepted,
        ),
        (
            "one term short",
            "n * (x + 1_u64) <= 100_u64",
            "n * x <= 100_u64",
            Rejected("REL-6", call),
        ),
        (
            "gathered",
            "n * x + n <= 100_u64",
            "n * (x + 1_u64) <= 100_u64",
            Accepted,
        ),
        (
            "two sums",
            "(n + 1_u64) * (x + 1_u64) <= 9_u64",
            "(x + 1_u64) * (n + 1_u64) <= 9_u64",
            Accepted,
        ),
        (
            "two sums distributed",
            "(n + 1_u64) * (x + 1_u64) <= 9_u64",
            "n * x + n + x + 1_u64 <= 9_u64",
            Rejected("REL-6", call),
        ),
    ];
    assert_programs(
        programs
            .map(|(name, bound, given, expected)| (name, passed(bound, given), expected))
            .into(),
    );
}

/// [CONST-1, OP-4] a const expression's product is that value too, so a bound
/// over it proves a subscript.
#[test]
fn a_length_that_is_a_product_bounds_a_subscript() {
    let program = |bound: &str| {
        format!(
            "fn probe<const n: u64, const m: u64>(a: Array<u8, n * m>, i: u64) -> r: u8 pure contract {{\n  requires {bound};\n}} {{\n  return a[i];\n}}\n"
        )
    };
    assert_programs(vec![
        ("below", program("i < n * m"), Accepted),
        ("swapped", program("i < m * n"), Accepted),
        ("at most", program("i <= n * m"), Rejected("OP-4", "")),
        ("another", program("i < n * n"), Rejected("OP-4", "")),
    ]);
}

/// [OP-17] the domain of a body's exact product by a const generic follows from
/// the intervals of its operands or from a bound on the product, and its
/// result is that product.
#[test]
fn a_product_of_the_body_is_the_product_a_contract_names() {
    let program = |requires: &str, ensures: &str| {
        format!(
            "fn probe<const n: u64>(x: u64) -> r: u64 pure contract {{\n{requires}{ensures}}} {{\n  let product = n * x;\n  return product;\n}}\n"
        )
    };
    let (left, right) = ("  requires n <= 100_u64;\n", "  requires x <= 100_u64;\n");
    let product = "  requires n * x <= 100_u64;\n";
    assert_programs(vec![
        (
            "intervals",
            program(&format!("{left}{right}"), ""),
            Accepted,
        ),
        (
            "one interval",
            program(right, ""),
            Rejected("OP-17", "n * x"),
        ),
        ("the product", program(product, ""), Accepted),
        (
            "the result",
            program(product, "  ensures r == n * x;\n"),
            Accepted,
        ),
        (
            "the result bounded",
            program(product, "  ensures r <= 100_u64;\n"),
            Accepted,
        ),
        (
            "the result bounded less",
            program(product, "  ensures r <= 99_u64;\n"),
            Rejected("REL-6", ""),
        ),
        (
            "by intervals, the result",
            program(&format!("{left}{right}"), "  ensures r == x * n;\n"),
            Accepted,
        ),
    ]);
}

/// [OP-17, CONST-1] a length that is a const expression over const generics is
/// such a factor too, where the body reads it; a value the body computes from
/// a const generic is not.
#[test]
fn a_product_by_a_constant_length_is_the_product_a_contract_names() {
    let by_length = |length: &str, requires: &str, ensures: &str| {
        format!(
            "fn probe<const n: u64, const m: u64>(a: Array<u8, {length}>, x: u64) -> r: u64 pure contract {{\n  requires m <= 100_u64;\n{requires}{ensures}}} {{\n  let product = a.len * x;\n  return product;\n}}\n"
        )
    };
    let computed = |requires: &str| {
        format!(
            "fn probe<const n: u64>(x: u64) -> r: u64 pure contract {{\n  requires n <= 100_u64;\n{requires}}} {{\n  let more = n + 1_u64;\n  let product = more * x;\n  return product;\n}}\n"
        )
    };
    let product = "  requires (n * m) * x <= 100_u64;\n";
    let sum = "  requires (n + 1_u64) * x <= 100_u64;\n";
    // `x <= 2^63` follows, too much for the intervals of `more` and `x`.
    let large = "  requires (n + 1_u64) * x <= 9223372036854775808_u64;\n";
    assert_programs(vec![
        ("a product", by_length("n * m", product, ""), Accepted),
        (
            "a product, no bound",
            by_length("n * m", "", ""),
            Rejected("OP-17", "a.len * x"),
        ),
        (
            "a product, the result",
            by_length("n * m", product, "  ensures r == (n * m) * x;\n"),
            Accepted,
        ),
        (
            "a product, another result",
            by_length("n * m", product, "  ensures r == n * x;\n"),
            Rejected("REL-6", ""),
        ),
        ("a sum", by_length("n + 1", sum, ""), Accepted),
        (
            "a sum, no bound",
            by_length("n + 1", "", ""),
            Rejected("OP-17", "a.len * x"),
        ),
        (
            "a sum, a large bound",
            by_length("n + 1", large, ""),
            Accepted,
        ),
        (
            "a value of the body, a large bound",
            computed(large),
            Rejected("OP-17", "more * x"),
        ),
        (
            "a value of the body, by intervals",
            computed("  requires x <= 100_u64;\n"),
            Accepted,
        ),
    ]);
}

/// [STATE-3, OP-17] a product of two run-time values is no sum of products.
#[test]
fn a_product_of_two_values_is_not_distributed() {
    let program = |factor: &str| {
        format!(
            "fn alike(a: u64, b: u64) -> r: unit pure contract {{\n  requires a == b;\n}} {{\n  return unit;\n}}\n\nfn probe(x: u64, y: u64) -> r: unit pure contract {{\n  requires x <= 10_u64;\n  requires y <= 10_u64;\n}} {{\n  let more = y + 1_u64;\n  let whole = x * more;\n  let part = x * {factor};\n  alike(a: whole, b: part);\n  return unit;\n}}\n"
        )
    };
    assert_programs(vec![
        ("the same factors", program("more"), Accepted),
        (
            "another",
            program("y"),
            Rejected("REL-6", "alike(a: whole, b: part)"),
        ),
    ]);
}

/// [REL-1, DER-1] a range clause may scale its bound variable by a const
/// generic, and each instance names the product at its value.
#[test]
fn a_range_clause_scales_its_variable() {
    let program = |given: &str, index: &str| {
        format!(
            "fn need<const n: u64>(x: u64) -> r: unit pure contract {{\n  requires x <= n * 2_u64;\n}} {{\n  return unit;\n}}\n\nfn probe<const n: u64>(a: Array<u64, 4>) -> r: unit pure contract {{\n  requires forall steps(i in 0_u64..4_u64): a[i] <= {given};\n}} {{\n  need::<n>(x: a[{index}]);\n  return unit;\n}}\n"
        )
    };
    assert_programs(vec![
        ("at two", program("n * i", "2_u64"), Accepted),
        (
            "at three",
            program("n * i", "3_u64"),
            Rejected("REL-6", "need::<n>(x: a[3_u64])"),
        ),
        ("a sum", program("n * (i + 1_u64)", "1_u64"), Accepted),
    ]);
}

/// Each more factor `n + c` of a definition adds terms to the relation that
/// reads it and does not double them: a product of two sums is one term.
#[test]
fn a_longer_chain_of_factors_does_not_double_the_terms() {
    let work = |length: usize| {
        let chain = (1..=length)
            .map(|level| {
                format!(
                    "  define s{level} = n + {level}_u64;\n  define d{level} = d{} * s{level};\n",
                    level - 1
                )
            })
            .collect::<String>();
        let source = format!(
            "fn probe<const n: u64>(x: u64) -> r: unit pure contract {{\n  define d0 = x + 1_u64;\n{chain}  requires d{length} <= 100_u64;\n}} {{\n  return unit;\n}}\n{MAIN}"
        );
        let counting = Counting::start();
        let verdict = judge(&laid_out(&source));
        assert!(verdict.is_ok(), "{verdict:?}");
        counting.of(Tally::Term)
    };
    let counts = [4, 8, 16].map(work);
    assert!(counts[0] > 0, "{counts:?}");
    assert!(
        counts[1] <= 5 * counts[0] && counts[2] <= 5 * counts[1],
        "{counts:?}"
    );
}

/// The work of a function grows with the products it states, not with their
/// pairs.
#[test]
fn twice_the_products_take_about_twice_the_work() {
    let work = |count: usize| {
        let calls = (0..count)
            .map(|_| "  need::<n>(x: x);\n")
            .collect::<String>();
        let items = passed("n * x + n <= 100_u64", "n * (x + 1_u64) <= 100_u64")
            .replace("  need::<n>(x: x);\n", &calls);
        let counting = Counting::start();
        let verdict = judge(&laid_out(&format!("{items}{MAIN}")));
        assert!(verdict.is_ok(), "{verdict:?}");
        counting.of(Tally::Term)
    };
    let counts = [4, 8, 16].map(work);
    assert!(
        counts[0] > 0 && counts[1] <= 3 * counts[0] && counts[2] <= 3 * counts[1],
        "{counts:?}"
    );
}
