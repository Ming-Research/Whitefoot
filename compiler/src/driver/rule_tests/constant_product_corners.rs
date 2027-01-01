//! Corners of products by a const generic. The reference is the specification: [REL-2] says which
//! products are one value and how they distribute, [OP-17] when the exact `*` has a value and what
//! it is, and the integers decide the rest. Each accepted program stands beside one that breaks the
//! one fact it rests on.

use super::{MAIN, judge, span};
use crate::semantic::decisions::{Decision, decisions};

#[derive(Clone, Copy, Debug)]
enum Expect {
    /// Accepted, every instance of `probe` by the checker.
    Accept,
    /// Rejected under the rule, at the text where one is given.
    Reject(&'static str, &'static str),
}
use Expect::{Accept, Reject};

/// Judges each `(name, items, expected)`, `items` in any layout.
#[track_caller]
fn hold(programs: Vec<(&str, String, Expect)>) {
    let mut wrong = Vec::new();
    for (name, items, expected) in programs {
        let laid = crate::canonical_format(
            &[crate::SourceInput::new("probe.wf", items.as_bytes())],
            crate::FormatGrammar::Program,
            crate::CompilerLimits::default(),
        )
        .unwrap_or_else(|failure| panic!("{name}: {failure}\n{items}"));
        let source = format!(
            "{}{MAIN}",
            std::str::from_utf8(&laid[0].bytes).expect("text")
        );
        let (verdict, mut made) = decisions(|| judge(&source));
        made.retain(|(function, _)| function.starts_with("probe"));
        let right = match (expected, &verdict) {
            (Accept, Ok(())) => {
                !made.is_empty()
                    && made
                        .iter()
                        .all(|(_, decision)| *decision == Decision::Decided { accepted: true })
            }
            (Reject(rule, cited), Err(failure)) => {
                failure.rule_id() == Some(rule)
                    && (cited.is_empty() || &source[span(failure)] == cited)
            }
            _ => false,
        };
        if !right {
            let text = verdict
                .err()
                .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
            wrong.push(format!(
                "== {name}: expected {expected:?}, {made:?}\n{text}\n{source}"
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// `need`, which requires `bound`, and `probe`, which is given `given` and
/// calls it.
fn passed(ty: &str, bound: &str, given: &str) -> String {
    let given = if given.is_empty() {
        String::new()
    } else {
        format!(" contract {{ requires {given}; }}")
    };
    format!(
        "fn need<const n: {ty}, const m: {ty}>(x: {ty}, y: {ty}) -> r: unit pure contract {{ requires {bound}; }} {{ return unit; }}\n\nfn probe<const n: {ty}, const m: {ty}>(x: {ty}, y: {ty}) -> r: unit pure{given} {{ need::<n, m>(x: x, y: y); return unit; }}\n"
    )
}

const CALL: &str = "need::<n, m>(x: x, y: y)";

/// [REL-2] the factors in any order and grouping, a power, an integer beside
/// them and a difference.
#[test]
fn a_product_is_its_factors_and_its_integer() {
    let case = |bound: &str, given: &str| passed("u64", bound, given);
    let fails = Reject("REL-6", CALL);
    hold(vec![
        (
            "three factors regrouped",
            case("(n * m) * x <= 100_u64", "m * (x * n) <= 100_u64"),
            Accept,
        ),
        (
            "one factor twice",
            case("n * x <= 100_u64", "n * (n * x) <= 100_u64"),
            fails,
        ),
        (
            "a power regrouped",
            case("(n * n) * x <= 100_u64", "n * (x * n) <= 100_u64"),
            Accept,
        ),
        (
            "an integer beside them",
            case("2_u64 * (n * x) <= 100_u64", "n * x <= 50_u64"),
            Accept,
        ),
        (
            "an integer beside them, over",
            case("2_u64 * (n * x) <= 100_u64", "n * x <= 51_u64"),
            fails,
        ),
        (
            "an integer inside",
            case("n * (3_u64 * x) <= 100_u64", "n * x <= 33_u64"),
            Accept,
        ),
        (
            "a difference",
            case("n * (x - y) <= 100_u64", "n * x - n * y <= 100_u64"),
            Accept,
        ),
        (
            "the difference the other way",
            case("n * (y - x) <= 100_u64", "n * x - n * y <= 100_u64"),
            fails,
        ),
        (
            "a factor that is zero",
            case("(n - n) * x <= 0_u64", ""),
            Accept,
        ),
        (
            "a sum of two const generics",
            case("(n + m) * x <= 100_u64", "n * x + m * x <= 100_u64"),
            Accept,
        ),
        (
            "one of the two",
            case("(n + m) * x <= 100_u64", "n * x <= 100_u64"),
            fails,
        ),
        (
            "two sums less one",
            case(
                "(n + m) * (x + y) <= 100_u64",
                "(y + x) * (m + n) <= 99_u64",
            ),
            Accept,
        ),
    ]);
}

/// [REL-2, REL-6] a concrete instance owes the relation at its integers.
#[test]
fn an_instance_owes_the_product_at_its_integers() {
    let program = |instance: &str, bound: &str| {
        format!(
            "fn need<const n: u64>(x: u64) -> r: u64 pure contract {{ requires n * x <= 100_u64; ensures r == n * x; }} {{ let product = n * x; return product; }}\n\nfn probe(x: u64) -> r: u64 pure contract {{ requires x <= {bound}; ensures r == {instance}_u64 * x; }} {{ return need::<{instance}>(x: x); }}\n"
        )
    };
    hold(vec![
        ("at 4", program("4", "25_u64"), Accept),
        (
            "at 4, over",
            program("4", "26_u64"),
            Reject("REL-6", "need::<4>(x: x)"),
        ),
        ("at 0", program("0", "18446744073709551615_u64"), Accept),
        ("at 1", program("1", "100_u64"), Accept),
    ]);
}

/// [OP-17] a signed product owes both ends of its type's range.
#[test]
fn a_signed_product_owes_both_ends() {
    let program = |requires: &str| {
        format!(
            "fn probe<const n: i32>(x: i32) -> r: i32 pure contract {{ {requires} ensures r == x * n; }} {{ let product = n * x; return product; }}\n"
        )
    };
    let (n, x) = (
        "requires -10_i32 <= n; requires n <= 10_i32;",
        "requires -10_i32 <= x; requires x <= 10_i32;",
    );
    hold(vec![
        (
            "both ends",
            program("requires n * x <= 100_i32; requires -100_i32 <= n * x;"),
            Accept,
        ),
        (
            "the upper end alone",
            program("requires n * x <= 100_i32;"),
            Reject("OP-17", "n * x"),
        ),
        (
            "the lower end alone",
            program("requires -100_i32 <= n * x;"),
            Reject("OP-17", "n * x"),
        ),
        ("the intervals", program(&format!("{n} {x}")), Accept),
        (
            "intervals without a lower end",
            program(&format!("{n} requires x <= 10_i32;")),
            Reject("OP-17", "n * x"),
        ),
    ]);
}

/// [OP-17, REL-2] the domain atom of the product is what the operation owes,
/// and follows from the relation and from the intervals as the operation does.
#[test]
fn the_domain_atom_of_a_product_by_a_const_generic() {
    let body = |body: &str| format!("fn probe<const n: u64>(x: u64) -> r: u64 pure {{ {body} }}\n");
    let owed = |given: &str| passed("u64", "n *defined x", given);
    hold(vec![
        (
            "tested",
            body("if n *defined x { let product = n * x; return product; } return 0_u64;"),
            Accept,
        ),
        (
            "not tested",
            body("let product = n * x; return product;"),
            Reject("OP-17", "n * x"),
        ),
        (
            "tested of another",
            body("if n *defined n { let product = n * x; return product; } return 0_u64;"),
            Reject("OP-17", "n * x"),
        ),
        ("from the relation", owed("n * x <= 100_u64"), Accept),
        (
            "from the intervals",
            owed("n <= 100_u64; requires x <= 100_u64"),
            Accept,
        ),
        ("from nothing", owed(""), Reject("REL-6", CALL)),
    ]);
}

/// [STATE-3, STATE-4] the product is of the values it was formed of: a write
/// of a factor makes another, also where only one arm writes.
#[test]
fn a_product_is_of_the_values_it_was_formed_of() {
    let program = |body: &str| {
        format!(
            "fn probe<const n: u64>(x: u64, c: Bool) -> r: unit pure contract {{ requires n * x <= 100_u64; }} {{ let y = x; let product = n * y; {body} return unit; }}\n"
        )
    };
    hold(vec![
        (
            "nothing written",
            program("invariant kept: product == n * y;"),
            Accept,
        ),
        (
            "a factor written",
            program("set y = 7_u64; invariant kept: product == n * y;"),
            Reject("REL-6", ""),
        ),
        (
            "the first value after the write",
            program("set y = 7_u64; invariant kept: product == n * x;"),
            Accept,
        ),
        (
            "written on one arm",
            program("if c { set y = 0_u64; } invariant kept: product == n * y;"),
            Reject("REL-6", ""),
        ),
    ]);
}

/// [REL-1, REL-2] a range clause owes the product at every index.
#[test]
fn a_range_clause_owes_a_product_at_each_index() {
    let program = |given: &str, owed: &str| {
        let clause =
            |bound: &str| format!("requires forall steps(i in 0_u64..4_u64): a[i] <= {bound};");
        format!(
            "fn need<const n: u64>(a: Array<u64, 4>) -> r: unit pure contract {{ {} }} {{ return unit; }}\n\nfn probe<const n: u64>(a: Array<u64, 4>) -> r: unit pure contract {{ {} }} {{ need::<n>(a: a); return unit; }}\n",
            clause(owed),
            clause(given)
        )
    };
    hold(vec![
        ("the same", program("n * i", "i * n"), Accept),
        ("one more step", program("n * i", "n * (i + 1_u64)"), Accept),
        (
            "one step less",
            program("n * (i + 1_u64)", "n * i"),
            Reject("REL-6", "need::<n>(a: a)"),
        ),
    ]);
}

/// [CONST-1, REL-1, OP-17] a length that is a quotient is one value and is no
/// other quotient: the tested domain is of the operands in their order.
#[test]
fn a_quotient_length_is_one_value() {
    let program = |tested: &str| {
        format!(
            "fn probe<const n: u64>(a: Array<u8, n / 2>, b: Array<u8, n / 3>, x: u64) -> r: u64 pure {{ if {tested} {{ let product = a.len * x; return product; }} return 0_u64; }}\n"
        )
    };
    hold(vec![
        ("its own", program("a.len *defined x"), Accept),
        (
            "its own, the operands exchanged",
            program("x *defined a.len"),
            Reject("OP-17", "a.len * x"),
        ),
        (
            "the other",
            program("b.len *defined x"),
            Reject("OP-17", "a.len * x"),
        ),
    ]);
}
