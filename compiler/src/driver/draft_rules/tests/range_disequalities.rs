//! `!=` of two values in a range clause [REL-1, RANGE-1]: the complement of
//! their equality, one conclusion however many parts it has, which says of
//! neither value which variant it holds.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;

const PAIR: &str = "struct Pair {\n  first: u32;\n  second: u32;\n}\n\n";
const UNLIKE: &str = "requires forall unlike(k in 0_u64..4_u64): a[k] != b[k]";

/// `differ`, which requires that two values of `ty` differ, `each`, which
/// requires it of each element of two arrays, and `probe`, which requires
/// `given` and makes `call`.
fn program(items: &str, ty: &str, given: &str, call: &str) -> String {
    let arrays = format!("a: Array<{ty}, 4>, b: Array<{ty}, 4>");
    format!(
        "{items}fn differ(x: {ty}, y: {ty}) -> r: unit pure contract {{\n  requires x != y;\n}} {{\n  return unit;\n}}\n\nfn each({arrays}) -> r: unit pure contract {{\n  {UNLIKE};\n}} {{\n  return unit;\n}}\n\nfn probe({arrays}) -> r: unit pure contract {{\n  {given};\n}} {{\n{call}  return unit;\n}}\n"
    )
}

#[test]
fn a_range_clause_states_that_two_values_differ() {
    let mut programs: Vec<(String, String, Expected)> = Vec::new();
    for (name, items, ty) in [("a payload", "", "Option<u32>"), ("two fields", PAIR, "Pair")] {
        let mut case = |what: &str, given: &str, call: &'static str, accepted: bool| {
            let expected = if accepted { Accepted } else { Rejected("REL-6", call) };
            programs.push((format!("{name}: {what}"), program(items, ty, given, &format!("  {call};\n")), expected));
        };
        case("used", UNLIKE, "differ(x: a[1_u64], y: b[1_u64])", true);
        case("used swapped", UNLIKE, "differ(x: b[1_u64], y: a[1_u64])", true);
        case("used at two elements", UNLIKE, "differ(x: a[1_u64], y: b[2_u64])", false);
        case("owed", UNLIKE, "each(a: a, b: b)", true);
        case("owed and swapped", UNLIKE, "each(a: b, b: a)", true);
        case(
            "owed past what holds",
            "requires forall unlike(k in 0_u64..3_u64): a[k] != b[k]",
            "each(a: a, b: b)",
            false,
        );
    }
    programs.push((
        "no variant".to_owned(),
        program(
            "fn never() -> r: unit pure contract {\n  requires 1_u64 <= 0_u64;\n} {\n  return unit;\n}\n\n",
            "Option<u32>",
            UNLIKE,
            "  let held = a[1_u64];\n  match held {\n    Some(value: v) => {\n    }\n    None() => {\n      never();\n    }\n  }\n",
        ),
        Rejected("REL-6", "never()"),
    ));
    let programs = programs.iter().map(|(name, items, expected)| (name.as_str(), items.clone(), *expected)).collect::<Vec<_>>();
    assert_verdicts(&programs);
}
