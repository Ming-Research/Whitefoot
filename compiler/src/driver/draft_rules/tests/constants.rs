//! [CONST-2, STATE-2, STATE-3] reads of named constants under the draft's
//! rules, where the new checker decides the function: a constant subscript
//! gives its element's value, any other subscript the bounds of every
//! element, and a contract reads the same version the body does.

use super::refusals::{assert_refused, verdict_of};

const TABLE: &str = "const table: Array<u64, 3> =[9_u64, 5_u64, 2_u64];\n\n";

const ROWS: &str = "struct Row {\n  readonly small: u64;\n}\n\nconst rows: Array<Row, 2> =[Row(small: 1_u64), Row(small: 4_u64)];\n\n";

fn assert_accepted(cases: &[(&str, String)]) {
    let missed = cases
        .iter()
        .filter_map(|(name, items)| {
            let (accepted, said) = verdict_of(items);
            (!accepted).then(|| format!("{name}: {said}"))
        })
        .collect::<Vec<_>>();
    assert!(missed.is_empty(), "not accepted by the new checker:\n{}", missed.join("\n"));
}

/// A body that reads `table` at `index` and owes `floor <= x <= limit`.
fn element(requires: &str, index: &str, floor: u64, limit: u64) -> String {
    format!(
        "{TABLE}fn probe(i: u64) -> result: unit pure contract {{\n  requires {requires};\n}} {{\n  let x = table[{index}];\n  at_least_u(value: x, floor: {floor}_u64);\n  at_most_u(value: x, limit: {limit}_u64);\n  return unit;\n}}\n"
    )
}

#[test]
fn an_element_lies_in_the_bounds_of_the_positions_its_subscript_may_select() {
    assert_accepted(&[
        ("the one element", element("i < 3_u64", "1_u64", 5, 5)),
        ("every element", element("i < 3_u64", "i", 2, 9)),
    ]);
    assert_refused(&[
        ("below the one element", element("i < 3_u64", "1_u64", 5, 4)),
        ("above the one element", element("i < 3_u64", "1_u64", 6, 5)),
        ("a bound of all but the greatest element", element("i < 3_u64", "i", 2, 8)),
        ("a bound of all but the least element", element("i < 3_u64", "i", 3, 9)),
        ("past the end", element("i < 4_u64", "i", 2, 9)),
    ]);
}

/// [DER-1] two reads of the one version are one value where their
/// subscripts agree.
#[test]
fn reads_whose_subscripts_agree_are_one_value() {
    let compared = |requires: &str| {
        format!(
            "{TABLE}fn probe(i: u64) -> result: unit pure contract {{\n  requires {requires};\n}} {{\n  let a = table[1_u64];\n  let b = table[i];\n  at_most_u(value: a, limit: b);\n  at_most_u(value: b, limit: a);\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[("the subscripts agree", compared("i == 1_u64"))]);
    assert_refused(&[("the subscripts may differ", compared("i < 3_u64"))]);
}

#[test]
fn a_requirement_reads_a_constants_length() {
    let entry = |requires: &str| {
        format!("{TABLE}fn probe(i: u64) -> result: u64 pure contract {{\n  requires {requires};\n}} {{\n  return table[i];\n}}\n")
    };
    let call = |bound: u64| {
        format!(
            "{TABLE}fn need(i: u64) -> result: unit pure contract {{\n  requires i < table.len;\n}} {{\n  return unit;\n}}\n\nfn probe(i: u64) -> result: unit pure contract {{\n  requires i < {bound}_u64;\n}} {{\n  need(i: i);\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[("at entry", entry("i < table.len")), ("at a call", call(3))]);
    assert_refused(&[("at entry", entry("i <= table.len")), ("at a call", call(4))]);
}

/// [REL-2] a relation reads an element's `readonly` field, at entry as a
/// fact and at a call as a goal.
#[test]
fn a_relation_reads_an_elements_readonly_field() {
    let entry = |limit: u64| {
        format!(
            "{ROWS}fn probe(i: u64, x: u64) -> result: unit pure contract {{\n  requires i < 2_u64;\n  requires x <= rows[i].small;\n}} {{\n  at_most_u(value: x, limit: {limit}_u64);\n  return unit;\n}}\n"
        )
    };
    let call = |x: u64| {
        format!(
            "{ROWS}fn need(i: u64, x: u64) -> result: unit pure contract {{\n  requires i < 2_u64;\n  requires x <= rows[i].small;\n}} {{\n  return unit;\n}}\n\nfn probe() -> result: unit pure {{\n  need(i: 1_u64, x: {x}_u64);\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[("a fact of every element", entry(4)), ("a goal of the one element", call(4))]);
    assert_refused(&[("a fact of every element", entry(3)), ("a goal of the one element", call(5))]);
}

#[test]
fn a_subscript_into_a_constant_is_bounded_by_its_length() {
    let read = |bound: u64| {
        format!(
            "{ROWS}fn probe(i: u64) -> result: u64 pure contract {{\n  requires i < {bound}_u64;\n}} {{\n  return rows[i].small;\n}}\n"
        )
    };
    assert_accepted(&[("within", read(2))]);
    assert_refused(&[("past the end", read(3))]);
    let (_, said) = verdict_of(&read(3));
    assert!(said.contains("OP-4"), "{said}");
}
