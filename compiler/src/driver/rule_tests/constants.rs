//! [CONST-2, STATE-2, STATE-3] reads of named constants, where the checker decides the function: a
//! constant subscript gives its element's value, any other subscript the bounds of every element,
//! and a contract reads the same version the body does.

use super::refusals::{assert_refused, module_verdict_of, verdict_of};

const TABLE: &str = "const table: Array<u64, 3> =[9_u64, 5_u64, 2_u64];\n\n";

const ROW: &str = "struct Row {\n  small: u64;\n}\n\n";

const READONLY_ROW: &str = "public struct Row {\n  public readonly small: u64;\n}\n\n";

const ROWS: &str = "const rows: Array<Row, 2> =[Row(small: 1_u64), Row(small: 4_u64)];\n\n";

fn assert_accepted(cases: &[(&str, String)]) {
    let missed = cases
        .iter()
        .filter_map(|(name, items)| {
            let (accepted, said) = verdict_of(items);
            (!accepted).then(|| format!("{name}: {said}"))
        })
        .collect::<Vec<_>>();
    assert!(missed.is_empty(), "not accepted by the checker:\n{}", missed.join("\n"));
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

/// [REL-2] a relation reads an element's field, at a call as a goal and at
/// the function's entry as a fact.
#[test]
fn a_relation_reads_an_elements_field() {
    let call = |x: u64| {
        format!(
            "{ROWS}fn need(i: u64, x: u64) -> result: unit pure contract {{\n  requires i < 2_u64;\n  requires x <= rows[i].small;\n}} {{\n  return unit;\n}}\n\nfn probe() -> result: unit pure {{\n  need(i: 1_u64, x: {x}_u64);\n  return unit;\n}}\n"
        )
    };
    let entry = |limit: u64| {
        format!(
            "{ROWS}fn below(x: u64) -> result: unit pure contract {{\n  requires x <= {limit}_u64;\n}} {{\n  return unit;\n}}\n\nfn probe(x: u64) -> result: unit pure contract {{\n  requires x <= rows[1_u64].small;\n}} {{\n  below(x: x);\n  return unit;\n}}\n"
        )
    };
    let mut wrong = Vec::new();
    for (name, items, valid) in [
        ("a goal of the one element", call(4), true),
        ("more than the one element", call(5), false),
        ("a fact of the one element", entry(4), true),
        ("less than the one element", entry(3), false),
    ] {
        let (accepted, said) = module_verdict_of(READONLY_ROW, &items);
        if accepted != valid || !said.contains(&format!("[Decided {{ accepted: {valid} }}]")) {
            wrong.push(format!("{name}: {said}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_subscript_into_a_constant_is_bounded_by_its_length() {
    let read = |bound: u64| {
        format!(
            "{ROW}{ROWS}fn probe(i: u64) -> result: u64 pure contract {{\n  requires i < {bound}_u64;\n}} {{\n  return rows[i].small;\n}}\n"
        )
    };
    assert_accepted(&[("within", read(2))]);
    assert_refused(&[("past the end", read(3))]);
    let (_, said) = verdict_of(&read(3));
    assert!(said.contains("OP-4"), "{said}");
}

/// A callee whose result `ensures` bounds by its const generic, and one
/// that requires that bound, both of the integer type `ty`.
fn bounded(ty: &str) -> String {
    format!(
        "fn clamp<const n: {ty}>(x: {ty}) -> result: {ty} pure contract {{\n  ensures result <= n;\n}} {{\n  if x <= n {{\n    return x;\n  }}\n  return n;\n}}\n\nfn need<const n: {ty}>(x: {ty}) -> result: unit pure contract {{\n  requires x <= n;\n}} {{\n  return unit;\n}}\n\n"
    )
}

/// `probe` bounds `x` by the const argument `given` and owes the bound
/// `owed`.
fn forwarded(ty: &str, generics: &str, given: &str, owed: &str) -> String {
    format!(
        "{}fn probe<{generics}>(x: {ty}) -> result: unit pure {{\n  let y = clamp::<{given}>(x: x);\n  need::<{owed}>(x: y);\n  return unit;\n}}\n",
        bounded(ty)
    )
}

/// [CONST-1] a quotient, a remainder and a product of two const generics are
/// each one value at the symbolic instance, and two of them are one value
/// exactly when their operation and ordered terms are the same.
#[test]
fn a_derived_const_argument_is_one_value_where_its_terms_are_the_same() {
    let (one, two) = ("const m: u64", "const m: u64, const k: u64");
    assert_accepted(&[
        ("a quotient", forwarded("u64", one, "m / 2", "m / 2")),
        ("a remainder", forwarded("u64", one, "m % 4", "m % 4")),
        ("a product", forwarded("u64", two, "m * k", "m * k")),
    ]);
    assert_refused(&[
        ("another divisor", forwarded("u64", one, "m / 2", "m / 3")),
        ("another operation", forwarded("u64", one, "m / 4", "m % 4")),
        ("a product and a quotient", forwarded("u64", two, "m * k", "m / k")),
    ]);
}

/// [CONST-1, MSR-6] the length an array's type writes and a const argument a
/// call writes are one value where they are the same expression: a bound by
/// the array's length serves a call that owes the bound by the argument.
#[test]
fn an_arrays_derived_length_is_the_const_argument_of_the_same_terms() {
    let measured = |generics: &str, length: &str, passed: &str| {
        format!(
            "fn take<const m: u64>(i: u64) -> result: unit pure contract {{\n  requires i <= m;\n}} {{\n  return unit;\n}}\n\nfn probe<{generics}>(rows: &Array<u64, {length}>, i: u64) -> result: unit pure contract {{\n  requires i <= rows^.len;\n}} {{\n  take::<{passed}>(i: i);\n  return unit;\n}}\n"
        )
    };
    let (one, two) = ("const n: u64", "const n: u64, const k: u64");
    assert_accepted(&[
        ("a quotient", measured(one, "n / 2", "n / 2")),
        ("a remainder", measured(one, "n % 8", "n % 8")),
        ("a product", measured(two, "n * k", "n * k")),
    ]);
    assert_refused(&[
        ("another divisor", measured(one, "n / 2", "n / 3")),
        ("another modulus", measured(one, "n % 8", "n % 7")),
        ("another operation", measured(two, "n * k", "n / k")),
    ]);
}

/// [CONST-1] the terms of a const argument have its parameter's type, so an
/// argument of a narrow type and the const generic it names are values of
/// that type, which a body that reads both meets.
#[test]
fn a_derived_const_argument_has_its_terms_type() {
    let reads = |given: &str, owed: &str| {
        forwarded("u8", "const m: u8", given, owed).replacen(
            "  let y = clamp",
            "  need::<m>(x: m);\n  let w = clamp::<m + 1>(x: m);\n  need::<m + 1>(x: w);\n  let y = clamp",
            1,
        )
    };
    assert_accepted(&[("a quotient", reads("m / 2", "m / 2")), ("a sum", reads("m + 1", "m + 1"))]);
    assert_refused(&[("another divisor", reads("m / 2", "m / 3"))]);
}

/// [DIAG-1] a payload spells a constant a call passes, and a read of a named
/// constant, as the source writes it, and no part of it in words.
#[test]
fn a_payload_spells_each_constant_as_written() {
    let need = |parameters: &str, requires: &str, items: &str, called: &str, call: &str| {
        format!(
            "{items}fn need({parameters}) -> result: unit pure contract {{\n  requires {requires};\n}} {{\n  return unit;\n}}\n\nfn probe({called}) -> result: unit pure {{\n  need({call});\n  return unit;\n}}\n"
        )
    };
    let half = "const half: f64 = 2.5_f64;\n\n";
    let narrow = "cvt.defined::<f64, u8>(x)";
    let rows = "i < 2_u64;\n  requires x <= rows[i].small";
    let cases = [
        ("a float", need("x: f64", narrow, "", "", "x: 2.5_f64"), "cvt.defined::<f64, u8>(2.5_f64)"),
        ("a named float", need("x: f64", narrow, half, "", "x: half"), "cvt.defined::<f64, u8>(half)"),
        ("a negative integer", need("b: i64, x: i64", "b == x", "", "x: i64", "b: -3_i64, x: x"), "x == -3_i64"),
        (
            "a truth value",
            need("b: Bool, x: Bool", "b == x", "", "x: Bool", "b: yes, x: x")
                .replace("  need(b", "  let yes = True();\n  need(b"),
            "x",
        ),
        (
            "a named constant's element",
            need("i: u64, x: u64", rows, ROWS, "x: u64", "i: 1_u64, x: x"),
            "x <= rows[1_u64].small",
        ),
    ];
    let mut wrong = Vec::new();
    for (name, items, spelled) in cases {
        let (accepted, said) =
            if items.contains(ROWS) { module_verdict_of(READONLY_ROW, &items) } else { verdict_of(&items) };
        let mut lines = said.lines().filter(|line| line.starts_with("  instance: "));
        if accepted || lines.next() != Some(&format!("  instance: {spelled}")) || said.contains('\u{2039}') {
            wrong.push(format!("{name}: {said}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-4, CALL-6] a constant subscript of a callee's requirement is that
/// position at the call.
#[test]
fn a_requirement_below_a_constant_subscript_is_judged_at_the_call() {
    let call = |tested: &str| {
        format!(
            "fn need(rows: &[Slots<u8, 8>]) -> result: unit pure contract {{\n  requires rows^.len >= 3_u64;\n  requires rows^[2_u64].len >= 1_u64;\n}} {{\n  return unit;\n}}\n\nfn probe(rows: &[Slots<u8, 8>]) -> result: unit reads(rows) contract {{\n  requires rows^.len >= 3_u64;\n}} {{\n  if rows^[{tested}].len >= 1_u64 {{\n    need(rows: rows);\n  }}\n  return unit;\n}}\n"
        )
    };
    assert_accepted(&[("the same position", call("2_u64"))]);
    assert_refused(&[("another position", call("1_u64"))]);
}

/// [REL-5, DIAG-5] a condition tests the value, while a clause names its
/// variant. A loop can state a fact about an outer binding, but a binding
/// introduced by the loop body is out of scope at the header.
#[test]
fn a_truth_values_test_names_its_variant_in_a_relation() {
    let program = |ty: &str, picked: &str, fixed: &str| {
        format!(
            "fn need(a: {ty}, b: {ty}) -> result: unit pure contract {{\n  requires a == b;\n}} {{\n  return unit;\n}}\n\nfn pick(i: u64) -> result: {ty} pure {{\n  let picked = {picked};\n  return picked;\n}}\n\nfn probe(n: u64) -> result: unit pure {{\n  let fixed = {fixed};\n  for (i in 0_u64..n) {{\n    let x = pick(i: i);\n    need(a: x, b: fixed);\n  }}\n  return unit;\n}}\n"
        )
    };
    let routes = [
        "add `requires",
        "add an invariant that gives",
        "add an `ensures` to `pick`",
        "guard `need(a: x, b: fixed)`",
    ];
    for items in [program("Bool", "i < 3_u64", "False()"), program("u64", "i", "3_u64")] {
        let (accepted, said) = verdict_of(&items);
        assert!(!accepted && said.contains("\n  disposition: Unproved\n"), "{said}");
        assert_eq!(routes.map(|route| said.contains(route)), [false, false, true, true], "{said}");
        let outer = items.replace(
            "  for (i in 0_u64..n) {\n    let x = pick(i: i);",
            "  let x = pick(i: n);\n  for (i in 0_u64..n) {",
        );
        let (accepted, said) = verdict_of(&outer);
        assert!(!accepted && said.contains("\n  disposition: Unproved\n"), "{said}");
        assert_eq!(routes.map(|route| said.contains(route)), [false, true, true, true], "{said}");
    }

    let need = "fn need(a: Bool, b: Bool) -> result: unit pure contract {\n  requires a == b;\n} {\n  return unit;\n}\n\n";
    let items = format!("{need}fn probe(n: u64) -> result: unit pure {{\n  let x = True();\n  let on = True();\n  for (i in 0_u64..n) {{\n    need(a: x, b: on);\n    set x = True();\n  }}\n  return unit;\n}}\n");
    let (accepted, said) = verdict_of(&items);
    assert!(!accepted && said.contains("add an invariant that gives `x is True`") && said.contains("with `if x { ... }`"), "{said}");
    let pick = format!("{need}fn pick() -> result: Bool pure {{\n  return True();\n}}\n\nfn probe() -> result: unit pure {{\n  let x = pick();\n  let on = True();\n  need(a: x, b: on);\n  return unit;\n}}\n");
    let (accepted, said) = verdict_of(&pick);
    assert!(!accepted && said.contains("add an `ensures` to `pick` that gives what `x is True` needs"), "{said}");
    assert_accepted(&[
        ("loop", items.replace("for (i in 0_u64..n)", "for (\n    i in 0_u64..n,\n    invariant ready: x is True\n  )")),
        ("guard", items.replace("    need(a: x, b: on);", "    if x {\n      need(a: x, b: on);\n    }")),
        ("result", pick.replace("result: Bool pure {", "result: Bool pure contract {\n  ensures result is True;\n} {")),
    ]);
}
