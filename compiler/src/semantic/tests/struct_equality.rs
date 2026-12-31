//! [STATE-1, DER-1] what a struct's, an enum's or an array's equality gives.

use super::assert_rule_at;
use super::judged::accepted;

const TYPES: &str = "struct FieldLeaf {\n  count: u8;\n  ready: Bool;\n}\n\nstruct FieldRoot {\n  first: FieldLeaf;\n  tail: u8;\n}\n\n";
const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The `else` arm holding `statements`, or none where there is none to hold.
fn otherwise(statements: &str) -> String {
    if statements.is_empty() {
        String::new()
    } else {
        format!(" else {{\n{statements}  }}")
    }
}

#[test]
fn a_true_struct_equality_gives_each_field_and_a_disequality_none() {
    let source = |condition: &str, origin: &str, equal: &str, unequal: &str| {
        let otherwise = otherwise(unequal);
        format!(
            "{TYPES}fn need(x: u8, y: u8, p: Bool, q: Bool) -> result: unit pure contract {{\n  requires x == y;\n  requires p == q;\n}} {{\n  return unit;\n}}\n\nfn probe(a: &FieldRoot, b: &FieldRoot) -> result: unit reads(a), reads(b) {{\n{origin}  if {condition} {{\n{equal}  }}{otherwise}\n  return unit;\n}}\n\n{MAIN}"
        )
    };
    let calls = "    need(x: a^.first.count, y: b^.first.count, p: a^.first.ready, q: b^.first.ready);\n    need(x: a^.tail, y: b^.tail, p: a^.first.ready, q: b^.first.ready);\n";
    for operator in ["==", "!="] {
        let comparison = format!("a^ {operator} b^");
        for (condition, origin) in [
            (comparison.as_str(), String::new()),
            ("condition", format!("  let condition = {comparison};\n")),
        ] {
            let on = |equal: bool| {
                if equal == (operator == "==") {
                    [calls, ""]
                } else {
                    ["", calls]
                }
            };
            let [holds, fails] = on(true);
            accepted(source(condition, &origin, holds, fails).as_bytes());
            let [holds, fails] = on(false);
            assert_rule_at(
                source(condition, &origin, holds, fails).as_bytes(),
                crate::SemanticRule::Rel6,
                "need(x: a^.first.count, y: b^.first.count, p: a^.first.ready, q: b^.first.ready)",
            );
        }
    }
}

#[test]
fn signed_struct_reconstruction_uses_all_positive_or_any_negative_field() {
    for requirement in [
        "  requires a == b;",
        "  define comparison = a != b;\n  requires bnot(comparison);",
    ] {
        let source = format!(
            "{TYPES}fn need(a: FieldRoot, b: FieldRoot) -> result: unit pure contract {{\n{requirement}\n}} {{\n  return unit;\n}}\n\nfn probe(a: FieldRoot, b: FieldRoot) -> result: unit pure {{\n  if a.first.count == b.first.count {{\n    if a.first.ready == b.first.ready {{\n      if a.tail == b.tail {{\n        need(a: a, b: b);\n      }}\n    }}\n  }}\n  return unit;\n}}\n\n{MAIN}"
        );
        accepted(source.as_bytes());
        let missing = source.replace(
            "      if a.tail == b.tail {\n        need(a: a, b: b);\n      }\n",
            "      need(a: a, b: b);\n",
        );
        assert_rule_at(
            missing.as_bytes(),
            crate::SemanticRule::Rel6,
            "need(a: a, b: b)",
        );
    }
    for requirement in [
        "  requires a != b;",
        "  define comparison = a == b;\n  requires bnot(comparison);",
    ] {
        let source = format!(
            "{TYPES}fn need(a: FieldRoot, b: FieldRoot) -> result: unit pure contract {{\n{requirement}\n}} {{\n  return unit;\n}}\n\nfn probe(a: FieldRoot, b: FieldRoot) -> result: unit pure {{\n  if a.first.count != b.first.count {{\n    need(a: a, b: b);\n  }}\n  return unit;\n}}\n\n{MAIN}"
        );
        accepted(source.as_bytes());
    }
}

#[test]
fn an_enum_or_array_equality_gives_itself_on_its_true_edge_alone() {
    for ty in ["Option<u8>", "Array<u8, 2>"] {
        for operator in ["==", "!="] {
            let source = |equal: &str, unequal: &str| {
                let otherwise = otherwise(unequal);
                format!(
                    "fn need(a: {ty}, b: {ty}) -> result: unit pure contract {{\n  requires a == b;\n}} {{\n  return unit;\n}}\n\nfn probe(a: {ty}, b: {ty}) -> result: unit pure {{\n  if a {operator} b {{\n{equal}  }}{otherwise}\n  return unit;\n}}\n\n{MAIN}"
                )
            };
            let call = "    need(a: a, b: b);\n";
            let [holds, fails] = if operator == "==" {
                [call, ""]
            } else {
                ["", call]
            };
            accepted(source(holds, fails).as_bytes());
            assert_rule_at(
                source(fails, holds).as_bytes(),
                crate::SemanticRule::Rel6,
                "need(a: a, b: b)",
            );
        }
    }
}

#[test]
fn struct_requirement_fields_supply_the_exact_operation_domain() {
    let source =
        include_str!("../../../../tests/conformance/cases/ent3-pos-struct-equality-fields.wf");
    accepted(source.as_bytes());
}
