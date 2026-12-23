//! [REL-1, REL-2, REL-5] what a contract may write of a truth value: an
//! operation's result needs `is`, a domain query is a relation already, and a
//! relation is no side of an equality.

use super::{assert_accepted, rejected};
use crate::RuleSet;

fn probe(contract: &str) -> String {
    format!(
        "fn probe(v: f64, flag: Bool, other: Bool, x: u64, y: u64) -> result: u64 pure contract {{\n{contract}}} {{\n  return 0_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

/// Both rule sets' verdicts of a contract the draft's rules do not form: the
/// active rules accept it, and the draft refuses it at `form` for `reason`,
/// with no repair.
fn refused_by_the_draft_alone(contract: &str, condition: u32, reason: &str, form: &str) {
    let source = probe(contract);
    assert_accepted(&source, RuleSet::Active);
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-5"), "{contract}{failure}");
    let text = format!("{failure}\n");
    assert!(text.contains(&format!("\n  condition: {condition}\n  reason: {reason}\n")), "{text}");
    assert!(!text.contains("mechanical_fix"), "{text}");
    assert_eq!(cited, form, "{contract}{text}");
}

/// [REL-2] the result of a float comparison is a truth value like a `Bool`
/// parameter's, so written alone it is no relation, as a clause, as a truth
/// row's operand or through a definition's name.
#[test]
fn draft_rules_refuse_a_bare_float_comparison() {
    for (contract, form) in [
        ("  requires fge(v, 0.0_f64);\n", "fge(v, 0.0_f64)"),
        ("  define ok = fge(v, 0.0_f64);\n  requires ok;\n", "ok"),
        ("  define ok = fge(v, 0.0_f64);\n  define off = bnot(ok);\n  requires off;\n", "ok"),
    ] {
        refused_by_the_draft_alone(contract, 1, "BareTruth", form);
    }
}

/// [REL-1, OP-16] two truth values of type `Bool` compare, an operation's
/// result among them.
#[test]
fn draft_rules_compare_a_float_comparisons_result_with_a_bool() {
    for contract in [
        "  requires fge(v, 0.0_f64) == flag;\n",
        "  requires fge(v, 0.0_f64) != flag;\n",
        "  requires flag != other;\n",
    ] {
        assert_accepted(&probe(contract), RuleSet::Draft);
    }
}

/// [REL-1, OP-17] a domain query is a relation written alone.
#[test]
fn draft_rules_take_a_domain_query_as_a_relation() {
    for contract in [
        "  requires cvt.defined::<f64, u8>(v);\n",
        "  define fits = cvt.defined::<f64, u8>(v);\n  requires fits;\n",
        "  define fits = cvt.defined::<f64, u8>(v);\n  define off = bnot(fits);\n  requires off;\n",
    ] {
        assert_accepted(&probe(contract), RuleSet::Draft);
    }
}

/// [REL-2, REL-5] a relation is no value, so `==` and `!=` take none: a
/// comparison and a domain query are relations.
#[test]
fn draft_rules_refuse_a_relation_as_a_side_of_an_equality() {
    for (contract, form) in [
        ("  define below = x < y;\n  requires below == flag;\n", "below == flag"),
        ("  define below = x < y;\n  requires below != flag;\n", "below != flag"),
        ("  define below = x < y;\n  define above = x > y;\n  requires below == above;\n", "below == above"),
        ("  define below = x < y;\n  define same = flag == below;\n  requires same;\n", "flag == below"),
        ("  requires cvt.defined::<f64, u8>(v) == flag;\n", "cvt.defined::<f64, u8>(v) == flag"),
    ] {
        refused_by_the_draft_alone(contract, 1, "RelationAsValue", form);
    }
}

/// [REL-2, REL-5] a domain query's result is no value of a relation, so a
/// variant atom has no such operand. The active grammar admits `is` in a
/// range clause alone.
#[test]
fn draft_rules_refuse_a_domain_query_as_a_variant_atoms_operand() {
    let source = probe(
        "  define fits = cvt.defined::<f64, u8>(v);\n  requires forall near(q in 0_u64..4_u64) when fits is True: q <= 4_u64;\n",
    );
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
    assert!(format!("{failure}\n").contains("\n  condition: 2\n  reason: NotAVariant\n"), "{failure}");
    assert_eq!(cited, "fits is True", "{failure}");
}

/// [REL-2, REL-5] an operation's result is a value a guard's variant atom may
/// test, and condition 5 keys the variant by that value as it is written: one
/// comparison cannot be both true and not, and two comparisons can.
#[test]
fn draft_rules_test_a_float_comparisons_result_in_a_guard() {
    let near = |guards: &str| {
        probe(&format!(
            "  define ok = fge(v, 0.0_f64);\n  define again = fge(v, 0.0_f64);\n  define high = fge(v, 1.0_f64);\n  requires forall near(q in 0_u64..4_u64) when {guards};\n"
        ))
    };
    assert_accepted(&near("ok is True: q <= x"), RuleSet::Draft);
    assert_accepted(&near("ok is not True: high is True"), RuleSet::Draft);
    for conclusion in ["ok", "again"] {
        let source = near(&format!("ok is not True: {conclusion} is True"));
        let (failure, _) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
        assert!(format!("{failure}\n").contains("\n  condition: 5\n  reason: ConflictingVariants\n"), "{failure}");
    }
}
