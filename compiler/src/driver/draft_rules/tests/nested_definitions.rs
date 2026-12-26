//! [REL-1, REL-4, REL-6] contract definitions whose value is read below a
//! nested subscript, which the active formation stops at. A clause that names
//! one reads the place as written there, so both subscripts are owed defined
//! where the clause is, and a function the active checker would have to speak
//! for stops at the definition.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use super::nested_subscripts::undecided;
use super::{MAIN, judge, span};
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::{CompilationFailureKind, RuleSet};

const HEAD: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64, v: &[u8]";
const INNER: &str = "  requires i < b^.len;\n";
const OUTER: &str = "  requires b^[i].len < a^.len;\n";
const WIDTH: &str = "  define width = a^[b^[i].len].len;\n";
const ENDS: &str = "  requires forall small(k in 0_u64..width) when k < v^.len: v^[k] <= 3_u8;\n";

/// `name` over [`HEAD`] with `contract`, returning 0.
fn declared(name: &str, contract: &str) -> String {
    format!("fn {name}({HEAD}) -> r: u64 pure contract {{\n{contract}}} {{\n  return 0_u64;\n}}\n")
}

/// Each clause that names the definition, with its control where the outer
/// subscript has no bound.
#[test]
fn a_clause_reads_a_nested_subscript_through_its_definition() {
    let mut programs: Vec<(&str, String, Expected)> = Vec::new();
    for (name, clause, owed) in [
        ("a requirement", "  requires width <= 3_u64;\n", true),
        ("a requirement of a computed value", "  requires width + 1_u64 <= 4_u64;\n", true),
        ("a postcondition", "  ensures r <= width;\n", true),
        ("a range's end", ENDS, true),
        ("a postcondition's range", "  ensures forall small(k in 0_u64..r) when k < width: k < 9_u64;\n", false),
    ] {
        programs.push((name, declared("probe", &format!("{WIDTH}{INNER}{OUTER}{clause}")), Accepted));
        if owed {
            programs.push((name, declared("probe", &format!("{WIDTH}{INNER}{clause}")), Rejected("REL-6", "")));
        }
    }
    let chain = "  define width = a^[b^[i].len].len;\n  define more = width + 1_u64;\n";
    programs.push((
        "a definition of the definition",
        declared("probe", &format!("{chain}{INNER}{OUTER}  requires more <= 4_u64;\n")),
        Accepted,
    ));
    programs.push((
        "a definition no clause names",
        declared("probe", &format!("{WIDTH}{INNER}{OUTER}")),
        Accepted,
    ));
    programs.push((
        "a result above the definition",
        declared("probe", &format!("{WIDTH}{INNER}{OUTER}  ensures r <= width;\n")).replace("return 0_u64", "return 1_u64"),
        Rejected("REL-6", ""),
    ));
    assert_verdicts(&programs);
}

/// [REL-3] the requirement's instance at a call is owed as if the place were
/// written in it.
#[test]
fn a_call_owes_a_requirement_that_names_a_nested_definition() {
    let source = |most: &str| {
        format!(
            "{}\nfn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], v: &[u8]) -> r: u64 reads(a), reads(b) {{\n  if 0_u64 < b^.len {{\n    let at = b^[0_u64].len;\n    if at < a^.len {{\n      if a^[at].len <= {most} {{\n        return narrow(a: a, b: b, i: 0_u64, v: v);\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n",
            declared("narrow", &format!("{WIDTH}{INNER}{OUTER}  requires width <= 3_u64;\n"))
        )
    };
    assert_verdicts(&[
        ("a tested length", source("3_u64"), Accepted),
        ("a longer one", source("4_u64"), Rejected("REL-6", "")),
    ]);
}

/// The stop is the definition's where one clause or none names it, and every
/// clause that names it is one the active checker did not judge.
#[test]
fn a_function_kept_on_the_active_verdict_stops_at_a_nested_definition() {
    for clause in ["", "  requires width <= 3_u64;\n", "  ensures r <= width;\n", ENDS] {
        let source = undecided(&declared("probe", &format!("{WIDTH}{INNER}{OUTER}{clause}"))) + MAIN;
        let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
        let failure = verdict.expect_err(&source);
        assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
        assert!(
            made.iter().any(|(name, decision)| name.starts_with("probe") && matches!(decision, Decision::Kept { .. })),
            "{source}{made:?}"
        );
    }
    let source = undecided(&declared("probe", &format!("{INNER}{OUTER}"))) + MAIN;
    let verdict = judge(&source, RuleSet::Draft);
    assert!(verdict.is_ok(), "{source}{verdict:?}");
}

/// [REL-1, OP-7, OP-17] a definition over a nested definition is judged as one over
/// a plain one is, by the same rule at the same operation or operand,
/// whether a requirement, a postcondition or no clause names it.
#[test]
fn a_row_over_a_nested_definition_is_typed() {
    const PLAIN: &str = "a^[i].len";
    const READ: &str = "a^[b^[i].len].len";
    let mut wrong = Vec::new();
    let mut verify = |contract: &str, expected: Option<(&str, &str)>| {
        let source = declared("probe", contract) + MAIN;
        let verdict = judge(&source, RuleSet::Draft);
        let right = match (&verdict, expected) {
            (Ok(()), None) => true,
            (Err(failure), Some((rule, cited))) => {
                failure.rule_id() == Some(rule) && failure.source_coordinate().is_some() && &source[span(failure)] == cited
            }
            _ => false,
        };
        if !right {
            wrong.push(format!("expected {expected:?}: {verdict:?}\n{source}"));
        }
    };
    let bounds = format!("{INNER}{OUTER}  requires i < a^.len;\n");
    for (value, expected) in [
        ("iand(width, 1_u64)", None),
        ("iand(width, 1_u8)", Some(("TYPE-5", "1_u8"))),
        ("width + 1_u64", None),
        // No infix operator of a relation, whatever its operands [REL-1].
        ("width +wrap 1_u64", Some(("FN-8", "define bad = width +wrap 1_u64;"))),
        ("width +sat 1_u8", Some(("FN-8", "define bad = width +sat 1_u8;"))),
        ("ishl.wrap(width, 1_u32)", None),
        ("ishl.wrap(width, 1_u64)", Some(("TYPE-5", "1_u64"))),
        ("cvt.wrap::<u64, u8>(width)", None),
        ("cvt.wrap::<u32, u8>(width)", Some(("TYPE-5", "width"))),
        ("reinterpret::<u64, i64>(width)", None),
        ("reinterpret::<u64, i32>(width)", Some(("OP-1", "reinterpret::<u64, i32>(width)"))),
        ("ineg.wrap(width)", Some(("OP-1", "ineg.wrap(width)"))),
        ("fneg(width)", Some(("OP-1", "fneg(width)"))),
        ("iand(width)", Some(("OP-1", "iand(width)"))),
        ("iand(width, 1_u64, 2_u64)", Some(("OP-1", "2_u64"))),
    ] {
        for width in [PLAIN, READ] {
            verify(&format!("  define width = {width};\n  define bad = {value};\n{bounds}"), expected);
        }
    }
    // The active formation refuses the result of an operation in a
    // postcondition over a plain read [FN-9], so a well-typed one is judged
    // over the nested read alone.
    for (operand, expected) in [("1_u64", None), ("1_u8", Some(("TYPE-5", "1_u8")))] {
        for (clause, width) in [("requires bad <= 3_u64", PLAIN), ("requires bad <= 3_u64", READ), ("ensures r <= bad", READ)] {
            let defined = format!("  define width = {width};\n  define bad = iand(width, {operand});\n");
            verify(&format!("{defined}{bounds}  {clause};\n"), expected);
        }
    }
    // Written in the clause itself, where the relation's own formation
    // judges the operand.
    for (clause, read) in [("requires", PLAIN), ("requires", READ), ("ensures", READ)] {
        verify(&format!("{bounds}  {clause} 0_u64 <= iand({read}, 3_u64);\n"), None);
        verify(&format!("{bounds}  {clause} 0_u64 <= iand({read}, 3_u8);\n"), Some(("TYPE-5", "3_u8")));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The active rules have no other judge, so each of these stops.
#[test]
fn the_active_rules_stop_at_a_nested_definition() {
    for clause in ["", "  requires width <= 3_u64;\n", "  ensures r <= width;\n"] {
        let source = declared("probe", &format!("{WIDTH}{INNER}{OUTER}{clause}")) + MAIN;
        let failure = judge(&source, RuleSet::Active).expect_err(&source);
        assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
    }
}
