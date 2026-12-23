//! [REL-1, REL-4, REL-6] contract definitions whose value is read below a
//! nested subscript, which the active formation stops at. A clause that names
//! one reads the place as written there, so both subscripts are owed defined
//! where the clause is, and a function the active checker would have to speak
//! for stops at the definition.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::{CompilationFailureKind, RuleSet};

const HEAD: &str = "a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64, v: &[u8]";
const INNER: &str = "  requires i < b^.len;\n";
const OUTER: &str = "  requires b^[i].len < a^.len;\n";
const WIDTH: &str = "  define width = a^[b^[i].len].len;\n";
const ENDS: &str = "  requires forall small(k in 0_u64..width) when k < v^.len: v^[k] <= 3_u8;\n";
const SPAN: &str = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";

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
        let own = declared("probe", &format!("{WIDTH}{INNER}{OUTER}{clause}")).replace("probe(", "probe(kept: Span, ");
        let source = format!("{SPAN}{own}{}", super::MAIN);
        let (verdict, made) = decisions(|| super::judge(&source, RuleSet::Draft));
        let failure = verdict.expect_err(&source);
        assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
        assert!(
            made.iter().any(|(name, decision)| name.starts_with("probe") && matches!(decision, Decision::Kept { .. })),
            "{source}{made:?}"
        );
    }
    let plain = declared("probe", &format!("{INNER}{OUTER}")).replace("probe(", "probe(kept: Span, ");
    let source = format!("{SPAN}{plain}{}", super::MAIN);
    let verdict = super::judge(&source, RuleSet::Draft);
    assert!(verdict.is_ok(), "{source}{verdict:?}");
}

/// The active rules have no other judge, so each of these stops.
#[test]
fn the_active_rules_stop_at_a_nested_definition() {
    for clause in ["", "  requires width <= 3_u64;\n", "  ensures r <= width;\n"] {
        let source = declared("probe", &format!("{WIDTH}{INNER}{OUTER}{clause}")) + super::MAIN;
        let failure = super::judge(&source, RuleSet::Active).expect_err(&source);
        assert_eq!(failure.kind(), CompilationFailureKind::Unsupported, "{source}{failure}");
    }
}
