//! What the new checker's own records give where the walk leaves one without
//! an answer: a failure of the compiler, for each kind of record and each
//! place that reads the answers, and never an accepted program. No source
//! makes the walk pass a record over, so the answers are withheld here.

use super::{MAIN, judge};
use crate::semantic::withheld::{OwnKind, withholding};
use crate::{CompilationFailureKind, RuleSet};

const TABLE: &str = "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\n";
const LOW: &str = "forall low(j in 0_u64..4_u64): rows^[j] <= 7_u64";
/// The same clause under another name, for a scope that has [`LOW`].
const STILL: &str = "forall still(j in 0_u64..4_u64): rows^[j] <= 7_u64";

/// `probe` with `parameters`, `clauses` and `body`.
fn probe(parameters: &str, clauses: &str, body: &str) -> String {
    let contract = if clauses.is_empty() { String::new() } else { format!(" contract {{\n{clauses}}}") };
    format!("fn probe({parameters}) -> r: unit pure{contract} {{\n{body}  return unit;\n}}\n")
}

/// Holds each `(name, items, kinds)`: accepted with every answer, and a
/// failure of the compiler with those of one of `kinds` withheld.
#[track_caller]
fn hold(cases: &[(&str, String, &[OwnKind])]) {
    let mut wrong = Vec::new();
    for (name, items, kinds) in cases {
        let source = format!("{TABLE}{items}{MAIN}");
        if let Err(failure) = judge(&source, RuleSet::Draft) {
            wrong.push(format!("== {name}: expected acceptance, got {failure}"));
        }
        for kind in *kinds {
            let verdict = withholding(*kind, || judge(&source, RuleSet::Draft));
            let failed = verdict.as_ref().is_err_and(|failure| failure.kind() == CompilationFailureKind::Compiler);
            if !failed {
                let text = verdict.map_err(|failure| failure.to_string());
                wrong.push(format!("== {name} without its {kind:?} answers: {text:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [STATE-1, REL-3] a body whose requirements no caller can meet is lowered
/// to no code under the draft's rules: the new checker says that its entry is
/// contradictory. The same body with requirements one caller can meet keeps
/// its call.
#[test]
fn a_body_with_a_contradictory_entry_is_lowered_to_no_code() {
    let body = |second: &str| {
        let source = format!(
            "fn child() -> result: unit pure {{\n  return unit;\n}}\n\nfn probe(value: i32) -> result: unit pure contract {{\n  requires value >= 0_i32;\n  requires {second};\n}} {{\n  child();\n  return unit;\n}}\n{MAIN}"
        );
        let inputs = [crate::SourceInput::new("draft.wf", source.as_bytes())];
        let module = super::super::compile_under(&inputs, crate::CompilerLimits::default(), RuleSet::Draft)
            .unwrap_or_else(|failure| panic!("{failure}"))
            .into_string();
        let definition = module.split("\ndefine ").find(|definition| definition.lines().next().is_some_and(|head| head.contains("@wf_probe")));
        definition.expect("the function is defined").split("\n}").next().unwrap_or_default().to_owned()
    };
    let (met, unmet) = (body("value <= 9_i32"), body("value < 0_i32"));
    assert!(met.contains("@wf_child"), "{met}");
    assert!(unmet.contains("unreachable") && !unmet.contains("@wf_child"), "{unmet}");
}

/// [REL-3, REL-4, REL-6, INV-2, STATE-5] an obligation of a function's own
/// body, of each kind.
#[test]
fn a_function_with_an_unanswered_record_is_never_accepted() {
    let rows = "rows: &Array<u64, 4>";
    let need = format!("fn need({rows}) -> r: unit pure contract {{\n  requires {LOW};\n}} {{\n  return unit;\n}}\n\n");
    let below = "fn below(n: u64) -> r: unit pure contract {\n  requires n <= table[1_u64];\n} {\n  return unit;\n}\n\n";
    let header = |clause: &str| format!("  let x = 5_u64;\n  for (\n    i in 0_u64..3_u64,\n    invariant {clause}\n  ) {{\n  }}\n");
    hold(&[
        (
            "a type's invariant",
            "struct Few {\n  value: u64;\n  invariant few(v): v.value <= 9_u64;\n}\n\nfn probe() -> r: Few pure {\n  return Few(value: 5_u64);\n}\n".to_owned(),
            &[OwnKind::CarriedInvariant],
        ),
        (
            "a requirement's ranges",
            probe(rows, "  requires forall low(j in 0_u64..table[2_u64]): rows^[j] <= 3_u64;\n", ""),
            &[OwnKind::RangeEndpoints],
        ),
        (
            "a callee's range requirement",
            format!("{need}{}", probe(rows, &format!("  requires {LOW};\n"), "  need(rows: rows);\n")),
            &[OwnKind::RangeRequirement],
        ),
        (
            "a range header invariant",
            probe(rows, &format!("  requires {LOW};\n"), &header(STILL)),
            &[OwnKind::RangeHeaderInvariant],
        ),
        (
            "a range postcondition",
            probe(rows, &format!("  requires {LOW};\n  ensures {STILL};\n"), ""),
            &[OwnKind::RangePostcondition],
        ),
        (
            "a requirement of a new form",
            format!("{below}{}", probe("", "", "  below(n: 5_u64);\n")),
            &[OwnKind::MovedRequirementReads, OwnKind::MovedRequirement],
        ),
        (
            "a postcondition of a new form",
            "fn probe() -> r: u64 pure contract {\n  ensures r <= table[1_u64];\n} {\n  return 5_u64;\n}\n".to_owned(),
            &[OwnKind::MovedPostconditionReads, OwnKind::MovedPostcondition],
        ),
        (
            "a header invariant of a new form",
            probe("", "", &header("low: x <= table[1_u64]")),
            &[OwnKind::MovedHeaderReads, OwnKind::MovedHeaderInvariant],
        ),
        (
            "a local invariant of a new form",
            probe("", "", "  let x = 5_u64;\n  invariant low: x <= table[1_u64];\n"),
            &[OwnKind::MovedLocalReads],
        ),
    ]);
}

/// [REL-3, REL-4, REL-6] the declarations no body of the program judges: a
/// binding, a member's contract and a type's own invariant.
#[test]
fn a_declaration_with_an_unanswered_record_is_never_accepted() {
    // A member's clauses are written one level further in than a function's.
    let contract = |clauses: [&str; 2], depth: &str| {
        format!("contract {{\n{depth}  {}\n{depth}  {}\n{depth}}}", clauses[0], clauses[1])
    };
    let promise = ["requires n <= 5_u64;", "ensures r <= 5_u64;"];
    let (member, function) = (contract(promise, "  "), contract(promise, ""));
    let (requires, ensures) = (format!("requires {LOW};"), format!("ensures {STILL};"));
    let ranged = [requires.as_str(), ensures.as_str()];
    let (ranged_member, ranged_function) = (contract(ranged, "  "), contract(ranged, ""));
    hold(&[
        (
            "a binding",
            format!("interface Make {{\n  fn make(n: u64) -> r: u64 pure {member};\n}}\n\nfn keep(n: u64) -> r: u64 pure {function} {{\n  return n;\n}}\n\nbinding Bound : Make {{\n  make = keep;\n}}\n"),
            &[OwnKind::MovedRequirement, OwnKind::MovedPostcondition],
        ),
        (
            "a binding of range clauses",
            format!("interface Scan {{\n  fn scan(rows: &Array<u64, 4>) -> r: unit pure {ranged_member};\n}}\n\nfn keep(rows: &Array<u64, 4>) -> r: unit pure {ranged_function} {{\n  return unit;\n}}\n\nbinding Bound : Scan {{\n  scan = keep;\n}}\n"),
            &[OwnKind::RangeRequirement, OwnKind::RangePostcondition],
        ),
        (
            "a member",
            "interface Scan {\n  fn run(a: &Array<u64, 10>, i: u64) -> r: u64 pure contract {\n    requires i <= table[0_u64];\n    requires a^[i] <= 3_u64;\n    requires forall low(j in 0_u64..table[2_u64]): a^[j] <= 3_u64;\n  };\n}\n".to_owned(),
            &[OwnKind::MovedRequirementReads, OwnKind::RangeEndpoints],
        ),
        (
            "a type's own invariant",
            "struct Row {\n  cells: Array<u64, 4>;\n  invariant first(v): v.cells[0_u64] <= table[0_u64];\n}\n".to_owned(),
            &[OwnKind::MovedRequirementReads],
        ),
    ]);
}
