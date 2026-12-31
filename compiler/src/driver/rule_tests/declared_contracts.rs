//! [REL-3, REL-4] What the requirements of a declaration with no body read is
//! owed where those written before hold, whichever form they have: an
//! interface member's, and a function's that only a module's interface
//! declares.

use super::expansion::Modules;
use super::{MAIN, judge};
use crate::{CompilationFailure, CompilationStage, CompilerLimits};

const HEAD: &str = "(a: &Array<u64, 10>, b: &Array<u64, 4>, i: u64) -> r: unit pure contract";

/// Requirements with whether each read is defined at the entry: an ordinary
/// one, a range clause's end and one with a nested subscript,
/// alone, after its bound and before it.
const CONTRACTS: [(&str, &[&str], bool); 9] = [
    ("ordinary", &["requires a^[i] <= 3_u64;"], false),
    (
        "ordinary, bounded before",
        &["requires i < 10_u64;", "requires a^[i] <= 3_u64;"],
        true,
    ),
    (
        "ordinary, bounded after",
        &["requires a^[i] <= 3_u64;", "requires i < 10_u64;"],
        false,
    ),
    (
        "range",
        &["requires forall low(j in 0_u64..b^[i]): a^[j] <= 3_u64;"],
        false,
    ),
    (
        "range, bounded before",
        &[
            "requires i < 4_u64;",
            "requires forall low(j in 0_u64..b^[i]): a^[j] <= 3_u64;",
        ],
        true,
    ),
    (
        "range, bounded after",
        &[
            "requires forall low(j in 0_u64..b^[i]): a^[j] <= 3_u64;",
            "requires i < 4_u64;",
        ],
        false,
    ),
    (
        "nested",
        &["requires i < 4_u64;", "requires a^[b^[i]] <= 3_u64;"],
        false,
    ),
    (
        "nested, bounded before",
        &[
            "requires i < 4_u64;",
            "requires b^[i] < 10_u64;",
            "requires a^[b^[i]] <= 3_u64;",
        ],
        true,
    ),
    (
        "nested, bounded after",
        &[
            "requires i < 4_u64;",
            "requires a^[b^[i]] <= 3_u64;",
            "requires b^[i] < 10_u64;",
        ],
        false,
    ),
];

/// Holds each contract's verdict by `judge`, which has its clauses.
#[track_caller]
fn hold(judge: impl Fn(&[&str]) -> Result<(), CompilationFailure>) {
    let mut wrong = Vec::new();
    for (name, clauses, defined) in CONTRACTS {
        let verdict = judge(clauses);
        let right = match &verdict {
            Ok(()) => defined,
            Err(failure) => !defined && failure.rule_id() == Some("REL-6"),
        };
        if !right {
            wrong.push(format!(
                "== {name}: {:?}",
                verdict.map_err(|failure| failure.to_string())
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_interface_member_s_requirements_are_judged_at_its_declaration() {
    hold(|clauses| {
        let clauses = clauses
            .iter()
            .map(|clause| format!("    {clause}\n"))
            .collect::<String>();
        judge(&format!(
            "interface Scan {{\n  fn run{HEAD} {{\n{clauses}  }};\n}}\n{MAIN}"
        ))
    });
}

#[test]
fn a_function_s_requirements_are_judged_in_its_module_s_interface() {
    hold(|clauses| {
        let clauses = clauses
            .iter()
            .map(|clause| format!("  {clause}\n"))
            .collect::<String>();
        let interface = format!("public fn run{HEAD} {{\n{clauses}}} doc \"Runs.\";\n");
        Modules::new(
            "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
            &[
                ("data/module.wfm", &interface),
                ("main.wf", MAIN.trim_start()),
            ],
        )
        .with(|graph, inputs| {
            crate::check_module(graph, inputs, "pkg::data", true, CompilerLimits::default())
        })
    });
}

/// No requirement states that a target is held: `held` is a call of a
/// function no one declares [OP-7].
#[test]
fn a_held_requirement_is_no_form() {
    let source = format!(
        "fn observe(left: &u64) -> result: u64 reads(left) contract {{\n  requires held(left);\n}} {{\n  return left^;\n}}\n{MAIN}"
    );
    let failure = judge(&source).expect_err("no such clause exists");
    assert_eq!(
        (failure.stage(), failure.rule_id()),
        (CompilationStage::Resolution, Some("OP-7")),
        "{failure}"
    );
}
