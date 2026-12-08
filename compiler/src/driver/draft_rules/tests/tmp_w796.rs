//! Temporary, for #796: why the new checker keeps the active verdict of the
//! single-file ready lines it does not reach. Deleted before the full check.

use crate::semantic::draft_decisions::{Decision, decisions};
use crate::RuleSet;

#[test]
fn tmp_w796_why_the_ready_lines_keep_the_active_verdict() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance");
    let mut report = Vec::new();
    for path in [
        "cases/call4-neg-result-field-stored-in-array-element.wf",
        "cases/ent1-neg-generic-transitive-callee-postconditions.wf",
        "cases/call4-neg-indexed-writable-set-result.wf",
        "cases/ent2-neg-placement-page-writable-field.wf",
        "cases/ent2-neg-placement-segment-writable-field.wf",
        "cases/ent2-neg-requirement-measure-unbounded-subscript.wf",
        "cases/ent2-neg-requirement-place-offset-through-definition-unbounded.wf",
        "next/cases/call4-pos-indexed-writable-set-result.wf",
        "next/cases/call4-pos-result-field-stored-in-array-element.wf",
        "next/cases/ent2-pos-placement-page-writable-field.wf",
        "next/cases/ent2-pos-placement-segment-writable-field.wf",
    ] {
        let source = std::fs::read_to_string(root.join(path)).expect("the case reads");
        let (verdict, decided) = decisions(|| super::judge(&source, RuleSet::Draft));
        report.push(format!(
            "## {path}: {}",
            verdict.map_or_else(|failure| failure.to_string().lines().next().unwrap_or_default().to_owned(), |()| "accepted".to_owned())
        ));
        for (function, decision) in decided {
            if !matches!(decision, Decision::Kept { why: crate::semantic::DraftKept::NoRun, .. }) {
                report.push(format!("  {function}: {decision:?}"));
            }
        }
    }
    panic!("{}", report.join("\n"));
}
