//! Temporary, for work 475 only, removed before its full check: for each
//! case whose verdict only the new checker changes to a redundant
//! rejection, prints each redundant judgment with the facts that decide it,
//! so that the work can read whether each decision holds on every run.

use std::path::PathBuf;

use crate::SourceInput;
use crate::driver::{CompilerLimits, check};
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;

const CASES: &[&str] = &[
    "const2-pos-whole-array-copy-patch",
    "const2-pos-whole-struct-copy",
    "ent2-pos-array-length-survives-root-replace",
    "op4-pos-nested-run-places",
    "op4-pos-paged-page-place",
    "own1-pos-explicit-consumers",
    "own1-pos-structural-copy-aggregates",
    "prov6-pos-copy-destructuring-nested-array",
    "ref2-pos-content-write-keeps-validity",
    "ref4-pos-range-reference-and-reslice",
    "set1-pos-a-run-element-is-a-set-target",
    "set2-pos-a-run-element-is-a-replace-target",
    "set2-pos-affine-field-replace",
    "type5-pos-measure-named-source-fields",
    "view2-pos-a-view-over-a-run",
    "op5-pos-redundant-comparison-transport",
    "op4-pos-segment-place-measure-and-element",
    "fn8-neg-guard-through-rebound-parameter",
    "fn8-neg-value-through-holder-of-rebound-parameter",
];

#[test]
fn tmp_redundancy_deciding_facts() {
    let limits = CompilerLimits::default();
    let mut report = Vec::new();
    for id in CASES {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf"));
        let bytes = std::fs::read(&path).expect("the case reads");
        let inputs = [SourceInput::new("case.wf", &bytes)];
        let judged = judge_unit(|| {
            let _ = check(&inputs, limits);
        })
        .expect("the states form");
        report.push(format!("== {id}"));
        for (function, found) in &judged.redundant {
            report.push(format!(
                "{function} {} {:?} at {:?}: {}",
                found.rule,
                found.decided,
                found.site,
                found.deciding_facts.join(" ; ")
            ));
        }
    }
    panic!("FACTS\n{}", report.join("\n"));
}
