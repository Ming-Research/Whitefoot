//! Temporary, for work 475 only, removed before its full check: for each
//! case whose verdict only the new checker changes to a redundant
//! rejection, carries out its repairs as their words direct until nothing
//! redundant is left, judges the result by both checkers, and fails with
//! each result, from which the work writes the ready lines' pairs.

use std::path::PathBuf;

use super::redundant_deletion::{checker_unit, span_of};
use crate::driver::redundant_deletion::{Carried, apply};
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;
use crate::syntax::views::SyntaxView;
use crate::SourceInput;
use crate::driver::{CompilerLimits, check};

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
    "share2-pos-binding-named-only-in-inactive-range-use",
    "share2-pos-binding-named-only-in-use-step",
];

#[test]
fn tmp_redundancy_pairs() {
    let limits = CompilerLimits::default();
    let mut report = Vec::new();
    for id in CASES {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf"));
        let mut bytes = std::fs::read(&path).expect("the case reads");
        let mut rounds = 0;
        loop {
            let inputs = [SourceInput::new("case.wf", &bytes)];
            let judged = judge_unit(|| {
                let _ = check(&inputs, limits);
            })
            .expect("the states form");
            if judged.redundant.is_empty() {
                let active = check(&inputs, limits).err().map(|failure| failure.to_string());
                report.push(format!(
                    "== {id} rounds={rounds} active={} stopped={} unproved={} contradictory={}",
                    active.as_deref().unwrap_or("accept").lines().next().unwrap_or(""),
                    judged.stopped.len(),
                    judged.unproved.len(),
                    judged.contradictory_successes.len()
                ));
                report.push(String::from_utf8_lossy(&bytes).into_owned());
                break;
            }
            let unit = checker_unit(&inputs);
            let view = SyntaxView::new(&unit).expect("a view");
            let repairs = judged
                .redundant
                .into_iter()
                .map(|(_, found)| found.repair.map(|site| span_of(&view, &site)))
                .collect::<Vec<_>>();
            let (written, _) = apply(&inputs, &repairs, Carried::Whole, limits).expect("the repairs apply");
            bytes = written[0].clone();
            rounds += 1;
            assert!(rounds < 6, "{id} keeps finding redundancy");
        }
    }
    panic!("PAIRS\n{}", report.join("\n"));
}
