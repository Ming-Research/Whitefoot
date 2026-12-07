//! Temporary, for work 475 only, removed before its full check: judges
//! each target the redesign handed to the redundancy block and fails with
//! one line per case, so that the work's research record can quote them.

use std::path::PathBuf;

use super::conformance_walk::check_case;
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;

const TARGETS: &[(&str, &str)] = &[
    ("prf1-neg-fact-killed-by-write", "cases"),
    ("prf1-pos-active-scaled-header-reference", "cases"),
    ("prf1-pos-scaled-invariant-in-header-body", "next"),
    ("prf1-pos-chained-weighted-certificates", "cases"),
    ("prf1-pos-chained-weighted-premises-without-certificate", "next"),
    ("prf1-pos-explicit-affine-proof", "cases"),
    ("prf1-pos-explicit-factor", "cases"),
    ("prf1-pos-explicit-factor-without-certificate", "next"),
    ("prf1-pos-full-use-capacity", "cases"),
    ("prf1-pos-measure-named-field-factor", "cases"),
    ("prf1-pos-mixed-named-and-relation", "cases"),
    ("prf1-pos-mixed-named-and-relation-without-certificate", "next"),
    ("prf1-pos-multiplied-relation-use", "cases"),
    ("prf1-pos-multiplied-relation-use-without-certificate", "next"),
    ("prf1-pos-one-proof-many-consumers", "cases"),
    ("prf1-pos-proof-to-postcondition", "cases"),
    ("prf1-pos-reprove-replacement-image", "cases"),
    ("prf1-pos-scaled-certificate-after-exhaustion", "cases"),
    ("prf1-pos-scaled-invariant-after-exhaustion", "next"),
    ("prf1-pos-three-weighted-premises", "cases"),
    ("prf1-pos-three-weighted-premises-without-certificate", "next"),
    ("prf1-pos-write-after-certificate", "cases"),
    ("prf1-pos-write-after-scaled-invariant", "next"),
    ("prf1-neg-box-content-field-factor", "cases"),
    ("op5-neg-redundant-boolean-origin", "cases"),
    ("op5-neg-redundant-else-if", "cases"),
    ("op5-neg-redundant-explicit-use-published", "cases"),
    ("op5-neg-redundant-generic-redundant", "cases"),
    ("op5-neg-redundant-literal", "cases"),
    ("op5-neg-redundant-origin-transport", "cases"),
    ("op5-neg-redundant-proved", "cases"),
    ("op5-neg-redundant-refuted", "cases"),
    ("op5-neg-redundant-refuted-domain-guard", "cases"),
    ("op5-neg-redundant-value-if", "cases"),
    ("op5-neg-unused-formal-formation-3", "cases"),
    ("op5-pos-different-masks-test-undecided", "next"),
    ("op5-pos-redundant-call-unknown", "cases"),
    ("op5-pos-redundant-generic-instance", "cases"),
    ("op5-pos-redundant-join-unknown", "cases"),
    ("op5-pos-redundant-loop-carried-flag", "cases"),
    ("op5-pos-redundant-no-origin", "cases"),
    ("op5-pos-redundant-same-value-test-deleted", "next"),
    ("op5-pos-redundant-uninhabited", "cases"),
    ("op5-pos-redundant-explicit-use-needed-test-deleted", "next"),
    ("op5-pos-redundant-explicit-use-needed", "cases"),
    ("msr4-pos-shift-quotient-digit-stored-as-byte", "cases"),
    ("ent5-neg-header-frozen-flat", "cases"),
    ("ent5-neg-header-frozen-nested", "cases"),
    ("ent5-pos-header-real-boundary", "cases"),
    ("ent5-neg-header-frozen-nested-release", "cases"),
    ("range2-pos-fill-contents", "cases"),
    ("range3-pos-ordinary-loop-invariant", "cases"),
    ("range4-pos-written-instances", "cases"),
    ("range5-pos-scatter-through-left-inverse", "cases"),
    ("range5-pos-level-cascade", "cases"),
    ("range5-pos-children-fresh-values", "cases"),
    ("range3-pos-second-round-instance", "cases"),
    ("range5-pos-stored-inverse-field", "cases"),
    ("range5-pos-shared-store-across-variants", "cases"),
    ("range2-pos-fill-segments", "cases"),
    ("range3-pos-postcondition-producer", "cases"),
    ("range3-pos-routed-postcondition", "cases"),
    ("range3-pos-result-list-postcondition", "cases"),
    ("range2-pos-reference-postcondition", "cases"),
    ("range2-pos-match-deref-scalar-read", "cases"),
    ("range2-pos-match-deref-struct-read", "cases"),
    ("range2-pos-match-borrow-scalar-read", "cases"),
    ("range2-pos-match-borrow-struct-read", "cases"),
    ("range2-pos-match-deref-field-read", "cases"),
    ("range1-pos-generic-instance", "cases"),
    ("range1-pos-aggregate-entry-value", "cases"),
    ("range1-pos-aggregate-filled-bool", "cases"),
    ("range3-pos-ok-routed-postcondition", "cases"),
    ("range4-pos-generic-use", "cases"),
    ("range1-pos-generic-unformed-postcondition", "cases"),
    ("range3-pos-reads-apart-at-two-positions", "cases"),
    ("range3-pos-sibling-field-write-keeps-fact", "cases"),
    ("range5-pos-paged-certified-scatter", "cases"),
    ("range5-pos-slots-window-scatter", "cases"),
    ("range5-pos-scatter-through-slots-reference", "cases"),
    ("range5-pos-scatter-through-paged-reference", "cases"),
    ("range3-pos-ordinary-conjunction", "cases"),
    ("range1-pos-equality-nongeneric", "cases"),
    ("range2-pos-boxed-header-inline-subscript", "cases"),
    ("range2-pos-boxed-dispatch-loop", "cases"),
    ("range1-pos-variant-bool-operand", "cases"),
    ("range2-pos-callee-length-unchanged-keeps-loop-bound", "cases"),
    ("range2-pos-joined-reference-write-keeps-unrelated-facts", "cases"),
    ("range2-pos-joined-reference-call-keeps-unrelated-facts", "cases"),
    ("range2-pos-joined-reference-index-inside-every-member", "cases"),
    ("range2-pos-joined-value-bypassed-join-in-range", "cases"),
    ("range2-pos-call-nested-segment-slice-keeps-sibling-field", "cases"),
    ("range4-pos-use-in-local-invariant", "cases"),
];

#[test]
fn tmp_redundancy_targets() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance");
    let mut lines = Vec::new();
    for (id, place) in TARGETS {
        let directory = if *place == "next" { root.join("next/cases") } else { root.join("cases") };
        let path = if directory.join(id).is_dir() { directory.join(id) } else { directory.join(format!("{id}.wf")) };
        let mut refusal = None;
        let judged = judge_unit(|| refusal = check_case(&path));
        let active = refusal
            .as_deref()
            .and_then(|text| {
                let start = text.find("error[")? + 6;
                Some(text[start..start + text[start..].find(']')?].to_owned())
            })
            .unwrap_or_else(|| "accept".to_owned());
        let line = match judged {
            Ok(judged) => format!(
                "{id}|{active}|R={}|A={}|N={}|S={}|U={}",
                judged
                    .redundant
                    .iter()
                    .map(|(function, found)| format!("{function}:{}:{:?}:{}", found.rule, found.decided, found.deciding_facts.join(" & ")))
                    .collect::<Vec<_>>()
                    .join(";"),
                judged.admitted,
                judged.not_posed.iter().map(|(_, reason)| format!("{reason:?}")).collect::<Vec<_>>().join(","),
                judged.stopped.join(";"),
                judged.unproved.len()
            ),
            Err(failure) => format!("{id}|{active}|stop {}", failure.0),
        };
        lines.push(line);
    }
    lines.push("DIFFERENCES".to_owned());
    let cases = super::conformance_walk::conformance_cases(|path| {
        path.is_dir() || path.extension().is_some_and(|extension| extension == "wf")
    });
    for (case, (active, judged)) in super::conformance_walk::over_cases(&cases, |path| {
        let mut refusal = None;
        let judged = judge_unit(|| refusal = check_case(path));
        (refusal.unwrap_or_default(), judged)
    }) {
        let Ok(judged) = judged else {
            continue;
        };
        let redundant_active = active.contains("error[OP-5]: RedundantCondition") || active.contains("RedundantUseBlock");
        let found = judged
            .redundant
            .iter()
            .map(|(function, found)| format!("{function}:{}:{:?}", found.rule, found.decided))
            .collect::<Vec<_>>()
            .join(";");
        if redundant_active != !judged.redundant.is_empty() {
            let name = case.file_name().and_then(|name| name.to_str()).unwrap_or("?").to_owned();
            let rule = active.find("error[").map_or("accept".to_owned(), |start| active[start + 6..].split(']').next().unwrap_or("").to_owned());
            lines.push(format!("{name}|{rule}|{found}|N={}", judged.not_posed.len()));
        }
    }
    panic!("TARGETS\n{}", lines.join("\n"));
}
