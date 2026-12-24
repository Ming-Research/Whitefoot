//! [OP-5, PRF-1, DER-3] The redundancy check judges conditions on the
//! stand-in's facts and reads certificate verdicts from the fact sources'
//! walk. It repeats both judgments on fresh states for each function kept
//! by the shared corpus check (`kernel_corpus::corpus`). A difference fails
//! the test. Judgments not posed are counted by reason. The active checker
//! still decides acceptance.
//!
//! With `WHITEFOOT_REDUNDANCY_RECORD=<scratch TSV>` the test writes one row
//! per case: the case, the active checker's rule or `accept`, the counts of
//! redundant, admitted, not-posed and stopped judgments, and each redundant
//! rejection as `function:rule:decided`. The comparison with the targets of
//! `research/investigations/redundancy-on-values/` reads it.

use super::kernel_corpus::corpus;
use crate::semantic::kernel::redundancy::NotPosed;

/// The rule a rendered refusal cites.
fn rule_of(refusal: &str) -> Option<&str> {
    let start = refusal.find("error[")? + "error[".len();
    let end = start + refusal[start..].find(']')?;
    Some(&refusal[start..end])
}

#[test]
fn the_redundancy_judgments_repeat_over_the_corpus() {
    let mut differing = Vec::new();
    let mut rows = vec!["case\tactive\tredundant\tadmitted\tnot_posed\tstopped\tfound".to_owned()];
    let (mut redundant, mut admitted, mut stopped) = (0, 0, 0);
    let (mut no_edge, mut concrete, mut no_target) = (0, 0, 0);
    let (mut retired, mut earlier, mut unsupported) = (0, 0, 0);
    for case in corpus() {
        let (refusal, judged) = (&case.refusal, &case.redundancy);
        let name = case
            .case
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("?")
            .trim_end_matches(".wf");
        let active = refusal.as_deref().and_then(rule_of).unwrap_or("accept");
        let judged = match judged {
            Ok(judged) => judged,
            Err(failure) => {
                differing.push(format!("{name}: {failure}"));
                continue;
            }
        };
        redundant += judged.redundant.len();
        admitted += judged.admitted;
        stopped += judged.stopped.len();
        for (_, reason) in &judged.not_posed {
            match reason {
                NotPosed::NoEdgeRelation => no_edge += 1,
                NotPosed::ConcreteInstance => concrete += 1,
                NotPosed::NoTarget => no_target += 1,
                NotPosed::RetiredStep => retired += 1,
                NotPosed::EarlierRejection => earlier += 1,
                NotPosed::Unsupported => unsupported += 1,
            }
        }
        let found = judged
            .redundant
            .iter()
            .map(|(function, found)| format!("{function}:{}:{:?}", found.rule, found.decided))
            .collect::<Vec<_>>()
            .join(",");
        rows.push(format!(
            "{name}\t{active}\t{}\t{}\t{}\t{}\t{found}",
            judged.redundant.len(),
            judged.admitted,
            judged.not_posed.len(),
            judged.stopped.len()
        ));
    }
    if let Some(path) = std::env::var_os("WHITEFOOT_REDUNDANCY_RECORD") {
        rows.push(format!(
            "# totals\tredundant {redundant}\tadmitted {admitted}\tnot posed: no edge relation {no_edge}, concrete instance {concrete}, no target {no_target}, retired step {retired}, rejected earlier {earlier}, unsupported {unsupported}\tstopped {stopped}"
        ));
        std::fs::write(path, rows.join("\n") + "\n").expect("the record is written");
    }
    assert!(differing.is_empty(), "a second judgment differs:\n{}", differing.join("\n"));
    assert!(redundant > 0 && admitted > 0, "the corpus poses judgments: {redundant} redundant, {admitted} admitted");
}

#[test]
#[ignore = "a probe"]
fn probe1944() {
    for id in std::env::var("PROBE1944").expect("the cases").split_whitespace() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../tests/conformance/cases/{id}.wf"));
        let case = super::kernel_corpus::case_records(&path);
        if let Ok(judged) = &case.redundancy {
            for (function, found) in &judged.redundant {
                println!("NODE {id} {function} {} {:?} {:?}", found.rule, found.decided, found.site);
            }
        }
        for certificate in super::kernel_corpus::certificate_nodes(&path) {
            println!("CERT {id} {certificate}");
        }
    }
}
