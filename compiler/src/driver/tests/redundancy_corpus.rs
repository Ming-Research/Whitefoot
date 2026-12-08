//! [OP-5, PRF-1, DER-3] The new checker's redundancy judgments over every
//! conformance case, on the stand-in's facts, beside the active checker,
//! which stays the acceptance path: each function's conditions and
//! certificates are judged twice, the second time on a state formed again,
//! and a difference is a failure. The judgments not posed are counted by
//! why.
//!
//! With `WHITEFOOT_REDUNDANCY_RECORD=<scratch TSV>` the test writes one row
//! per case: the case, the active checker's rule or `accept`, the counts of
//! redundant, admitted, not-posed and stopped judgments, and each redundant
//! rejection as `function:rule:decided`. The comparison with the targets of
//! `research/investigations/redundancy-on-values/` reads it.

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::redundancy::NotPosed;
use crate::semantic::tests::kernel_derive::redundancy::judge_unit_times;

/// The rule a rendered refusal cites.
fn rule_of(refusal: &str) -> Option<&str> {
    let start = refusal.find("error[")? + "error[".len();
    let end = start + refusal[start..].find(']')?;
    Some(&refusal[start..end])
}

#[test]
fn the_redundancy_judgments_repeat_over_the_corpus() {
    let cases = conformance_cases(|path| {
        path.is_dir() || path.extension().is_some_and(|extension| extension == "wf")
    });
    let walk = std::time::Instant::now();
    let checks = std::sync::atomic::AtomicU64::new(0);
    let timed = over_cases(&cases, |path| {
        let mut refusal = None;
        let started = std::time::Instant::now();
        let mut check = std::time::Duration::ZERO;
        let judged = judge_unit_times(
            || {
                let at = std::time::Instant::now();
                refusal = check_case(path);
                check = at.elapsed();
            },
            2,
        );
        checks.fetch_add(check.as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
        ((refusal, judged.map_err(|failure| failure.0)), (check, started.elapsed()))
    });
    let walk = walk.elapsed();
    let threads = std::thread::available_parallelism().map_or(4, usize::from);
    let chunk = cases.len().div_ceil(threads).max(1);
    let mut chunks = vec![std::time::Duration::ZERO; threads];
    let mut slowest = timed
        .iter()
        .enumerate()
        .map(|(index, (case, (_, (check, total))))| {
            chunks[index / chunk] += *total;
            (*total, *check, case.file_name().and_then(|name| name.to_str()).unwrap_or("?").to_owned())
        })
        .collect::<Vec<_>>();
    slowest.sort_by(|left, right| right.0.cmp(&left.0));
    let ms = |nanos: u64| nanos / 1_000_000;
    let phases = crate::semantic::tests::kernel_derive::redundancy::PHASES
        .iter()
        .map(|phase| ms(phase.load(std::sync::atomic::Ordering::Relaxed)))
        .collect::<Vec<_>>();
    let summary = format!(
        "TIMING walk {:?} threads {threads} cases {} | checks {} ms | phases (check+record, state, walk, conditions, certificates) {:?} ms | deciding {} ms in {} calls | chunks (ms) {:?} | slowest {:?}",
        walk,
        cases.len(),
        ms(checks.load(std::sync::atomic::Ordering::Relaxed)),
        phases,
        ms(crate::semantic::kernel::redundancy::DECIDING_NANOS.load(std::sync::atomic::Ordering::Relaxed)),
        crate::semantic::kernel::redundancy::DECIDING_CALLS.load(std::sync::atomic::Ordering::Relaxed),
        chunks.iter().map(std::time::Duration::as_millis).collect::<Vec<_>>(),
        slowest.iter().take(12).map(|(total, check, case)| format!("{case} {}+{}", check.as_millis(), (*total - *check).as_millis())).collect::<Vec<_>>()
    );
    let judged = timed.into_iter().map(|(case, (judged, _))| (case, judged)).collect::<Vec<_>>();
    let mut differing = Vec::new();
    let mut rows = vec!["case\tactive\tredundant\tadmitted\tnot_posed\tstopped\tfound".to_owned()];
    let (mut redundant, mut admitted, mut stopped) = (0, 0, 0);
    let (mut no_edge, mut concrete, mut no_target) = (0, 0, 0);
    for (case, (refusal, judged)) in &judged {
        let name = case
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
            "# totals\tredundant {redundant}\tadmitted {admitted}\tnot posed: no edge relation {no_edge}, concrete instance {concrete}, no target {no_target}\tstopped {stopped}"
        ));
        std::fs::write(path, rows.join("\n") + "\n").expect("the record is written");
    }
    assert!(differing.is_empty(), "a second judgment differs:\n{}", differing.join("\n"));
    assert!(redundant > 0 && admitted > 0, "the corpus poses judgments: {redundant} redundant, {admitted} admitted");
    panic!("{summary}");
}
