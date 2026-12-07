//! Temporary probe of item 487: the new run cases of `next/cases/`, compiled
//! and executed under the active rules, sequentially and with the `--par`
//! lowering, which must reach one status and the declared one.

use std::path::Path;

use whitefoot::{CompilerLimits, OverlapLowering, SourceInput, compile_with_overlap};

use super::super::corpus::{self, Verdict};
use super::execute;
use crate::support::sanitized;

const CASES: &[(&str, i32)] = &[
    ("share-run-guard-over-two-fields-of-one-state", 10),
    ("par2-run-sum-counts-natural", 0),
    ("par2-run-sum-counts-reads-another-accumulator", 0),
    ("par2-run-emit-fragments-natural", 0),
    ("par2-run-emit-fragments-reads-the-previous-slot", 0),
];

fn reach(directory: &Path, id: &str, overlap: OverlapLowering) -> Verdict {
    let path = directory.join(format!("{id}.wf"));
    let source = std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let logical = format!("{id}.wf");
    match compile_with_overlap(
        &[SourceInput::new(&logical, &source)],
        CompilerLimits::default(),
        overlap,
    ) {
        Ok(module) => execute(&sanitized(module), None),
        Err(failure) => Verdict::Stopped(failure.to_string()),
    }
}

#[test]
fn probe_new_runs() {
    let directory = corpus::corpus_directory().join("next").join("cases");
    let mut lines = Vec::new();
    for (id, exit) in CASES {
        let ordinary = reach(&directory, id, OverlapLowering::Off);
        let parallel = reach(&directory, id, OverlapLowering::OnWithCallGrain);
        let want = Verdict::Run(*exit);
        if ordinary != want || parallel != want {
            lines.push(format!("{id} | want {want:?} | ordinary {ordinary:?} | par {parallel:?}"));
        }
    }
    assert!(lines.is_empty(), "{} of {} differ\n{}", lines.len(), CASES.len(), lines.join("\n"));
}
