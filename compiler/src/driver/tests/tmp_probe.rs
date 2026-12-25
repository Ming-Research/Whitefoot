//! Temporary (#1974): prints each probe's verdict under both rule sets, and
//! the joined lengths a trial bounds over the conformance cases.

use std::sync::atomic::Ordering;
use std::time::Instant;

use super::super::draft_rules::check_under;
use crate::semantic::kernel::derive::join::trial;
use crate::{CompilerLimits, RuleSet, SourceInput};

#[test]
fn verdicts() {
    let mut files: Vec<_> = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/tmp-probe"))
        .expect("the probes read")
        .map(|entry| entry.expect("an entry reads").path())
        .collect();
    files.sort();
    for file in files {
        println!();
        let source = std::fs::read(&file).expect("a probe reads");
        let name = file.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        let verdict = |rules| {
            check_under(&[SourceInput::new("p.wf", &source)], CompilerLimits::default(), rules).map_or_else(
                |failure| failure.to_string().chars().take(700).collect::<String>().replace('\n', " | "),
                |()| "accept".to_owned(),
            )
        };
        println!("PROBE {name}\n  ACTIVE {}\n  DRAFT {}", verdict(RuleSet::Active), verdict(RuleSet::Draft));
        #[allow(clippy::never_loop)]
        for (label, flag) in [("KEYTRIAL", &trial::KEY_CONTENT), ("ALLTRIAL", &trial::ALL_SAME), ("RULETRIAL", &trial::RULE_NAMES)] {
            flag.store(true, Ordering::Relaxed);
            println!("  {label} ACTIVE {}\n  {label} DRAFT {}", verdict(RuleSet::Active), verdict(RuleSet::Draft));
            flag.store(false, Ordering::Relaxed);
        }
    }
}

/// The joined lengths of reference variables that the trial bounds in every
/// conformance case.
#[test]
fn lengths_over_the_cases() {
    trial::BOUND_LENGTHS.store(true, Ordering::Relaxed);
    let started = Instant::now();
    let cases = super::kernel_corpus::corpus();
    println!(
        "PROBE LENGTHS cases {} joined lengths {} seconds {}",
        cases.len(),
        trial::ADDED.load(Ordering::Relaxed),
        started.elapsed().as_secs()
    );
}
