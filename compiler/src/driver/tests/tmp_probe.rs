//! Temporary (#2046): prints each probe's verdict under both rule sets.

use super::super::draft_rules::check_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

#[test]
fn verdicts() {
    let mut files: Vec<_> = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/tmp-probe"))
        .expect("the probes read")
        .map(|entry| entry.expect("an entry reads").path())
        .collect();
    files.sort();
    for file in files {
        let source = std::fs::read(&file).expect("a probe reads");
        let name = file.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        let verdict = |rules| {
            check_under(&[SourceInput::new("p.wf", &source)], CompilerLimits::default(), rules).map_or_else(
                |failure| failure.to_string().chars().take(420).collect::<String>().replace('\n', " | "),
                |()| "accept".to_owned(),
            )
        };
        println!("PROBE {name} ## {} ## {}", verdict(RuleSet::Active), verdict(RuleSet::Draft));
    }
}
