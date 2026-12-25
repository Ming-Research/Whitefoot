//! Temporary: the verdicts of both rule sets over `tests/tmp-probe`.

use super::judge;
use crate::RuleSet;

#[test]
fn tmp_probe_verdicts() {
    let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/../tests/tmp-probe");
    let mut files = std::fs::read_dir(directory).expect("probes").map(|entry| entry.expect("entry").path()).collect::<Vec<_>>();
    files.sort();
    for file in files {
        let source = std::fs::read_to_string(&file).expect("probe");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let name = file.file_name().expect("name").to_string_lossy();
            match judge(&source, rules) {
                Ok(()) => println!("VERDICT {name} {rules:?} accept"),
                Err(failure) => println!("VERDICT {name} {rules:?} reject {:?} {}", failure.rule_id(), failure.to_string().lines().take(6).collect::<Vec<_>>().join(" / ")),
            }
        }
    }
}
