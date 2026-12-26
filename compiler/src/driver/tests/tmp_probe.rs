//! Temporary (#2046): prints each probe's verdict under both rule sets.

use super::super::draft_rules::check_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

fn verdicts(part: &str) {
    let mut files: Vec<_> = std::fs::read_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/src/driver/tests/tmp_probe"))
        .expect("the probes read")
        .map(|entry| entry.expect("an entry reads").path())
        .collect();
    files.sort();
    let mut said = String::new();
    for file in files {
        let name = file.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        if !name.ends_with(part) && !(part.is_empty()) {
            continue;
        }
        if part.is_empty() && name.contains("--") {
            continue;
        }
        let source = std::fs::read(&file).expect("a probe reads");
        let verdict = |rules| {
            check_under(&[SourceInput::new("p.wf", &source)], CompilerLimits::default(), rules).map_or_else(
                |failure| {
                    let text = failure.to_string();
                    let lines: Vec<_> = text.lines().filter(|line| !line.starts_with("  mechanical_fix")).collect();
                    lines.join(" | ").chars().take(260).collect::<String>()
                },
                |()| "accept".to_owned(),
            )
        };
        said.push_str(&format!("PROBE {name} ## {} ## {}\n", verdict(RuleSet::Active), verdict(RuleSet::Draft)));
    }
    panic!("{said}");
}

#[test]
fn direct() {
    verdicts("--direct");
}
#[test]
fn range() {
    verdicts("--range");
}
#[test]
fn page() {
    verdicts("--page");
}
#[test]
fn segment() {
    verdicts("--segment");
}
#[test]
fn all() {
    verdicts("--all");
}
#[test]
fn rest() {
    verdicts("");
}
