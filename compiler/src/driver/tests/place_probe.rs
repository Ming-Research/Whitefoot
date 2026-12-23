//! Temporary probes (#1826).
use super::place_questions::answers_under;
use crate::RuleSet;

#[test]
fn probes() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/driver/tests/probe");
    let mut files = std::fs::read_dir(directory).unwrap().map(|entry| entry.unwrap().path()).collect::<Vec<_>>();
    files.sort();
    for file in files {
        let name = file.file_stem().unwrap().to_str().unwrap().to_owned();
        let source = std::fs::read(&file).unwrap();
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let mut line = format!("PROBE {name} {rules:?}:");
            let mut refused = None;
            for (short, kind) in [("E", "CallSeparation"), ("R", "ReferencePreservation"), ("X", "ExchangeSeparation")] {
                let (found, refusal) = answers_under(&name, &source, kind, rules);
                if !found.is_empty() {
                    line.push_str(&format!(" {short}{:?}", found.iter().map(|one| match one { Some(true) => 'P', Some(false) => 'o', None => '?' }).collect::<String>()));
                }
                refused = refusal;
            }
            let said = refused.map_or("ACCEPT".to_owned(), |text| text.chars().take(420).collect::<String>().replace('\n', " | "));
            println!("{line} {said}");
        }
    }
}
