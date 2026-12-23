//! Temporary probes (#1826).
use super::place_questions::answers_under;
use crate::RuleSet;

fn probe(part: usize) {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/driver/tests/probe");
    let mut files = std::fs::read_dir(directory).unwrap().map(|entry| entry.unwrap().path()).collect::<Vec<_>>();
    files.sort();
    let mut lines = Vec::new();
    for file in files.into_iter().skip(part).step_by(4) {
        let name = file.file_stem().unwrap().to_str().unwrap().to_owned();
        let source = std::fs::read(&file).unwrap();
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let (found, refusal) = answers_under(&name, &source, rules);
            let mut line = format!("{name} {rules:?} ");
            for (kind, proved) in found.iter().filter(|(kind, _)| ["Call", "Refe", "Exch"].iter().any(|one| kind.starts_with(one))) {
                if kind != "CallRequirement" {
                    line.push(kind.as_bytes()[0].into());
                    line.push(match proved { Some(true) => '+', Some(false) => '-', None => '?' });
                }
            }
            let said = refusal.map_or("ACCEPT".to_owned(), |text| text.chars().take(230).collect::<String>().replace('\n', "|"));
            lines.push(format!("{line} {said}"));
        }
    }
    panic!("{}", lines.join("\n"));
}

#[test]
fn probes_0() { probe(0); }
#[test]
fn probes_1() { probe(1); }
#[test]
fn probes_2() { probe(2); }
#[test]
fn probes_3() { probe(3); }
