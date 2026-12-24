//! TRIAL: the conditions of the cases, the programs and the library beside
//! the active checker.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::conformance_walk::{cases_in, check_case, over_cases};
use super::shortcut_study::{check_program, gaps_of};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::Slot;
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};

fn programs(directory: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(directory).expect("the directory reads") {
        let path = entry.expect("an entry reads").path();
        if path.is_dir() && !path.join("modules.wfg").is_file() {
            found.extend(programs(&path));
        } else if path.is_dir() || path.extension().is_some_and(|extension| extension == "wf") {
            found.push(path);
        }
    }
    found.sort();
    found
}

fn records(check: impl FnOnce() -> Option<String>) -> (Option<String>, Vec<StateRecord>) {
    let states = States::judging_sources();
    let relations = Relations::start();
    let refusal = check();
    let (records, _) = states.finish();
    drop(relations.finish());
    (refusal, records)
}

#[test]
#[ignore = "a trial run on demand"]
fn conditions_beside_the_active_checker() {
    // One program is past the derivation's ceiling and takes most of an hour.
    let keep = |path: &Path| {
        !path.ends_with("rel6-neg-instances-of-two-rounds-past-the-ceiling.wf")
            && (path.is_dir() || path.extension().is_some_and(|extension| extension == "wf"))
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("the repository").to_owned();
    for (set, cases) in [
        ("conformance", cases_in("tests/conformance/cases", keep)),
        ("next", cases_in("tests/conformance/next/cases", keep)),
        ("programs", programs(&root.join("tests/programs"))),
        ("library", vec![root.join("lib/std/modules.wfg")]),
    ] {
        let judged = over_cases(&cases, |path| {
            let graph = path.extension().is_some_and(|extension| extension == "wfg");
            let (refusal, states) = records(|| if graph { check_program(path).err() } else { check_case(path) });
            let gaps = gaps_of(&states);
            let mut counts = BTreeMap::<String, usize>::new();
            for record in &states {
                match &record.judged {
                    Some(Err(why)) => println!("ROW {set}\tnot judged\t{}\t{}", record.function, why.0),
                    Some(Ok(judged)) => {
                        for (index, slot) in judged.sources.answers.iter().enumerate() {
                            if judged.kinds[index] != RecordKind::Condition {
                                continue;
                            }
                            let new = match slot {
                                Slot::Condition(None) => "admits",
                                Slot::Condition(Some(_)) => "decides",
                                Slot::Unowed => "judges at the template",
                                _ => "does not reach",
                            };
                            let old = match record.active.as_ref().map(|active| active.discharged.get(index).copied().flatten()) {
                                None => "has no pair",
                                Some(None) => "gives no answer",
                                Some(Some(true)) => "admits",
                                Some(Some(false)) => "rejects",
                            };
                            if matches!(old, "has no pair" | "gives no answer") && new != "judges at the template" || new == "does not reach" {
                                println!("UNPAIRED {set}\t{}\t{}\t{:?}\t{new}\t{old}\t{}", path.display(), record.function, judged.sources.keys[index], refusal.as_deref().unwrap_or("accept").replace('\n', " | "));
                            }
                            *counts.entry(format!("the new {new}, the active {old}")).or_default() += 1;
                        }
                    }
                    None => *counts.entry("a function with no sources".to_owned()).or_default() += 1,
                }
            }
            (refusal, gaps.lines, counts)
        });
        let mut totals = BTreeMap::<String, usize>::new();
        for (path, (refusal, lines, counts)) in &judged {
            let unit = path.file_name().and_then(|name| name.to_str()).unwrap_or("?");
            let verdict = refusal.as_deref().map_or("accept", |text| {
                text.split("error[").nth(1).and_then(|text| text.split(']').next()).unwrap_or(text)
            });
            if set == "library" {
                println!("ROW {set}\t{unit}\t{verdict}\tthe unit");
            }
            for line in lines {
                if line.starts_with("decided") || line.starts_with("admitted") || line.starts_with("redundant") {
                    println!("ROW {set}\t{unit}\t{verdict}\t{}", line.replace('\n', " "));
                }
            }
            for (what, count) in counts {
                *totals.entry(what.clone()).or_default() += count;
            }
        }
        for (what, count) in totals {
            println!("COUNT {set}\t{what}\t{count}");
        }
    }
}
