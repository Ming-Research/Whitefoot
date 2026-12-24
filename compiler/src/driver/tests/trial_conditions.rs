//! The trial of OP-5's judgment on the formal facts, condition by condition
//! beside the active checker, over the units a target names.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use super::conformance_walk::{cases_in, check_case, over_cases};
use super::shortcut_study::check_program;
use crate::semantic::kernel::relation::recording::Recording as Relations;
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
    let relations = Relations::contracts_only();
    let refusal = check();
    let (records, _) = states.finish();
    drop(relations.finish());
    (refusal, records)
}

#[test]
#[ignore = "a trial run on demand"]
fn conditions_beside_the_active_checker() {
    let target = std::env::var("WHITEFOOT_TRIAL_TARGET").expect("the target is set");
    let keep = |path: &Path| path.is_dir() || path.extension().is_some_and(|extension| extension == "wf");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("the repository").to_owned();
    let cases = match target.as_str() {
        "conformance" => cases_in("tests/conformance/cases", keep),
        "next" => cases_in("tests/conformance/next/cases", keep),
        "programs" => programs(&root.join("tests/programs")),
        _ => vec![PathBuf::from(std::env::var("WHITEFOOT_SHORTCUT_SOURCE").expect("the source is set")).join(match target.as_str() {
            "firn" => "firn/modules.wfg",
            "halo" => "tests/halo-e2e/modules.wfg",
            _ => "renderer/modules.wfg",
        })],
    };
    let judged = over_cases(&cases, |path| {
        if path.extension().is_some_and(|extension| extension == "wfg") {
            records(|| check_program(path).err())
        } else {
            records(|| check_case(path))
        }
    });
    let mut counts = BTreeMap::<String, usize>::new();
    let mut seen = BTreeSet::new();
    for (path, (refusal, states)) in &judged {
        let unit = path.file_name().and_then(|name| name.to_str()).unwrap_or("?");
        let refused = refusal.as_deref().and_then(|text| text.split("error[").nth(1)).and_then(|text| text.split(']').next()).unwrap_or("accept");
        for record in states {
            let library = record.function.contains("std::") || record.function.contains("std.");
            if library && !seen.insert(record.function.clone()) {
                continue;
            }
            let place = if library { "library" } else { "own" };
            let mut count = |what: &str| *counts.entry(format!("{place}: {what}")).or_default() += 1;
            let (Some(judged), active) = (&record.judged, &record.active) else {
                continue;
            };
            let judged = match judged {
                Ok(judged) => judged,
                Err(why) => {
                    count("function not judged");
                    println!("TRIAL {target}\tnot judged\t{unit}\t{}\t{}", record.function, why.0);
                    continue;
                }
            };
            let conditions = match &judged.conditions {
                Ok(conditions) => conditions,
                Err(why) => {
                    count("trial stopped");
                    println!("TRIAL {target}\tstopped\t{unit}\t{}\t{}", record.function, why.0);
                    continue;
                }
            };
            for trial in conditions {
                if judged.elsewhere {
                    count("judged at the template");
                    continue;
                }
                let old = match active.as_ref().map(|active| active.discharged.get(trial.record).copied().flatten()) {
                    Some(Some(true)) => "admits",
                    Some(Some(false)) => "redundant",
                    Some(None) | None => "unanswered",
                };
                let new = |decided: Option<bool>| decided.map_or("admits", |truth| if truth { "true" } else { "false" });
                let readings = format!("split {} unsplit {} atom {}", new(trial.split), new(trial.unsplit), new(trial.atom));
                count(&format!(
                    "active {old}; {readings}{}{}",
                    if trial.contradictory { "; contradictory" } else { "" },
                    if trial.unlisted { "; unlisted" } else { "" }
                ));
                let same = trial.split == trial.unsplit && (old == "redundant") == trial.split.is_some();
                if !same || trial.unlisted || trial.contradictory || (trial.atom.is_some() && trial.split.is_none()) {
                    println!(
                        "TRIAL {target}\tactive {old}; {readings}{}\t{unit}\t{refused}\t{}\t{:?}\t{}\tfacts: {}",
                        if trial.contradictory { "; contradictory" } else { "" },
                        record.function,
                        judged.sources.keys.get(trial.record),
                        trial.relation,
                        trial.facts.join(" | ")
                    );
                }
            }
        }
    }
    for (what, count) in &counts {
        println!("TRIAL COUNT {target}\t{what}\t{count}");
    }
    assert!(!counts.is_empty(), "no condition was judged");
}

/// Temporary: the verdict of `check` and what the trial decides of each
/// condition of `probe`.
pub(crate) fn decided<T>(check: impl FnOnce() -> T) -> (T, Vec<String>) {
    let states = States::judging_sources();
    let relations = Relations::contracts_only();
    let verdict = check();
    let (records, _) = states.finish();
    drop(relations.finish());
    let mut found = Vec::new();
    for record in records.iter().filter(|record| record.function.contains("probe")) {
        match &record.judged {
            Some(Ok(judged)) => match &judged.conditions {
                Ok(trials) => found.extend(trials.iter().map(|trial| format!("{:?} atom {:?}: {}", trial.split, trial.atom, trial.relation))),
                Err(why) => found.push(why.0.clone()),
            },
            Some(Err(why)) => found.push(why.0.clone()),
            None => {}
        }
    }
    (verdict, found)
}
