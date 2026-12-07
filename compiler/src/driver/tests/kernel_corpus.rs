//! One check of every conformance case with the new checker's recordings on,
//! shared by the tests that read them: the type properties (C11), the
//! relation formation (C5), the state (C2) and the fact sources over it
//! (C4), each beside the active checker, which stays the acceptance path.
//! These tests read what the recordings saw, and the property test also each
//! case's first refusal.

use std::path::PathBuf;
use std::sync::OnceLock;

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::property::recording::{Record as PropertyRecord, Recording as Properties};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};

/// What one case's check recorded, and its first refusal, if any.
pub(super) struct CaseRecords {
    pub(super) case: PathBuf,
    pub(super) refusal: Option<String>,
    pub(super) properties: Vec<PropertyRecord>,
    pub(super) relations: Vec<FormationRecord>,
    pub(super) states: Vec<StateRecord>,
}

/// Every conformance case, each a single file or a module program's
/// directory, checked once per test process.
pub(super) fn corpus() -> &'static [CaseRecords] {
    static CORPUS: OnceLock<Vec<CaseRecords>> = OnceLock::new();
    CORPUS.get_or_init(|| {
        let cases = conformance_cases(|path| {
            path.is_dir() || path.extension().is_some_and(|extension| extension == "wf")
        });
        over_cases(&cases, |path| {
            let properties = Properties::start();
            let relations = Relations::start();
            let states = States::with_sources();
            let refusal = check_case(path);
            let (states, _) = states.finish();
            (refusal, properties.finish(), relations.finish(), states)
        })
        .into_iter()
        .map(|(case, (refusal, properties, relations, states))| CaseRecords {
            case,
            refusal,
            properties,
            relations,
            states,
        })
        .collect()
    })
}

/// [STATE-1] the state answers for every form: for every function of every
/// conformance case that builds an analysis phase, at any instance, the
/// state forms, gives a value for every value and place, a value for each
/// binding and parameter a relation could read at each proof instruction,
/// and the facts where each block begins, and passes its own checks.
#[test]
fn the_state_builds_for_every_form_of_the_corpus() {
    let mut formed = 0_usize;
    let mut failures = Vec::new();
    for case in corpus() {
        for record in &case.states {
            match &record.outcome {
                Ok(()) => formed += 1,
                Err(failure) => failures.push(format!(
                    "{}\t{}\t{}",
                    case.case
                        .file_name()
                        .and_then(|name| name.to_str())
                        .unwrap_or("?"),
                    record.function,
                    failure.0
                )),
            }
        }
    }
    failures.sort();
    failures.dedup();
    // Each kind of failure once, its numbers masked, with how many functions
    // fail that way and the first of them, so that one kind hides no other.
    let mut kinds = std::collections::BTreeMap::<String, (usize, &String)>::new();
    for failure in &failures {
        let kind = failure
            .rsplit('\t')
            .next()
            .unwrap_or_default()
            .chars()
            .map(|character| if character.is_ascii_digit() { '#' } else { character })
            .collect::<String>();
        kinds.entry(kind).or_insert((0, failure)).0 += 1;
    }
    assert!(
        failures.is_empty(),
        "{} functions' states fail ({formed} form), in {} kinds, the first 40 each with its count and first function:\n{}",
        failures.len(),
        kinds.len(),
        kinds
            .values()
            .take(40)
            .map(|(count, first)| format!("{count}\t{first}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(formed > 3000, "the corpus reaches functions: {formed}");
}

/// [STATE-2] the fact sources answer for every form: for every function of
/// every conformance case, under a derivation that gives each value its
/// type's range and judges every goal proved, and again under one that
/// judges every goal open, the walk forms with no state failure; every
/// record of the kinds it answers is answered, a postcondition's once per
/// exit, or listed as an unsupported stop with why; it forms no goal with no
/// record outside the draft-only table; no two obligations share a key; and
/// every fact names only interned values and compares only integers.
#[test]
fn the_sources_answer_every_record_of_the_corpus() {
    let mut runs = 0_usize;
    let mut answered = 0_usize;
    let mut draft_only = 0_usize;
    let mut unformed = 0_usize;
    let mut unsupported = std::collections::BTreeMap::<String, usize>::new();
    let mut defects = Vec::new();
    for case in corpus() {
        let name = case
            .case
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("?");
        for record in &case.states {
            for run in &record.sources {
                runs += 1;
                match &run.audit {
                    Ok(audit) => {
                        answered += audit.answered;
                        draft_only += audit.draft_only;
                        unformed += audit.unformed;
                        for why in &audit.unsupported {
                            let kind = format!("{why:?}");
                            let kind = kind.split(['(', ' ']).next().unwrap_or_default().to_owned();
                            *unsupported.entry(kind).or_default() += 1;
                        }
                        for defect in &audit.defects {
                            defects.push(format!("{name}\t{}\t{:?}\t{defect}", record.function, run.outcome));
                        }
                    }
                    Err(failure) => {
                        defects.push(format!("{name}\t{}\t{:?}\t{}", record.function, run.outcome, failure.0));
                    }
                }
            }
        }
    }
    defects.sort();
    defects.dedup();
    let mut kinds = std::collections::BTreeMap::<String, (usize, &String)>::new();
    for defect in &defects {
        let kind = defect
            .rsplit('\t')
            .next()
            .unwrap_or_default()
            .chars()
            .map(|character| if character.is_ascii_digit() { '#' } else { character })
            .collect::<String>();
        kinds.entry(kind).or_insert((0, defect)).0 += 1;
    }
    assert!(
        defects.is_empty(),
        "{} defects in {runs} runs ({answered} records answered, unsupported stops {unsupported:?}, {unformed} facts not formed), in {} kinds, the first 40 each with its count and first case:\n{}",
        defects.len(),
        kinds.len(),
        kinds
            .values()
            .take(40)
            .map(|(count, first)| format!("{count}\t{first}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(runs > 6000, "the corpus reaches functions: {runs} runs");
    assert!(answered > 0 && draft_only > 0, "{answered} records answered, {draft_only} draft-only goals");
}
