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
use crate::semantic::kernel::derive::Outcome;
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
fn case_name(case: &CaseRecords) -> &str {
    case.case.file_name().and_then(|name| name.to_str()).unwrap_or("?")
}

/// [DER-1, STATE-4, OP-18] the one derivation runs over every function of
/// the corpus: for every function whose state forms, every join's bounds,
/// whether each block's entry state is contradictory, the interval of each
/// integer operand of each operation row at its instruction, each local
/// invariant's outcome and each postcondition's outcome at each return are
/// computed with no internal failure, and a second judgment on a state formed
/// again gives the same. Each obligation is judged with the shortcut on, and
/// the whole problem's search judges each of its answers again, so a
/// shortcut proving what the derivation does not is an internal failure; the
/// count of its answers is printed.
#[test]
fn the_derivation_runs_over_every_function_of_the_corpus() {
    let mut failures = Vec::new();
    let (mut functions, mut joins, mut bounds, mut contradictory) = (0_usize, 0_usize, 0_usize, 0_usize);
    let (mut intervals, mut bounded) = (0_usize, 0_usize);
    let mut outcomes = std::collections::BTreeMap::<&str, usize>::new();
    let mut ensured = std::collections::BTreeMap::<&str, usize>::new();
    let (mut clauses, mut posed_clauses, mut shortcut) = (0_usize, 0_usize, 0_usize);
    for case in corpus() {
        for record in &case.states {
            if record.outcome.is_err() {
                continue;
            }
            match &record.derivation {
                Ok(summary) => {
                    functions += 1;
                    joins += summary.joins;
                    bounds += summary.bounds;
                    contradictory += summary.contradictory;
                    shortcut += summary.shortcut;
                    intervals += summary.intervals.len();
                    bounded += summary
                        .intervals
                        .iter()
                        .filter(|interval| matches!(interval, Some((Some(_), Some(_)))))
                        .count();
                    for posed in &summary.invariants {
                        let kind = posed.outcome.as_ref().map_or("not posed", outcome_name);
                        *outcomes.entry(kind).or_default() += 1;
                    }
                    for clause in &summary.postconditions {
                        clauses += 1;
                        if clause.posed {
                            posed_clauses += 1;
                        }
                        for outcome in &clause.outcomes {
                            *ensured.entry(outcome_name(outcome)).or_default() += 1;
                        }
                    }
                }
                Err(failure) => failures.push(format!("{}\t{}\t{}", case_name(case), record.function, failure.0)),
            }
        }
    }
    failures.sort();
    eprintln!(
        "derivation over the corpus: {functions} functions, {joins} joins, {bounds} bounds at block entries, {contradictory} contradictory blocks, {intervals} operand intervals ({bounded} bounded on both sides), local invariants {outcomes:?}, {posed_clauses} of {clauses} postconditions posed, at the returns {ensured:?}, {shortcut} judgments proved by the shortcut"
    );
    assert!(
        failures.is_empty(),
        "{} functions fail the derivation, the first 40:\n{}",
        failures.len(),
        failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(functions > 3000 && joins > 0 && bounds > 0 && intervals > 0, "the corpus reaches the derivation");
    assert!(
        posed_clauses > 0 && !ensured.is_empty(),
        "postconditions are posed at returns: {posed_clauses} of {clauses}"
    );
}

const fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Proved => "proved",
        Outcome::Refuted => "refuted",
        Outcome::Open { .. } => "open",
        Outcome::OverCeiling(_) => "over a ceiling",
    }
}

/// [DER-1] the new derivation proves no local invariant or postcondition the
/// active checker refutes. A case the active checker refuses at a local
/// invariant, naming it as refuted, has no function whose state is not
/// contradictory there and whose invariant of that name the new derivation
/// proves. A case it refuses at a postcondition as refuted [FN-9] has no
/// function it names whose posed clause the new derivation proves at every
/// return whose state is not contradictory. Call requirements are not
/// posed: their arguments enter with the call-site contract.
#[test]
fn no_obligation_the_old_checker_refutes_is_proved_by_the_new() {
    let (mut invariants, mut postconditions) = (0_usize, 0_usize);
    let mut proved = Vec::new();
    for case in corpus() {
        let Some(refusal) = case.refusal.as_deref() else {
            continue;
        };
        if !refusal.to_lowercase().contains("refuted") {
            continue;
        }
        let at_invariant = refusal.contains("INV-1") || refusal.contains("PRF-1");
        let at_postcondition = refusal.contains("FN-9");
        invariants += usize::from(at_invariant);
        for record in &case.states {
            let Ok(summary) = &record.derivation else {
                continue;
            };
            if at_invariant {
                for posed in &summary.invariants {
                    if posed.outcome == Some(Outcome::Proved) && refusal.contains(&posed.name) {
                        proved.push(format!("{}\t{}\t{}\t{refusal}", case_name(case), record.function, posed.name));
                    }
                }
            }
            if at_postcondition && refusal.contains(record.function.as_str()) {
                postconditions += 1;
                for (index, clause) in summary.postconditions.iter().enumerate() {
                    if clause.posed
                        && !clause.outcomes.is_empty()
                        && clause.outcomes.iter().all(|outcome| *outcome == Outcome::Proved)
                    {
                        proved.push(format!(
                            "{}\t{}\tpostcondition {index}\t{refusal}",
                            case_name(case),
                            record.function
                        ));
                    }
                }
            }
        }
    }
    assert!(
        proved.is_empty(),
        "{} obligations the active checker refutes are proved:\n{}",
        proved.len(),
        proved.join("\n")
    );
    assert!(
        invariants > 0 && postconditions > 0,
        "the corpus has cases refused at a refuted local invariant ({invariants}) and functions refused at a refuted postcondition ({postconditions})"
    );
}

/// [STATE-2] the fact sources answer for every form: for every function of
/// every conformance case, under a derivation that gives each value its
/// type's range and judges every goal proved, and again under one that
/// judges every goal open, the walk forms with no state failure; every
/// record of the kinds it answers is answered, a postcondition's once per
/// exit and a loop header invariant's at its base input, or listed as an
/// unsupported stop with why; it forms no goal with no record outside the
/// draft-only table; no two obligations share a key; and every fact names
/// only interned values and compares only integers. Invariant records are
/// among those answered, and carried invariants among the draft-only goals
/// [INV-2].
#[test]
fn the_sources_answer_every_record_of_the_corpus() {
    let mut runs = 0_usize;
    let mut answered = 0_usize;
    let mut invariants = 0_usize;
    let mut draft_only = 0_usize;
    let mut carried = 0_usize;
    let mut unformed = 0_usize;
    let mut unsupported = std::collections::BTreeMap::<String, usize>::new();
    let mut defects = Vec::new();
    for case in corpus() {
        let name = case_name(case);
        for record in &case.states {
            for run in &record.sources {
                runs += 1;
                match &run.audit {
                    Ok(audit) => {
                        answered += audit.answered;
                        invariants += audit.invariants;
                        draft_only += audit.draft_only;
                        carried += audit.carried;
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
    assert!(
        invariants > 0 && carried > 0,
        "{invariants} invariant records answered, {carried} carried invariants owed with no record"
    );
}
