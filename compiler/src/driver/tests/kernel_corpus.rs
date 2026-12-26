//! One check of every conformance case with the new checker's recordings on,
//! shared by the tests that read them: the type properties (C11), the
//! relation formation (C5), the state (C2), the fact sources over it (C4),
//! which judge each certificate (C6), the derivation over it (C3), the
//! overlap permission (C9) and the redundancy judgments over the forms it
//! keeps (C8), each beside the active checker, which stays the acceptance
//! path.
//! These tests read what the recordings saw, and the property and
//! redundancy tests also each case's first refusal.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use super::conformance_walk::{cases_in, check_case, conformance_cases, over_cases};
use super::shortcut_study::compare_permissions;
use crate::NodePath;
use crate::semantic::RelationPlace;
use crate::semantic::kernel::certificate::{Outcome as Certified, form};
use crate::semantic::kernel::certificate::recording::{NotPosed, Records as CertificateRecords, Recording as Certificates};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::property::recording::{Record as PropertyRecord, Recording as Properties};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::permission::recording::{GroupRecord, Key, Recording as Permissions};
use crate::semantic::kernel::permission::{Accumulation, Apart, Disposition, Overlapping, Verdict};
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::semantic::kernel::sources::{Answer, ExitAnswer, Slot};
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};
use crate::semantic::overlap::{CallStoragePair, FunctionOverlap, LoopActualization, Site, Split};
use crate::semantic::tests::kernel_derive::redundancy::{Judged, judge_forms};

/// What one case's check recorded, and its first refusal, if any.
pub(super) struct CaseRecords {
    pub(super) case: PathBuf,
    pub(super) refusal: Option<String>,
    pub(super) properties: Vec<PropertyRecord>,
    pub(super) relations: Vec<FormationRecord>,
    pub(super) states: Vec<StateRecord>,
    pub(super) permissions: Vec<GroupRecord>,
    /// The redundancy judgments of the forms the check kept, each judged
    /// twice on a state formed again, or why they stopped.
    pub(super) redundancy: Result<Judged, String>,
}

/// Every conformance case, each a single file or a module program's
/// directory, checked once per test process.
pub(super) fn corpus() -> &'static [CaseRecords] {
    static CORPUS: OnceLock<Vec<CaseRecords>> = OnceLock::new();
    CORPUS.get_or_init(|| {
        let cases = conformance_cases(|path| {
            path.is_dir() || path.extension().is_some_and(|extension| extension == "wf")
        });
        over_cases(&cases, case_records)
            .into_iter()
            .map(|(_, records)| records)
            .collect()
    })
}

/// One case checked with the new checker's recordings on.
fn case_records(path: &Path) -> CaseRecords {
    let properties = Properties::start();
    let relations = Relations::start();
    let states = States::with_sources_and_forms();
    let permissions = Permissions::start();
    let refusal = check_case(path);
    let (properties, relations, permissions) = (properties.finish(), relations.finish(), permissions.finish());
    let (states, kept) = states.finish();
    // Judged once every recording has finished, so that forming the kept
    // forms' states again records nothing.
    let redundancy = judge_forms(&kept, 2).map_err(|failure| failure.0);
    CaseRecords {
        case: path.to_path_buf(),
        refusal,
        properties,
        relations,
        states,
        permissions,
        redundancy,
    }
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
/// integer operand of each operation row at its instruction are computed
/// with no internal failure, and a second judgment on a state formed again
/// gives the same. The fact sources judge every obligation, including local
/// invariants, in [`the_sources_answer_every_record_of_the_corpus`].
#[test]
fn the_derivation_runs_over_every_function_of_the_corpus() {
    let mut failures = Vec::new();
    let (mut functions, mut joins, mut bounds, mut contradictory) = (0_usize, 0_usize, 0_usize, 0_usize);
    let (mut intervals, mut bounded) = (0_usize, 0_usize);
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
                    intervals += summary.intervals.len();
                    bounded += summary
                        .intervals
                        .iter()
                        .filter(|interval| matches!(interval, Some((Some(_), Some(_)))))
                        .count();
                }
                Err(failure) => failures.push(format!("{}\t{}\t{}", case_name(case), record.function, failure.0)),
            }
        }
    }
    failures.sort();
    eprintln!(
        "derivation over the corpus: {functions} functions, {joins} joins, {bounds} bounds at block entries, {contradictory} contradictory blocks, {intervals} operand intervals ({bounded} bounded on both sides)"
    );
    assert!(
        failures.is_empty(),
        "{} functions fail the derivation, the first 40:\n{}",
        failures.len(),
        failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(functions > 3000 && joins > 0 && bounds > 0 && intervals > 0, "the corpus reaches the derivation");
}

const fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Proved => "proved",
        Outcome::Refuted => "refuted",
        Outcome::Open { .. } => "open",
        Outcome::OverCeiling(_) => "over a ceiling",
    }
}

/// Each kind of the fact sources' records the refuted cross-check claims,
/// with a case the active checker refuses as refuted at a record of it.
const REFUTED_CASES: [(RecordKind, &str); 6] = [
    (RecordKind::Bounds, "op4-neg-segments-index-past-count"),
    (RecordKind::IntegerDomain, "op2-neg-exact-negation-minimum"),
    (RecordKind::ConversionDomain, "op6-neg-inexact-constant"),
    (RecordKind::RangeFormation(0), "view2-neg-reversed-relative-range"),
    (RecordKind::CallRequirement, "reject-syshost-copybytes-start-after-end"),
    (RecordKind::Postcondition, "fn9-neg-take-does-not-preserve-length"),
];

/// One record of the fact sources' kinds that the active checker reports
/// as refuted for a function of a case.
struct RefutedRecord {
    kind: RecordKind,
    /// Whether the new checker proves it in a state that is not
    /// contradictory, every exit's for a postcondition.
    proved: bool,
    /// The case, function and record, for a failure.
    line: String,
}

/// Each record of `case` the active checker rejects a function at as
/// refuted, of a kind the fact sources answer, with the new checker's
/// answer to it through its one path (`sources::judged`).
fn refuted_records(case: &CaseRecords) -> Vec<RefutedRecord> {
    refuted_records_of(case_name(case), &case.states)
}

/// [`refuted_records`] over the records of any run, `label` naming it in
/// each line.
fn refuted_records_of(label: &str, states: &[StateRecord]) -> Vec<RefutedRecord> {
    let mut refuted = Vec::new();
    for record in states {
        let (Some(Ok(judged)), Some(active)) = (&record.judged, &record.active) else {
            continue;
        };
        if let Some((index, kind)) = &active.refused
            && kind.to_lowercase().contains("refuted")
            && let (Some(slot), Some(record_kind)) = (judged.sources.answers.get(*index), judged.kinds.get(*index))
            && *record_kind != RecordKind::Condition
        {
            refuted.push(RefutedRecord {
                kind: *record_kind,
                proved: proved_by_the_new(slot) == Some(true),
                line: format!(
                    "{label}\t{}\t{:?}\t{kind}",
                    record.function,
                    judged.sources.keys.get(*index)
                ),
            });
        }
    }
    refuted
}

/// The new checker's answers to one record: one, a postcondition's at every
/// exit that owes it, or a loop header invariant's at every input. `None`
/// for a record it did not answer.
fn answers_to(slot: &Slot) -> Option<Vec<&Answer>> {
    match slot {
        Slot::One(answer) => Some(vec![answer.as_ref()]),
        Slot::Exits(exits) => Some(
            exits
                .iter()
                .filter_map(|exit| match exit {
                    ExitAnswer::Judged { answer, .. } => Some(answer.as_ref()),
                    ExitAnswer::NotSelected { .. } => None,
                })
                .collect(),
        ),
        Slot::Inputs(inputs) => Some(inputs.iter().map(|(_, answer)| answer).collect()),
        Slot::Unanswered | Slot::Condition(_) | Slot::Certified | Slot::Unowed => None,
    }
}

/// The new checker's outcome for one record: proved by every answer, at a
/// point whose state is not known to be contradictory, or not. `None` for a
/// record it did not answer. A condition [OP-5] it admits is as one proved.
/// [`contradiction_unasked`] names the functions
/// where a comparison needs the question put.
fn proved_by_the_new(slot: &Slot) -> Option<bool> {
    if let Slot::Condition(decided) = slot {
        return Some(decided.is_none());
    }
    answers_to(slot).map(|answers| {
        !answers.is_empty()
            && answers
                .iter()
                .all(|answer| answer.outcome == Outcome::Proved && answer.contradictory != Some(true))
    })
}

/// The functions of `states` with a record the new checker proves and the
/// active checker did not discharge, or refuses, where the new checker was
/// not asked whether the state is contradictory: a goal proved only in a
/// contradictory state is no goal the new checker proves and the active one
/// does not. A record both prove needs no such question. Of a subscript a
/// postcondition reads, one proved exit is enough, since its exits are
/// compared one by one.
pub(super) fn contradiction_unasked(states: &[StateRecord]) -> HashSet<String> {
    let mut functions = HashSet::new();
    for record in states {
        let (Some(Ok(judged)), Some(active)) = (&record.judged, &record.active) else {
            continue;
        };
        let refused = active.refused.as_ref().map(|(index, _)| *index);
        let unasked = judged.sources.answers.iter().enumerate().any(|(index, slot)| {
            // [`OldNew::compare_exits`] counts each proved exit by itself.
            let by_exit = judged.kinds.get(index) == Some(&POSTCONDITION_READ);
            (active.discharged.get(index) == Some(&Some(false)) || refused == Some(index))
                && (by_exit || proved_by_the_new(slot) == Some(true))
                && answers_to(slot).is_some_and(|answers| {
                    answers
                        .iter()
                        .any(|answer| answer.outcome == Outcome::Proved && answer.contradictory.is_none())
                })
        });
        if unasked {
            functions.insert(record.function.clone());
        }
    }
    functions
}

/// How the new checker's answers to the records of one run compare with the
/// active checker's, each record paired by its place in its function.
#[derive(Default)]
pub(super) struct OldNew {
    /// The records the active checker discharged and the new checker does
    /// not prove, by kind, a line for each.
    pub(super) only_active: std::collections::BTreeMap<String, Vec<String>>,
    /// The records the new checker proves and the active checker did not
    /// discharge, by kind, a line for each.
    pub(super) only_new: std::collections::BTreeMap<String, Vec<String>>,
    /// The records the active checker rejects as refuted, by kind.
    pub(super) refuted: std::collections::BTreeMap<String, usize>,
    /// The refuted records the new checker proves in a state that is not
    /// contradictory, a line for each: each is a defect.
    pub(super) refuted_proved: Vec<String>,
    /// The records both checkers answered.
    pub(super) compared: usize,
    /// The exits at which the subscripts postconditions read were compared.
    pub(super) postcondition_reads: usize,
    /// The functions the new checker gave no judgment: its state did not
    /// form, or the walk stopped.
    pub(super) unsupported_functions: usize,
    /// The records of a judged function whose kind the fact sources answer
    /// and the new checker left unanswered.
    pub(super) unanswered_records: usize,
}

/// The records of the subscripts a postcondition reads, which the two
/// checkers' comparison pairs exit by exit.
const POSTCONDITION_READ: RecordKind = RecordKind::RelationBounds(RelationPlace::Postcondition);

impl OldNew {
    /// Compares the answer of one read's record, which belongs to one exit,
    /// with whether the active checker discharged the record. An exit whose
    /// state is known to be contradictory owes nothing, so a proof there is no
    /// proof of the new checker's alone; [`contradiction_unasked`] names the
    /// functions where that was not asked.
    fn compare_exits(&mut self, exits: &[ExitAnswer], discharged: bool, line: impl Fn() -> String) {
        for exit in exits {
            let ExitAnswer::Judged { point, answer } = exit else {
                continue;
            };
            self.postcondition_reads += 1;
            let proved = answer.outcome == Outcome::Proved;
            let differences = match (discharged, proved) {
                (true, false) => &mut self.only_active,
                (false, true) if answer.contradictory != Some(true) => &mut self.only_new,
                _ => continue,
            };
            differences.entry(kind_name(POSTCONDITION_READ)).or_default().push(format!("{}\tthe exit at {point:?}", line()));
        }
    }
}

/// Compares the new checker's judgment of each function of `states` with
/// what the active checker answered, `label` naming the run in each line.
pub(super) fn compare_old_new(label: &str, states: &[StateRecord]) -> OldNew {
    let mut compared = OldNew::default();
    for record in states {
        let (Some(judged), Some(active)) = (&record.judged, &record.active) else {
            continue;
        };
        let Ok(judged) = judged else {
            compared.unsupported_functions += 1;
            continue;
        };
        for (index, discharged) in active.discharged.iter().enumerate() {
            let (Some(slot), Some(kind)) = (judged.sources.answers.get(index), judged.kinds.get(index)) else {
                continue;
            };
            let Some(new) = proved_by_the_new(slot) else {
                compared.unanswered_records += usize::from(*kind != RecordKind::Condition);
                continue;
            };
            let Some(discharged) = discharged else {
                continue;
            };
            compared.compared += 1;
            let line = || format!("{label}\t{}\t{:?}", record.function, judged.sources.keys.get(index));
            if *kind == POSTCONDITION_READ
                && let Slot::Exits(exits) = slot
            {
                // A read the walk stopped at holds no answer to compare.
                if let Some((_, why)) = judged.sources.unanswered.iter().find(|(unanswered, _)| *unanswered as usize == index) {
                    compared.unanswered_records += 1;
                    if *discharged {
                        let lost = format!("{}\tunanswered: {why:?}", line());
                        compared.only_active.entry(kind_name(*kind)).or_default().push(lost);
                    }
                    continue;
                }
                compared.compare_exits(exits, *discharged, line);
                continue;
            }
            match (discharged, new) {
                (true, false) => compared.only_active.entry(kind_name(*kind)).or_default().push(line()),
                (false, true) => compared.only_new.entry(kind_name(*kind)).or_default().push(line()),
                _ => {}
            }
        }
    }
    for record in refuted_records_of(label, states) {
        *compared.refuted.entry(kind_name(record.kind)).or_default() += 1;
        if record.proved {
            compared.refuted_proved.push(record.line);
        }
    }
    compared
}

/// The judgments of places over some runs [EFF-5, OP-11, REF-2], beside what
/// the active checker found of the pairs of paths each stands behind.
#[derive(Default)]
struct Separations {
    /// How many functions both checkers judged.
    functions: usize,
    /// The functions whose sources the new checker did not form.
    failed: Vec<String>,
    /// The judgments both checkers answered, by kind.
    compared: BTreeMap<String, usize>,
    /// The judgments whose every pair the active checker proves and the new
    /// checker does not prove.
    lost: Vec<String>,
    /// The judgments the new checker proves and the active checker does not.
    gained: BTreeSet<(String, String)>,
    /// The judgments left unanswered, by why, with the first.
    unanswered: BTreeMap<String, String>,
}

/// Compares the judgments of places of each function of `states`, the new
/// checker's answers turned over where `turned`.
fn separations_of(label: &str, states: &[StateRecord], turned: bool, found: &mut Separations) {
    for record in states {
        let judged = match &record.judged {
            Some(Ok(judged)) => judged,
            Some(Err(why)) => {
                found.failed.push(format!("{label}\t{}\t{}", record.function, why.0));
                continue;
            }
            None => continue,
        };
        let Some(active) = &record.active else {
            continue;
        };
        found.functions += 1;
        for (number, answered) in judged.sources.separations.iter().enumerate() {
            let asked = judged
                .judgments
                .iter()
                .enumerate()
                .filter(|(_, judgments)| judgments.iter().any(|judgment| *judgment as usize == number))
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            let Some(kind) = asked.first().and_then(|index| judged.kinds.get(*index)) else {
                continue;
            };
            let new = match answered {
                Some(Ok(settled)) => (settled.answer.outcome == Outcome::Proved) != turned,
                Some(Err(_)) | None => {
                    let why = match (kind, answered) {
                        (_, Some(Err(why))) => format!("{why:?}"),
                        (RecordKind::HeldSeparation | RecordKind::AtomicTargets, _) => format!("{kind:?}"),
                        _ => "Unreached".to_owned(),
                    };
                    found
                        .unanswered
                        .entry(why)
                        .or_insert_with(|| format!("{label}\t{}", record.function));
                    continue;
                }
            };
            let old = asked
                .iter()
                .map(|index| active.discharged.get(*index).copied().flatten())
                .collect::<Option<Vec<_>>>();
            let Some(old) = old else {
                continue;
            };
            *found.compared.entry(kind_name(*kind)).or_default() += 1;
            match (old.iter().all(|proved| *proved), new) {
                (true, false) => found.lost.push(format!("{label}\t{}\t{kind:?}", record.function)),
                (false, true) => {
                    found.gained.insert((label.to_owned(), kind_name(*kind)));
                }
                _ => {}
            }
        }
    }
}

/// Holds `found` to the comparison's claims: no judgment the
/// active checker proves is lost, none but those of `gained` is proved by
/// the new checker alone, and only a question the draft has no rule for is
/// unanswered: one no reachable point answers is a judgment lost.
fn hold_separations(found: &Separations, gained: &[(&str, &str, &str)]) {
    eprintln!(
        "separations of the conformance cases: {} functions, compared {:?}, unanswered {:?}, gained {:?}",
        found.functions, found.compared, found.unanswered, found.gained
    );
    assert!(found.failed.is_empty(), "the sources of these functions are not formed:\n{}", found.failed.join("\n"));
    assert!(
        found.lost.is_empty(),
        "{} judgments the active checker proves are not proved:\n{}",
        found.lost.len(),
        found.lost.join("\n")
    );
    let gained = gained
        .iter()
        .map(|(case, kind, _)| ((*case).to_owned(), (*kind).to_owned()))
        .collect::<BTreeSet<_>>();
    assert_eq!(found.gained, gained, "the judgments the new checker alone proves");
    let unanswered = found
        .unanswered
        .iter()
        .filter(|(why, _)| !["HeldSeparation", "AtomicTargets"].contains(&why.as_str()))
        .collect::<Vec<_>>();
    assert!(unanswered.is_empty(), "judgments with no answer: {unanswered:?}");
}

/// The cases with a question about places the new checker alone proves, each
/// with the draft's rule that proves it.
const SEPARATIONS_GAINED: [(&str, &str, &str); 0] = [];

/// [EFF-5, OP-11, REF-2] the new checker answers the judgments of places of
/// every conformance case as the active checker answers the pairs of paths
/// it lists for them, but for those [`SEPARATIONS_GAINED`] names.
#[test]
fn the_questions_about_places_are_answered_as_the_active_checker_answers_them() {
    let mut found = Separations::default();
    for case in corpus() {
        separations_of(case_name(case), &case.states, false, &mut found);
    }
    hold_separations(&found, &SEPARATIONS_GAINED);
    for kind in ["CallSeparation", "ExchangeSeparation", "ReferencePreservation"] {
        assert!(found.compared.contains_key(kind), "the corpus asks a {kind} question: {:?}", found.compared);
    }
}

/// A wrong answer about places is found in either direction: each answer of
/// these cases turned over is a judgment lost or gained.
#[test]
fn a_wrong_answer_about_places_is_found() {
    for (case, lost, gained) in [
        ("eff5-pos-contract-computed-index-separate", true, false),
        ("eff5-neg-contract-computed-index-alias", false, true),
    ] {
        let case = corpus()
            .iter()
            .find(|records| case_name(records).trim_end_matches(".wf") == case)
            .unwrap_or_else(|| panic!("the corpus has {case}"));
        let mut found = Separations::default();
        separations_of(case_name(case), &case.states, true, &mut found);
        assert_eq!(!found.lost.is_empty(), lost, "{}: {:?}", case_name(case), found.lost);
        assert_eq!(!found.gained.is_empty(), gained, "{}: {:?}", case_name(case), found.gained);
    }
}

/// A kind's name, its conjunct apart.
fn kind_name(kind: RecordKind) -> String {
    match kind {
        RecordKind::RangeFormation(_) => "RangeFormation".to_owned(),
        other => format!("{other:?}"),
    }
}

/// [DER-1, PRF-1] the new checker proves no obligation the active checker
/// refutes. A case the active checker refuses at a local invariant, naming
/// it as refuted, has no function whose state is not contradictory there and
/// whose invariant of that name the fact sources prove, including its
/// certificate where it has one. A function the active checker rejects
/// at a record of the fact sources' kinds, as
/// refuted, has that record not proved by the new checker's one path
/// (`sources::judged`) in a state that is not contradictory, every exit's
/// for a postcondition. Each kind [`REFUTED_CASES`] names has such a record
/// in the corpus. A subscript a postcondition reads is compared at each exit,
/// and the new checker proves it wherever the active checker does. The other
/// records on which the two checkers differ are printed, both ways, with no
/// verdict.
#[test]
fn no_obligation_the_old_checker_refutes_is_proved_by_the_new() {
    let mut invariants = 0_usize;
    let mut refuted = std::collections::BTreeMap::<String, usize>::new();
    let mut proved = Vec::new();
    let mut exits = 0_usize;
    let mut only_active = std::collections::BTreeMap::<String, Vec<String>>::new();
    let mut only_new = std::collections::BTreeMap::<String, Vec<String>>::new();
    for case in corpus() {
        let refusal = case.refusal.as_deref().unwrap_or_default();
        let at_invariant =
            refusal.to_lowercase().contains("refuted") && (refusal.contains("INV-1") || refusal.contains("PRF-1"));
        invariants += usize::from(at_invariant);
        for record in &case.states {
            if at_invariant && let Some(Ok(judged)) = &record.judged {
                for (name, index) in &judged.locals {
                    if proved_by_the_new(&judged.sources.answers[*index]) == Some(true) && refusal.contains(name) {
                        proved.push(format!("{}\t{}\t{name}\t{refusal}", case_name(case), record.function));
                    }
                }
            }
        }
        let compared = compare_old_new(case_name(case), &case.states);
        exits += compared.postcondition_reads;
        for (kind, lines) in compared.only_active {
            only_active.entry(kind).or_default().extend(lines);
        }
        for (kind, lines) in compared.only_new {
            only_new.entry(kind).or_default().extend(lines);
        }
        for (kind, count) in compared.refuted {
            *refuted.entry(kind).or_default() += count;
        }
        proved.extend(compared.refuted_proved);
    }
    for (direction, differences) in [
        ("discharged by the active checker and not proved by the new", &only_active),
        ("proved by the new checker and not discharged by the active", &only_new),
    ] {
        for (kind, lines) in differences {
            eprintln!("{kind}: {} records {direction}, the first 20:", lines.len());
            for line in lines.iter().take(20) {
                eprintln!("  {line}");
            }
        }
    }
    eprintln!("refuted records by kind: {refuted:?}; cases refused at a refuted local invariant: {invariants}");
    assert!(
        proved.is_empty(),
        "{} obligations the active checker refutes are proved:\n{}",
        proved.len(),
        proved.join("\n")
    );
    let lost = only_active.get(&kind_name(POSTCONDITION_READ)).map_or(&[][..], Vec::as_slice);
    eprintln!("subscripts postconditions read, compared at {exits} exits");
    assert!(
        lost.is_empty() && exits > 0,
        "of {exits} exits at which a postcondition's subscript is compared, the active checker alone proves {}:\n{}",
        lost.len(),
        lost.join("\n")
    );
    let missing = REFUTED_CASES
        .iter()
        .map(|(kind, _)| kind_name(*kind))
        .filter(|kind| !refuted.contains_key(kind))
        .collect::<Vec<_>>();
    assert!(
        invariants > 0 && missing.is_empty(),
        "the corpus has cases refused at a refuted local invariant ({invariants}) and refuted records of each claimed kind: {refuted:?}, none of {missing:?}"
    );
}

/// [DER-1] the cross-check above on the cases [`REFUTED_CASES`] names,
/// with no corpus walk: each case is refused as refuted at a record of its
/// kind, and the new checker proves no record the active checker refutes
/// there.
#[test]
fn the_new_checker_proves_no_refuted_record_of_the_named_cases() {
    let mut failures = Vec::new();
    for (kind, id) in REFUTED_CASES {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("the compiler package lives directly under the repository root")
            .join("tests/conformance/cases")
            .join(format!("{id}.wf"));
        let case = case_records(&path);
        let refuted = refuted_records(&case);
        if !refuted.iter().any(|record| kind_name(record.kind) == kind_name(kind)) {
            failures.push(format!(
                "{id}: no record of kind {} refuted; refusal {:?}; refuted {:?}",
                kind_name(kind),
                case.refusal,
                refuted.iter().map(|record| &record.line).collect::<Vec<_>>()
            ));
        }
        failures.extend(refuted.into_iter().filter(|record| record.proved).map(|record| format!("{id}: proved {}", record.line)));
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// What one case that writes a certificate step recorded.
struct CertificateCase {
    case: PathBuf,
    refusal: Option<String>,
    states: Vec<StateRecord>,
    relations: Vec<FormationRecord>,
    certificates: CertificateRecords,
}

/// Every case of both case directories whose source writes a `use` step or
/// an `apart` certificate, checked once per test process.
fn certificate_corpus() -> &'static [CertificateCase] {
    static CORPUS: OnceLock<Vec<CertificateCase>> = OnceLock::new();
    CORPUS.get_or_init(|| {
        let mut cases = Vec::new();
        for directory in ["tests/conformance/cases", "tests/conformance/next/cases"] {
            cases.extend(cases_in(directory, writes_a_step));
        }
        over_cases(&cases, |path| {
            let relations = Relations::start();
            let states = States::with_sources_and_forms();
            let certificates = Certificates::start();
            let refusal = check_case(path);
            let (states, _) = states.finish();
            let certificates = certificates.finish();
            (refusal, states, relations.finish(), certificates)
        })
        .into_iter()
        .map(|(case, (refusal, states, relations, certificates))| CertificateCase {
            case,
            refusal,
            states,
            relations,
            certificates,
        })
        .collect()
    })
}

/// Whether a case's source, a file or a module program's files, writes a
/// certificate step or an `apart` certificate.
fn writes_a_step(path: &Path) -> bool {
    let text = source_text(path);
    text.contains("apart(") || writes_a_use(&text)
}

/// The text of a case's source files, in path order.
fn source_text(path: &Path) -> String {
    if path.is_dir() {
        let mut entries = std::fs::read_dir(path)
            .into_iter()
            .flatten()
            .flatten()
            .map(|entry| entry.path())
            .collect::<Vec<_>>();
        entries.sort();
        return entries.iter().map(|entry| source_text(entry)).collect();
    }
    if path.extension().is_some_and(|extension| extension == "wf") {
        std::fs::read_to_string(path).unwrap_or_default()
    } else {
        String::new()
    }
}

/// Whether `text` writes a `proof_use`: the word `use` and then a `(`, or a
/// word followed by `(`, `;` or `times`.
fn writes_a_use(text: &str) -> bool {
    let word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let bytes = text.as_bytes();
    text.match_indices("use").any(|(at, _)| {
        if at > 0 && word(bytes[at - 1]) {
            return false;
        }
        let rest = &text[at + 3..];
        let after = rest.trim_start();
        if after.len() == rest.len() {
            return false;
        }
        if after.starts_with('(') {
            return true;
        }
        let name = after.bytes().take_while(|byte| word(*byte)).count();
        let tail = after[name..].trim_start();
        name > 0 && (tail.starts_with('(') || tail.starts_with(';') || tail.starts_with("times"))
    })
}

/// A case's id: its file's stem, or its directory's name.
fn case_id(case: &Path) -> String {
    case.file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("?")
        .to_owned()
}

/// The verdict ledger's target of each case it holds, by case id: its kind
/// and, for a rejection, its rule.
fn ledger_targets() -> BTreeMap<String, (String, Option<String>)> {
    let ledger = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/ledger");
    let mut targets = BTreeMap::new();
    for entry in std::fs::read_dir(ledger).expect("the ledger reads").flatten() {
        let text = std::fs::read_to_string(entry.path()).expect("a ledger file reads");
        for line in text.lines() {
            let (Some(id), Some(at)) = (json_string(line, "id"), line.find("\"target\"")) else {
                continue;
            };
            let target = &line[at..];
            let target = &target[..target.find('}').unwrap_or(target.len())];
            if let Some(kind) = json_string(target, "kind") {
                targets.insert(id, (kind, json_string(target, "rule")));
            }
        }
    }
    targets
}

/// The string value of `key` in one line of JSON, spaced or not.
pub(super) fn json_string(text: &str, key: &str) -> Option<String> {
    let at = text.find(&format!("\"{key}\""))? + key.len() + 2;
    let rest = text[at..].trim_start().strip_prefix(':')?.trim_start().strip_prefix('"')?;
    Some(rest[..rest.find('"')?].to_owned())
}

/// The rule a refusal's text cites first, as `[RULE-N]`.
fn cited_rule(refusal: &str) -> Option<&str> {
    refusal.match_indices('[').find_map(|(at, _)| {
        let rest = &refusal[at + 1..];
        let rule = &rest[..rest.find(']')?];
        let (family, number) = rule.split_once('-')?;
        (!family.is_empty()
            && family.bytes().all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit())
            && !number.is_empty()
            && number.bytes().all(|byte| byte.is_ascii_digit()))
        .then_some(rule)
    })
}

/// The new checker's verdict on one certificate, in words.
fn verdict_words(verdict: &Result<Certified, NotPosed>) -> String {
    match verdict {
        Ok(Certified::Holds) => "holds".to_owned(),
        Ok(Certified::Rejected(rejection)) => {
            format!("rejects {}: {}", rejection.rule(), rejection.condition())
        }
        Ok(Certified::TargetNotDerived(judgment)) => format!(
            "rejects REL-6: the target is not derived with the steps, {}",
            match judgment.outcome {
                Outcome::Refuted => "refuted",
                Outcome::OverCeiling(_) => "over a ceiling",
                Outcome::Open { .. } | Outcome::Proved => "unproved",
            }
        ),
        Ok(Certified::Unsupported { stage, why }) => format!("not judged {}: {why}", stage.words()),
        Err(NotPosed::Retired(retired)) => format!("not posed: the draft grammar refuses a {retired:?} step"),
    }
}

/// [PRF-1, PRF-2] every certificate of both case directories is judged
/// beside the active checker and against its target: each local
/// invariant's certificate is judged by the fact sources' walk, twice, the
/// second time on a state formed again, with no internal failure and the
/// same verdict (the state recording's `judge_twice`), and one whose
/// function has no state by its formation alone; and no case whose ledger target rejects citing PRF-1 or PRF-2
/// has every certificate it judges holding. A distinct row gives its
/// case, function, invariant, the active checker's conclusion, the target
/// and the new verdict, and a case that writes a step and records no
/// certificate has one row that says why. The active checker reports a local invariant with a
/// certificate that does not hold as an undischarged certificate, never as
/// refuted, so its refusal says nothing a holding certificate contradicts.
#[test]
fn every_certificate_is_judged_beside_the_old_checker_and_its_target() {
    let targets = ledger_targets();
    let mut rows = BTreeSet::new();
    let mut failures = Vec::new();
    let mut tally = BTreeMap::<String, usize>::new();
    let mut judged = 0_usize;
    // Different instances can print the same row. Count exactly what
    // the table shows, and check every verdict against its target below.
    let mut report = |prefix: String, words: &str, decided: bool| {
        if rows.insert(format!("{prefix}\t{words}")) {
            *tally.entry(words.split(':').next().unwrap_or_default().to_owned()).or_default() += 1;
            judged += usize::from(decided);
        }
    };
    for case in certificate_corpus() {
        let id = case_id(&case.case);
        let target = targets.get(&id);
        let target_words = target.map_or_else(
            || "no ledger entry".to_owned(),
            |(kind, rule)| format!("{kind}{}", rule.as_deref().map_or_else(String::new, |rule| format!(" {rule}"))),
        );
        let old = case.refusal.as_deref().map_or_else(
            || "accepts".to_owned(),
            |refusal| format!("rejects {}", cited_rule(refusal).unwrap_or("?")),
        );
        let mut verdicts = Vec::new();
        let mut reached = BTreeSet::new();
        let mut recorded = 0_usize;
        for record in &case.states {
            let sources = match &record.judged {
                Some(Ok(walked)) => &walked.sources,
                Some(Err(failure)) if record.outcome.is_ok() => {
                    failures.push(format!("{id}\t{}\tthe judgment fails: {}", record.function, failure.0));
                    continue;
                }
                Some(Err(_)) | None => continue,
            };
            for row in &sources.certificates {
                reached.insert(row.node.clone());
                let words = verdict_words(&row.verdict);
                let decided = row.verdict.as_ref().ok().filter(|verdict| !matches!(verdict, Certified::Unsupported { .. }));
                if let Some(verdict) = decided {
                    verdicts.push(verdict.clone());
                }
                report(
                    format!("{id}\t{}\t{}\t{old}\t{target_words}", record.function, row.name),
                    &words,
                    decided.is_some(),
                );
                recorded += 1;
            }
        }
        // A certificate whose function has no state is judged as far as it
        // needs none: its steps' formation, multiplicities and lookups.
        for certificate in &case.certificates.certificates {
            if reached.contains(&certificate.invariant) {
                continue;
            }
            let formed = case
                .certificates
                .steps(&certificate.invariant, &case.relations)
                .map(|steps| form(&steps));
            let words = match &formed {
                Ok(None) => "formed; not reached: no state of its function is judged".to_owned(),
                Ok(Some(verdict)) => format!("{} (with no state)", verdict_words(&Ok(verdict.clone()))),
                Err(not_posed) => verdict_words(&Err(not_posed.clone())),
            };
            let decided = matches!(formed, Ok(Some(Certified::Rejected(_))));
            if let Ok(Some(verdict @ Certified::Rejected(_))) = formed {
                verdicts.push(verdict);
            }
            report(format!("{id}\t-\t{}\t{old}\t{target_words}", certificate.name), &words, decided);
            recorded += 1;
        }
        // A source that writes a step and records no certificate has a row
        // of its own: the active checker refused it first, or its steps are
        // a separation certificate's.
        if recorded == 0 {
            let words = match &case.refusal {
                Some(_) => "not recorded: the active checker refuses the case before it judges a certificate",
                None if source_text(&case.case).contains("apart(") => {
                    "not recorded: a separation certificate, which #476 judges"
                }
                None => "not recorded: the active checker accepts the case and records no certificate",
            };
            report(format!("{id}\t-\t-\t{old}\t{target_words}"), words, false);
        }
        if let Some((kind, Some(rule))) = target
            && kind == "reject"
            && (rule == "PRF-1" || rule == "PRF-2")
            && !verdicts.is_empty()
            && verdicts.iter().all(|verdict| *verdict == Certified::Holds)
        {
            failures.push(format!("{id}\tits target rejects citing {rule} and every certificate it judges holds"));
        }
    }
    eprintln!(
        "certificates over the corpus: {} cases, {} rows, {judged} judged, {tally:?}\ncase\tfunction\tinvariant\tactive checker\ttarget\tnew checker\n{}",
        certificate_corpus().len(),
        rows.len(),
        rows.iter().cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        failures.is_empty(),
        "{} certificate failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert_eq!(tally.values().sum::<usize>(), rows.len(), "each printed verdict counts once");
    assert!(judged > 0, "the corpus judges certificates");
}

/// [STATE-2, DER-1] the fact sources answer for every form: for every
/// function of every conformance case, under a derivation that gives each
/// value its type's range and judges every goal proved, again under one that
/// judges every goal open, and judged by the one derivation through the new
/// checker's one path, twice on a state formed again with the same answers,
/// the walk forms with no state failure; every record of the kinds it
/// answers is answered, a postcondition's once per exit and a loop header
/// invariant's at its base input, or listed as an unsupported stop with
/// why; it forms no goal with no record outside the draft-only table; no two
/// obligations share a key; and every fact names only interned values and
/// compares only integers. Invariant records are among those answered, and
/// carried invariants among the draft-only goals [INV-2]. The one
/// derivation's outcomes are printed by kind, and it answers postconditions
/// at exits.
#[test]
fn the_sources_answer_every_record_of_the_corpus() {
    let mut runs = 0_usize;
    let mut answered = 0_usize;
    let mut invariants = 0_usize;
    let mut draft_only = 0_usize;
    let mut carried = 0_usize;
    let mut unformed = 0_usize;
    let mut unsupported = std::collections::BTreeMap::<String, usize>::new();
    let mut judged_outcomes = std::collections::BTreeMap::<(String, &str), usize>::new();
    let mut defects = Vec::new();
    for case in corpus() {
        let name = case_name(case);
        for record in &case.states {
            if let Some(Ok(judged)) = &record.judged {
                for (slot, kind) in judged.sources.answers.iter().zip(&judged.kinds) {
                    let answers = match slot {
                        Slot::One(answer) => vec![answer.as_ref()],
                        Slot::Exits(exits) => exits
                            .iter()
                            .filter_map(|exit| match exit {
                                ExitAnswer::Judged { answer, .. } => Some(answer.as_ref()),
                                ExitAnswer::NotSelected { .. } => None,
                            })
                            .collect(),
                        Slot::Inputs(inputs) => inputs.iter().map(|(_, answer)| answer).collect(),
                        Slot::Unanswered | Slot::Condition(_) | Slot::Certified | Slot::Unowed => Vec::new(),
                    };
                    for answer in answers {
                        let outcome = if answer.contradictory == Some(true) {
                            "proved in a contradictory state"
                        } else {
                            outcome_name(&answer.outcome)
                        };
                        *judged_outcomes.entry((kind_name(*kind), outcome)).or_default() += 1;
                    }
                }
            }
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
                            defects.push(format!("{name}\t{}\t{}\t{defect}", record.function, run.under));
                        }
                    }
                    Err(failure) => {
                        defects.push(format!("{name}\t{}\t{}\t{}", record.function, run.under, failure.0));
                    }
                }
            }
        }
    }
    defects.sort();
    defects.dedup();
    eprintln!("the one derivation's outcomes over the corpus, by kind: {judged_outcomes:?}");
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
        "{} defects in {runs} runs ({answered} records answered, unsupported stops {unsupported:?}, {unformed} facts and unrecorded goals not formed), in {} kinds, the first 40 each with its count and first case:\n{}",
        defects.len(),
        kinds.len(),
        kinds
            .values()
            .take(40)
            .map(|(count, first)| format!("{count}\t{first}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(runs > 9000, "the corpus reaches functions: {runs} runs");
    assert!(answered > 0 && draft_only > 0, "{answered} records answered, {draft_only} draft-only goals");
    assert!(
        invariants > 0 && carried > 0,
        "{invariants} invariant records answered, {carried} carried invariants owed with no record"
    );
    let at_exits = judged_outcomes
        .iter()
        .filter(|((kind, _), _)| kind == "Postcondition")
        .map(|(_, count)| *count)
        .sum::<usize>();
    assert!(at_exits > 0, "the one derivation answers postconditions at exits: {judged_outcomes:?}");
}

/// The kind of a permission's verdict, for counting.
fn verdict_name(verdict: &Verdict) -> &'static str {
    match verdict {
        Verdict::Granted => "granted",
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::Refuted,
            ..
        }) => "refuted",
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::Open,
            ..
        }) => "open",
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::OverCeiling(_),
            ..
        }) => "over a ceiling",
        Verdict::Excluded(_) => "excluded",
        Verdict::Rests(_) => "resting on the members before",
    }
}

/// [PAR-1, PAR-2, PAR-3, PAR-4] the overlap permission runs over every
/// function of the corpus: for every function whose analysis phase is
/// built, in every inventory, every adjacent pair of statements and every
/// counted loop is judged, and every separation certificate, with no
/// internal failure, and a second judgment gives the same.
#[test]
fn the_permission_judgment_runs_over_every_function_of_the_corpus() {
    let mut failures = Vec::new();
    let mut pairs = std::collections::BTreeMap::<&str, usize>::new();
    let mut loops = std::collections::BTreeMap::<&str, usize>::new();
    let mut certificates = std::collections::BTreeMap::<&str, usize>::new();
    let mut stepped = Vec::new();
    let (mut functions, mut cells) = (0_usize, 0_usize);
    for case in corpus() {
        for group in &case.permissions {
            for function in &group.functions {
                let permissions = match &function.permissions {
                    Ok(permissions) => permissions,
                    Err(failure) => {
                        failures.push(format!("{}\t{}\t{}", case_name(case), function.function, failure.0));
                        continue;
                    }
                };
                functions += 1;
                for pair in &permissions.pairs {
                    *pairs.entry(verdict_name(&pair.verdict)).or_default() += 1;
                }
                for counted in &permissions.loops {
                    *loops.entry(verdict_name(&counted.verdict)).or_default() += 1;
                    cells += counted.cells.len();
                    if let Some(apart) = &counted.apart {
                        if matches!(apart, Apart::Rejected(_) | Apart::Unproved(_) | Apart::Gap(_)) {
                            let shown = format!("{apart:?}");
                            stepped.push(format!(
                                "{}\t{}\t{}",
                                case_name(case),
                                function.function,
                                shown.chars().take(400).collect::<String>()
                            ));
                        }
                        *certificates
                            .entry(match apart {
                                Apart::Holds => "holds",
                                Apart::Rejects { .. } => "rejects",
                                Apart::Rejected(_) => "rejected at a step or as a whole",
                                Apart::Unproved(_) => "not proved, a fact is not formed",
                                Apart::Gap(_) => "not judged",
                            })
                            .or_default() += 1;
                    }
                }
            }
        }
    }
    failures.sort();
    eprintln!(
        "permission over the corpus: {functions} functions, adjacent pairs {pairs:?}, counted loops {loops:?} with {cells} accumulated cells, separation certificates {certificates:?}\ncertificates not held or rejected at their target:\n{}",
        stepped.join("\n")
    );
    assert!(
        failures.is_empty(),
        "{} functions fail the permission judgment, the first 40:\n{}",
        failures.len(),
        failures.iter().take(40).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        functions > 3000 && pairs.get("granted").is_some_and(|count| *count > 0)
            && loops.get("granted").is_some_and(|count| *count > 0)
            && cells > 0,
        "the corpus reaches the permission"
    );
}

/// The KEYs the verdict ledger pairs for a permission role [PAR-1, PAR-2,
/// PAR-3]: both ends of such a pair are one KEY.
fn ledger_pairs() -> std::collections::HashSet<Key> {
    let ledger = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/ledger");
    let mut keys = std::collections::HashSet::new();
    for entry in std::fs::read_dir(ledger).expect("the ledger reads") {
        let path = entry.expect("a ledger file reads").path();
        if path.extension().is_none_or(|extension| extension != "jsonl") {
            continue;
        }
        let text = std::fs::read_to_string(path).expect("a ledger file reads");
        for line in text.lines().filter(|line| !line.trim().is_empty()) {
            let entry = json::parse(line).expect("a ledger line is JSON");
            let Some(json::Value::Array(pairs)) = entry.get("obligations") else {
                continue;
            };
            for pair in pairs {
                let Some(key) = pair.get("new") else {
                    continue;
                };
                let field = |name: &str| match key.get(name) {
                    Some(json::Value::String(text)) => Some(text.clone()),
                    _ => None,
                };
                let role = match field("role").as_deref() {
                    Some("PAR-1") => "PAR-1",
                    Some("PAR-2") => "PAR-2",
                    Some("PAR-3") => "PAR-3",
                    _ => continue,
                };
                let (Some(module), Some(function), Some(node)) = (field("module"), field("fn"), field("node")) else {
                    continue;
                };
                let n = match key.get("n") {
                    Some(json::Value::Number(n)) => u32::try_from(*n).unwrap_or(u32::MAX),
                    _ => continue,
                };
                keys.insert(Key {
                    module,
                    function,
                    node,
                    role,
                    n,
                });
            }
        }
    }
    keys
}

/// [PAR-1, PAR-2] no permission the active checker grants is refused by the
/// new one, unless the ledger pairs its KEY: for every adjacent pair and
/// counted loop of the concrete inventory, an old grant the new checker
/// refutes or excludes fails. A pair or loop the new checker only does not
/// prove, or proves where the old one did not, is counted.
#[test]
fn no_permission_the_old_checker_grants_is_refused_by_the_new() {
    let ledger = ledger_pairs();
    let mut refused = Vec::new();
    let mut counts = std::collections::BTreeMap::<String, usize>::new();
    for case in corpus() {
        for group in &case.permissions {
            let Some(old) = &group.old else {
                continue;
            };
            let old = old
                .iter()
                .map(|verdict| (&verdict.key, verdict.granted))
                .collect::<std::collections::HashMap<_, _>>();
            for function in &group.functions {
                let Ok(permissions) = &function.permissions else {
                    continue;
                };
                let judged = permissions
                    .pairs
                    .iter()
                    .map(|pair| (function.key(&pair.first, "PAR-1"), &pair.verdict))
                    .chain(
                        permissions
                            .loops
                            .iter()
                            .map(|counted| (function.key(&counted.node, "PAR-2"), &counted.verdict)),
                    );
                for (key, verdict) in judged {
                    let Some(granted) = old.get(&key) else {
                        continue;
                    };
                    let new = verdict_name(verdict);
                    *counts
                        .entry(format!("{} old {} new {new}", key.role, if *granted { "granted" } else { "refused" }))
                        .or_default() += 1;
                    if *granted && matches!(new, "refuted" | "excluded") && !ledger.contains(&key) {
                        refused.push(format!("{}\t{key:?}\t{verdict:?}", case_name(case)));
                    }
                }
            }
        }
    }
    let mut listed = Vec::new();
    for case in corpus() {
        let compared = compare_permissions(&case.permissions);
        for (key, count) in compared.counts.into_iter().filter(|(key, _)| key.starts_with("runs")) {
            *counts.entry(key).or_default() += count;
        }
        let differing = compared.lines.into_iter().filter(|line| !line.starts_with("loop: active refused, new refused"));
        listed.extend(differing.map(|line| format!("{}\t{line}", case_name(case))));
    }
    eprintln!("the old and the new permission: {counts:?}\n{}", listed.join("\n"));
    assert!(
        refused.is_empty(),
        "{} permissions the active checker grants are refused by the new one with no ledger pair:\n{}",
        refused.len(),
        refused.join("\n")
    );
    assert!(!counts.is_empty(), "the corpus compares permissions");
}

/// Where the two tables of lowering's differ over the corpus, by case and
/// function, each with its reason and the item that takes it.
const TABLES_DIFFER: &[(&str, &str, &str)] = &[(
    "par2-pos-runtime-stride-range-helper.wf",
    "rows",
    "#480: each iteration fills its own run of `width` elements with one constant through a call. The new checker \
     permits the loop because the writes mark their cells [PAR-4], and proves the runs of two iterations apart only \
     from the ordered certificate `apart(a, b) { use width times (a + 1_u64 <= b); }` (decision apart-names-are-ordered), \
     which the active rules refuse [RANGE-4]: the case takes it at the switch. Until then the cells count as shared; no \
     split recombines a run a call marks, and the loop is lowered in order",
)];

/// How the tables of one function compare, in lines.
#[derive(Default)]
struct Tables {
    counts: BTreeMap<String, usize>,
    differing: Vec<String>,
}

impl Tables {
    fn count(&mut self, what: impl Into<String>) {
        *self.counts.entry(what.into()).or_default() += 1;
    }

    /// Compares what `active` and `new` say of each loop, each pair and each
    /// run that both permit; what only the new one permits is counted.
    fn compare(&mut self, active: &FunctionOverlap, new: &FunctionOverlap, spell: impl Fn(&NodePath) -> String) {
        let shape = |split: &Split| match split {
            Split::Nothing => "nothing",
            Split::Undescribed => "undescribed",
            Split::Described { actualization: LoopActualization::Reduction { .. }, .. } => "a scalar",
            Split::Described { indexed, .. } if indexed.is_empty() => "a map",
            Split::Described { .. } => "families",
        };
        for counted in &active.loops {
            self.count(format!("active loop: {}", shape(&counted.split)));
        }
        for counted in &new.loops {
            let Some(old) = active.loops.iter().find(|old| old.statement == counted.statement) else {
                self.count(format!("loop only the new one permits: {}", shape(&counted.split)));
                continue;
            };
            self.count(format!("loop both permit: {}", shape(&old.split)));
            if old.split != counted.split {
                self.differing.push(format!("loop {}\n    active {:?}\n    new {:?}", spell(&counted.statement), old.split, counted.split));
            }
        }
        for pair in &new.pairs {
            let nodes = |pair: &[Site; 2]| pair.clone().map(|site| site.statement);
            match active.pairs.iter().find(|old| nodes(old) == nodes(pair)) {
                Some(old) if old == pair => self.count("pair both permit"),
                Some(old) => self.differing.push(format!("pair\n    active {old:?}\n    new {pair:?}")),
                None => self.count("pair only the new one permits"),
            }
        }
        for run in &new.runs {
            let known = active.runs.contains(run);
            self.count(if known { "run both permit" } else { "run the active one has not as it is" });
        }
        // Two statements a table lets overlap, in one run or as a pair.
        let together = |table: &FunctionOverlap| {
            let groups = table.runs.iter().map(Vec::as_slice).chain(table.pairs.iter().map(<[Site; 2]>::as_slice));
            let mut held = BTreeSet::new();
            for group in groups {
                for (at, first) in group.iter().enumerate().filter(|(_, first)| first.call.is_some()) {
                    held.extend(group[at + 1..].iter().map(|second| [first, second].map(|site| site.statement.components.clone())));
                }
            }
            held
        };
        let boundaries = |table: &FunctionOverlap| {
            let of = |pair: &CallStoragePair| ([&pair.first, &pair.second].map(|node| node.components.clone()), pair.conflict.clone());
            table.storage.iter().map(of).collect::<BTreeMap<_, _>>()
        };
        let (olds, news) = (boundaries(active), boundaries(new));
        for pair in together(active).intersection(&together(new)) {
            let (old, new) = (olds.get(pair), news.get(pair));
            let conflict = old.is_some_and(Option::is_some);
            self.count(format!("boundary both have: {}", if conflict { "a conflict" } else { "none" }));
            if old != new {
                let [first, second] = pair.clone().map(|components| spell(&NodePath { components }));
                self.differing.push(format!("boundary of `{first}` and `{second}`\n    active {old:?}\n    new {new:?}"));
            }
        }
    }
}

/// [PAR-1, PAR-2, PAR-4] what lowering reads is one table whichever checker
/// answers: for each loop, pair and run of the concrete inventory that both
/// permit, how the loop splits, which calls the statements hand out, and
/// which storage keeps two of them in order. The active checker permits no
/// loop without a split of it. A difference fails unless `TABLES_DIFFER`
/// lists its function.
#[test]
fn the_table_lowering_reads_is_the_same_from_either_checker() {
    let mut tables = Tables::default();
    let (mut found, mut listed, mut unplaced) = (Vec::new(), BTreeSet::new(), Vec::new());
    for case in corpus() {
        for function in case.permissions.iter().flat_map(|group| &group.functions) {
            let Some([active, new]) = &function.overlaps else {
                continue;
            };
            if let Ok(permissions) = &function.permissions && permissions.unplaced > 0 {
                unplaced.push(format!("{}\t{}\t{}", case_name(case), function.function, permissions.unplaced));
            }
            tables.compare(active, new, |node| function.spell(node));
            for line in std::mem::take(&mut tables.differing) {
                let entry = (case_name(case), function.function.as_str());
                match TABLES_DIFFER.iter().find(|(name, of, _)| (*name, *of) == entry) {
                    Some(known) => {
                        listed.insert(*known);
                    }
                    None => found.push(format!("{}\t{}\t{line}", entry.0, entry.1)),
                }
            }
        }
    }
    eprintln!("lowering's table from either checker: {:#?}\nends with no place in the state:\n{}", tables.counts, unplaced.join("\n"));
    assert!(found.is_empty(), "{} differences, the first 60:\n{}", found.len(), found.iter().take(60).cloned().collect::<Vec<_>>().join("\n"));
    assert_eq!(listed.len(), TABLES_DIFFER.len(), "each listed difference is found: {listed:?}");
    for reached in ["loop both permit: a map", "loop both permit: a scalar", "loop both permit: families", "pair both permit", "run both permit", "boundary both have: a conflict", "boundary both have: none"] {
        assert!(tables.counts.contains_key(reached), "the corpus reaches {reached}: {:?}", tables.counts);
    }
    assert!(!tables.counts.contains_key("active loop: undescribed"), "each loop the active checker permits has a split: {:?}", tables.counts);
}

/// [PAR-1, GRAM-13] the new permission's access list holds every place the
/// active checker's footprints hold: in every function of the concrete
/// inventory, each read and write the active checker gives a statement is
/// covered by an access of the same statement, a write by a write. A place
/// the list leaves out would let the statement move past a write of it, and
/// a comparison of verdicts shows that only where another access does not
/// refuse the pair already. What the comparison does not judge is counted and
/// printed.
#[test]
fn the_access_list_covers_the_old_checkers_footprints() {
    let mut covered = 0_usize;
    let (mut other_places, mut unresolved, mut unreached) = (0_usize, Vec::new(), 0_usize);
    let mut failures = Vec::new();
    for case in corpus() {
        for function in case.permissions.iter().flat_map(|group| &group.functions) {
            match &function.coverage {
                None => {}
                Some(Err(failure)) => failures.push(format!("{}\t{}\t{}", case_name(case), function.function, failure.0)),
                Some(Ok(coverage)) => {
                    covered += coverage.covered;
                    other_places += coverage.other_places;
                    unreached += coverage.unreached;
                    if coverage.unresolved > 0 {
                        unresolved.push(format!("{}\t{}\t{}", case_name(case), function.function, coverage.unresolved));
                    }
                    failures.extend(coverage.missing.iter().map(|missing| {
                        format!(
                            "{}\t{}\t{}\t{}",
                            case_name(case),
                            function.function,
                            missing.access,
                            function.spell(&missing.statement)
                        )
                    }));
                }
            }
        }
    }
    eprintln!(
        "the old checker's accesses covered: {covered}, and {other_places} of a variable of several places by another of them; statements no reached instruction belongs to: {unreached}; statements with an access the old checker does not resolve, by function:\n{}",
        unresolved.join("\n")
    );
    assert!(
        failures.is_empty(),
        "{} accesses of the active checker's footprints are not in the new checker's access list:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(covered > 0, "the corpus compares accesses");
}

/// Whether a certificate's rejection is the new checker's verdict: a rejection
/// that is not a step or the target left unproved or over a ceiling [PRF-1].
fn decided(rejection: &crate::semantic::kernel::certificate::rejection::Rejection) -> bool {
    use crate::semantic::kernel::certificate::rejection::{Condition, Disposition as Left, Rejection};
    match rejection {
        Rejection::Prf2(_) => true,
        Rejection::Prf1(prf1) => !(matches!(prf1.condition, Condition::Derivation)
            && matches!(
                prf1.derivation.as_ref().map(|derivation| derivation.disposition),
                Some(Left::Unproved | Left::OverCeiling(_))
            )),
    }
}

/// [PAR-3] a separation certificate keeps its verdict: none holds under
/// the new checker where the active one rejects it, and none is refuted
/// where the active one holds it, unless the ledger pairs its KEY. A
/// certificate with steps is rejected where a step or the certificate fails
/// [PRF-1, PRF-2], which counts as refuted. One the active checker holds and
/// the new one leaves with a pair overlapping but not refuted is counted
/// apart, as are certificates whose facts are not all formed and certificates
/// with a gap or a step left unproved; at least one certificate is judged.
#[test]
fn apart_certificates_keep_their_verdict() {
    let ledger = ledger_pairs();
    let mut differing = Vec::new();
    let mut posed = Vec::new();
    let mut counts = std::collections::BTreeMap::<&str, usize>::new();
    for case in corpus() {
        for group in &case.permissions {
            let Some(old) = &group.old else {
                continue;
            };
            let old = old
                .iter()
                .map(|verdict| (&verdict.key, verdict.granted))
                .collect::<std::collections::HashMap<_, _>>();
            for function in &group.functions {
                let Ok(permissions) = &function.permissions else {
                    continue;
                };
                for counted in &permissions.loops {
                    let Some(apart) = &counted.apart else {
                        continue;
                    };
                    let key = function.key(&counted.node, "PAR-3");
                    let holds = match apart {
                        Apart::Unproved(_) => {
                            *counts.entry("a fact is not formed: not proved").or_default() += 1;
                            continue;
                        }
                        Apart::Gap(_) => {
                            *counts.entry("a gap: not judged").or_default() += 1;
                            continue;
                        }
                        Apart::Rejected(rejection) if !decided(rejection) => {
                            *counts.entry("with steps, a step is not proved or over a ceiling").or_default() += 1;
                            continue;
                        }
                        Apart::Holds => true,
                        Apart::Rejects { .. } | Apart::Rejected(_) => false,
                    };
                    posed.push(format!("{}\t{}\t{apart:?}", case_name(case), function.function));
                    let Some(old_holds) = old.get(&key) else {
                        *counts.entry("posed, no old verdict").or_default() += 1;
                        continue;
                    };
                    let refuted = matches!(apart, Apart::Rejects { refuted: true, .. } | Apart::Rejected(_));
                    let differs = (holds && !old_holds) || (*old_holds && refuted);
                    if differs && !ledger.contains(&key) {
                        differing.push(format!("{}\t{key:?}\told holds {old_holds}\t{apart:?}", case_name(case)));
                    } else if differs {
                        *counts.entry("differs, paired in the ledger").or_default() += 1;
                    } else if *old_holds && !holds {
                        *counts.entry("old holds, new leaves a pair overlapping").or_default() += 1;
                    } else {
                        *counts.entry(if holds { "both hold" } else { "both reject" }).or_default() += 1;
                    }
                }
            }
        }
    }
    eprintln!("separation certificates: {counts:?}\nposed:\n{}", posed.join("\n"));
    assert!(
        differing.is_empty(),
        "{} separation certificates change their verdict with no ledger pair:\n{}",
        differing.len(),
        differing.join("\n")
    );
    assert!(!posed.is_empty(), "a separation certificate is posed");
}

/// The cases whose loops accumulate a cell by values [PAR-4]: each case's
/// loop that writes its cells is granted with a cell by the named row, or
/// by marks where the row is `mark`, or by either where none is named. The
/// draft judges by values the `par2-neg-` cases below the first group, which
/// the active rule refused for how the update is written; each one's ground
/// is in `research/investigations/spec-redesign/T7-TARGETS.md`.
const ACCUMULATING: &[(&str, &str)] = &[
    ("par2-pos-indexed-add-wrap.wf", "+wrap"),
    ("par2-pos-indexed-multiply-wrap.wf", "*wrap"),
    ("par2-pos-indexed-iand.wf", "iand"),
    ("par2-pos-indexed-ior.wf", "ior"),
    ("par2-pos-indexed-ixor.wf", "ixor"),
    ("par2-pos-indexed-imin.wf", "imin"),
    ("par2-pos-indexed-imax.wf", "imax"),
    ("par2-pos-indexed-band.wf", "band"),
    ("par2-pos-indexed-bor.wf", "bor"),
    ("par2-pos-indexed-bxor.wf", "bxor"),
    ("par2-pos-indexed-temporary.wf", "+wrap"),
    ("par2-pos-indexed-copied-cell.wf", "+wrap"),
    ("par2-pos-indexed-helper-call.wf", "ior"),
    ("par2-pos-indexed-aliased-updates.wf", "+wrap"),
    ("par2-pos-indexed-marks.wf", "mark"),
    ("par2-pos-indexed-constant-mark.wf", "mark"),
    ("par2-pos-indexed-fields.wf", ""),
    ("par2-pos-unsigned-saturating.wf", "+sat"),
    ("par2-neg-indexed-temporary-twice.wf", "+wrap"),
    ("par2-neg-indexed-temporary-root-read.wf", "+wrap"),
    ("par2-neg-indexed-temporary-root-write.wf", "+wrap"),
    ("par2-neg-indexed-temporary-contribution-write.wf", "+wrap"),
    ("par2-neg-indexed-temporary-chain.wf", "+wrap"),
    ("par2-neg-indexed-temporary-rebound.wf", "+wrap"),
    ("par2-neg-indexed-temporary-borrow.wf", "+wrap"),
    ("par2-neg-indexed-mark-constants.wf", "mark"),
    ("par2-neg-indexed-mark-operation.wf", ""),
    ("par2-neg-indexed-field-whole-write.wf", ""),
    ("par2-neg-indexed-field-sibling-read.wf", "+wrap"),
    ("par2-neg-indexed-copied-cell-twice.wf", "+wrap"),
    ("par2-neg-indexed-contribution-read.wf", "+wrap"),
    ("par2-neg-indexed-copied-cell-root-read.wf", "+wrap"),
];

/// The cases whose loop leaves two iterations' accesses overlapping: a cell
/// that [PAR-4] does not accumulate, or a read it does not prove apart from
/// the cell.
const NOT_ACCUMULATING: &[&str] = &[
    "par2-neg-indexed-temporary-index-write.wf",
    "par2-neg-signed-saturating.wf",
    "par2-neg-indexed-mark-subscript-read.wf",
    "par2-neg-indexed-copied-cell-wrong-cell.wf",
];

/// One counted loop of a case: its function, its verdict and its cells' rows.
type CaseLoop = (&'static str, &'static str, &'static [&'static str]);

/// Each helper case's loops, with what [PAR-4] gives them through a call:
/// the function, the verdict and the cells. `mark`'s own loop writes the
/// element at its binder and is granted. A caller's loop is refused where
/// the callee writes the referent by two rows, reads it other than as an
/// accumulation's old value (a check, a value that reaches a branch), calls
/// itself, or writes a value that is no accumulation. A callee's read of the
/// referent's length refuses nothing.
const HELPERS: &[(&str, &[CaseLoop])] = &[
    (
        "par2-neg-indexed-helper-aliased-operations.wf",
        &[("reduce", "refuted", &["+wrap", "*wrap"])],
    ),
    ("par2-neg-indexed-helper-aliased-read.wf", &[("reduce", "refuted", &["+wrap"])]),
    (
        "par2-neg-indexed-helper-argument-read.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "granted", &["ior"])],
    ),
    (
        "par2-neg-indexed-helper-check-before-update.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    (
        "par2-neg-indexed-helper-mixed-operations.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &["ixor", "ior"])],
    ),
    (
        "par2-neg-indexed-helper-recursive.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    ("par2-neg-indexed-helper-unsummarized.wf", &[("reduce", "refuted", &[])]),
];

/// Each counted loop of a case's concrete inventory: its function, verdict
/// and cells.
fn case_loops(case: &CaseRecords) -> Vec<(String, String, Vec<String>)> {
    let mut loops = Vec::new();
    for group in case.permissions.iter().filter(|group| group.old.is_some()) {
        for function in &group.functions {
            let Ok(permissions) = &function.permissions else {
                continue;
            };
            for counted in &permissions.loops {
                let cells = counted
                    .cells
                    .iter()
                    .map(|cell| match &cell.accumulation {
                        Accumulation::Row(row) => (*row).to_owned(),
                        Accumulation::Mark(_) => "mark".to_owned(),
                    })
                    .collect();
                loops.push((function.function.clone(), verdict_name(&counted.verdict).to_owned(), cells));
            }
        }
    }
    loops
}

/// [PAR-4] accumulation by values over the cases that name it: in each
/// accumulating case some loop is granted with cells, each by the case's row
/// where it names one; in each case that does not accumulate, some loop is
/// left overlapping; and each helper case's loops are as `HELPERS` states.
#[test]
fn the_named_cases_accumulate_as_par4_reads_them() {
    let cases = corpus()
        .iter()
        .map(|case| (case_name(case).to_owned(), case))
        .collect::<std::collections::HashMap<_, _>>();
    let mut wrong = Vec::new();
    for (name, row) in ACCUMULATING {
        let loops = case_loops(cases.get(*name).unwrap_or_else(|| panic!("{name} is in the corpus")));
        let granted = loops.iter().any(|(_, verdict, cells)| {
            verdict == "granted" && !cells.is_empty() && (row.is_empty() || cells.iter().all(|cell| cell.as_str() == *row))
        });
        if !granted {
            wrong.push(format!("{name}: no loop is granted accumulating by {row:?}: {loops:?}"));
        }
    }
    for name in NOT_ACCUMULATING {
        let loops = case_loops(cases.get(*name).unwrap_or_else(|| panic!("{name} is in the corpus")));
        if !loops.iter().any(|(_, verdict, _)| matches!(verdict.as_str(), "refuted" | "open")) {
            wrong.push(format!("{name}: every loop is granted or excluded: {loops:?}"));
        }
    }
    for (name, expected) in HELPERS {
        let loops = case_loops(cases.get(*name).unwrap_or_else(|| panic!("{name} is in the corpus")));
        let expected = expected
            .iter()
            .map(|(function, verdict, cells)| {
                (
                    (*function).to_owned(),
                    (*verdict).to_owned(),
                    cells.iter().map(|cell| (*cell).to_owned()).collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        if loops != expected {
            wrong.push(format!("{name}: {loops:?}, where PAR-4 gives {expected:?}"));
        }
    }
    // One iteration updates `cells[i]` and `cells[i + 1]` by one row.
    let shapes = case_loops(cases.get("par2-pos-indexed-shapes.wf").expect("par2-pos-indexed-shapes.wf is in the corpus"));
    let two = shapes.iter().find(|(function, _, _)| function == "overlapping_maps");
    if !two.is_some_and(|(_, verdict, cells)| verdict == "granted" && !cells.is_empty() && cells.iter().all(|cell| cell == "+wrap")) {
        wrong.push(format!("par2-pos-indexed-shapes: overlapping_maps accumulates by +wrap: {shapes:?}"));
    }
    let helpers = cases.keys().filter(|name| name.starts_with("par2-neg-indexed-helper-")).count();
    assert_eq!(helpers, HELPERS.len(), "every helper case is stated");
    assert!(wrong.is_empty(), "{} cases do not accumulate as PAR-4 reads them:\n{}", wrong.len(), wrong.join("\n"));
}

/// Just enough JSON to read a ledger line.
mod json {
    #[derive(Debug)]
    pub(super) enum Value {
        /// `true`, `false` or `null`, which no reader here looks into.
        Word,
        Number(i64),
        String(String),
        Array(Vec<Value>),
        Object(Vec<(String, Value)>),
    }

    impl Value {
        pub(super) fn get(&self, name: &str) -> Option<&Value> {
            match self {
                Self::Object(fields) => fields.iter().find(|(field, _)| field == name).map(|(_, value)| value),
                _ => None,
            }
        }
    }

    pub(super) fn parse(text: &str) -> Option<Value> {
        let bytes = text.as_bytes();
        let mut at = 0;
        let value = value(bytes, &mut at)?;
        skip(bytes, &mut at);
        (at == bytes.len()).then_some(value)
    }

    fn skip(bytes: &[u8], at: &mut usize) {
        while bytes.get(*at).is_some_and(u8::is_ascii_whitespace) {
            *at += 1;
        }
    }

    fn value(bytes: &[u8], at: &mut usize) -> Option<Value> {
        skip(bytes, at);
        match *bytes.get(*at)? {
            b'{' => {
                *at += 1;
                let mut fields = Vec::new();
                loop {
                    skip(bytes, at);
                    if bytes.get(*at) == Some(&b'}') {
                        *at += 1;
                        return Some(Value::Object(fields));
                    }
                    let Value::String(name) = value(bytes, at)? else {
                        return None;
                    };
                    skip(bytes, at);
                    (bytes.get(*at) == Some(&b':')).then_some(())?;
                    *at += 1;
                    fields.push((name, value(bytes, at)?));
                    skip(bytes, at);
                    if bytes.get(*at) == Some(&b',') {
                        *at += 1;
                    }
                }
            }
            b'[' => {
                *at += 1;
                let mut items = Vec::new();
                loop {
                    skip(bytes, at);
                    if bytes.get(*at) == Some(&b']') {
                        *at += 1;
                        return Some(Value::Array(items));
                    }
                    items.push(value(bytes, at)?);
                    skip(bytes, at);
                    if bytes.get(*at) == Some(&b',') {
                        *at += 1;
                    }
                }
            }
            b'"' => {
                *at += 1;
                let mut text = Vec::new();
                loop {
                    match *bytes.get(*at)? {
                        b'"' => {
                            *at += 1;
                            return String::from_utf8(text).ok().map(Value::String);
                        }
                        b'\\' => {
                            let escaped = *bytes.get(*at + 1)?;
                            text.push(match escaped {
                                b'n' => b'\n',
                                b't' => b'\t',
                                other => other,
                            });
                            *at += 2;
                        }
                        other => {
                            text.push(other);
                            *at += 1;
                        }
                    }
                }
            }
            b't' if bytes[*at..].starts_with(b"true") => {
                *at += 4;
                Some(Value::Word)
            }
            b'f' if bytes[*at..].starts_with(b"false") => {
                *at += 5;
                Some(Value::Word)
            }
            b'n' if bytes[*at..].starts_with(b"null") => {
                *at += 4;
                Some(Value::Word)
            }
            _ => {
                let start = *at;
                while bytes.get(*at).is_some_and(|byte| byte.is_ascii_digit() || *byte == b'-') {
                    *at += 1;
                }
                std::str::from_utf8(&bytes[start..*at]).ok()?.parse().ok().map(Value::Number)
            }
        }
    }
}
