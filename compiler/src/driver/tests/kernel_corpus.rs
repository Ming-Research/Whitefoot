//! One check of every conformance case with the checker's recordings on,
//! shared by the tests that read them: the state, the fact sources over it,
//! the derivation, the overlap permission, and the redundancy judgments over
//! the forms it keeps.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::permission::recording::{GroupRecord, Recording as Permissions};
use crate::semantic::kernel::permission::{Accumulation, Apart, Disposition, Overlapping, Verdict};
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::semantic::kernel::sources::{ExitAnswer, Slot};
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};
use crate::semantic::tests::kernel_derive::redundancy::{Judged, judge_forms};

/// Why no source is formed where a position's type is over the carrying limit.
const OVER_CARRYING_LIMIT: &str = "a type at a position is over INV-2's limit";

/// What one case's check recorded, and its first refusal, if any.
pub(super) struct CaseRecords {
    pub(super) case: PathBuf,
    pub(super) refusal: Option<String>,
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
        let names = ["const2-neg-direct-range-element-written-argument","const2-run-direct-range-of-a-constant","eff2-measure-argument-covered","eff2-measure-argument-missing","eff2-measure-argument-precise","eff2-pos-measure-argument-shapes-and-calls","eff2-pos-measure-argument-through-formal","eff5-cap-argument-beside-append","eff5-direct-range-borrow-apart","eff5-direct-range-borrow-overlap","eff5-direct-range-copy-apart","eff5-direct-range-copy-overlap","eff5-len-argument-beside-append","eff5-neg-element-len-beside-append","eff5-neg-partly-overlapping-direct-ranges","eff5-pos-element-len-beside-another-append","eff5-pos-separate-direct-reslices","msr1-neg-direct-range-element-page-count-borrow","op10-pos-direct-range-element-window-operand","op4-neg-a-direct-range-write-renews-the-element","op4-neg-direct-paged-run-offset","op4-neg-direct-range-field-assignment","op4-neg-direct-reslice-assignment-3","op4-neg-direct-reslice-assignment-99","op4-neg-range-before-page-count-borrow","op4-neg-run-field-before-element-assignment","op4-neg-segment-range-element-borrow","op4-pos-direct-range-field-assignment","op4-pos-run-field-after-element-assignment","par3-neg-shifted-direct-reslices","par3-pos-separate-direct-ranges","ref2-neg-direct-range-element-after-take-back","ref4-direct-range-borrow-overrun","ref4-direct-range-copy-overrun","ref4-direct-range-length-outer-overrun","ref4-direct-range-reslice-overrun","ref4-run-direct-paged-elements","ref4-run-direct-paged-writes","ref4-run-direct-range-writes","ref4-run-direct-reslice-elements"];
        let cases: Vec<_> = cases
            .into_iter()
            .filter(|path| {
                path.file_stem()
                    .and_then(|stem| stem.to_str())
                    .is_some_and(|stem| names.contains(&stem))
            })
            .collect();
        eprintln!("w2114 cases: {}", cases.len());
        over_cases(&cases, case_records)
            .into_iter()
            .map(|(_, records)| records)
            .collect()
    })
}

/// One case checked with the recordings on.
fn case_records(path: &Path) -> CaseRecords {
    let states = States::with_sources_and_forms();
    let permissions = Permissions::start();
    let refusal = check_case(path);
    let permissions = permissions.finish();
    let (states, kept) = states.finish();
    // Judged once every recording has finished, so that forming the kept
    // forms' states again records nothing.
    let redundancy = judge_forms(&kept, 2).map_err(|failure| failure.0);
    CaseRecords {
        case: path.to_path_buf(),
        refusal,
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
            .map(|character| {
                if character.is_ascii_digit() {
                    '#'
                } else {
                    character
                }
            })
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
    case.case
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("?")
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
    let (mut functions, mut joins, mut bounds, mut contradictory) =
        (0_usize, 0_usize, 0_usize, 0_usize);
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
                Err(failure) => failures.push(format!(
                    "{}\t{}\t{}",
                    case_name(case),
                    record.function,
                    failure.0
                )),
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
        failures
            .iter()
            .take(40)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        functions > 3000 && joins > 0 && bounds > 0 && intervals > 0,
        "the corpus reaches the derivation"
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

/// A kind's name, its conjunct apart.
fn kind_name(kind: RecordKind) -> String {
    match kind {
        RecordKind::RangeFormation(_) => "RangeFormation".to_owned(),
        other => format!("{other:?}"),
    }
}

/// The string value of `key` in one line of JSON, spaced or not.
pub(super) fn json_string(text: &str, key: &str) -> Option<String> {
    let at = text.find(&format!("\"{key}\""))? + key.len() + 2;
    let rest = text[at..]
        .trim_start()
        .strip_prefix(':')?
        .trim_start()
        .strip_prefix('"')?;
    Some(rest[..rest.find('"')?].to_owned())
}

/// [STATE-2, DER-1] the fact sources answer for every form: for every
/// function of every conformance case, under a derivation that gives each
/// value its type's range and judges every goal proved, again under one that
/// judges every goal open, and judged by the one derivation through the
/// checker's one path, twice on a state formed again with the same answers,
/// the walk forms with no state failure; every record of the kinds it
/// answers is answered, a postcondition's once per exit and a loop header
/// invariant's at its base input, or listed as an unsupported stop with
/// why; each of the checker's own records is answered; no two
/// obligations share a key; and every fact names only interned values and
/// compares only integers. Invariant records are among those answered, and
/// carried invariants among the checker's own [INV-2]. The one
/// derivation's outcomes are printed by kind, and it answers postconditions
/// at exits.
#[test]
fn the_sources_answer_every_record_of_the_corpus() {
    let mut runs = 0_usize;
    let mut answered = 0_usize;
    let mut invariants = 0_usize;
    let mut own = 0_usize;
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
                        Slot::Unanswered | Slot::Condition(_) | Slot::Unowed => Vec::new(),
                    };
                    for answer in answers {
                        let outcome = if answer.contradictory == Some(true) {
                            "proved in a contradictory state"
                        } else {
                            outcome_name(&answer.outcome)
                        };
                        *judged_outcomes
                            .entry((kind_name(*kind), outcome))
                            .or_default() += 1;
                    }
                }
            }
            for run in &record.sources {
                runs += 1;
                match &run.audit {
                    Ok(audit) => {
                        answered += audit.answered;
                        invariants += audit.invariants;
                        own += audit.own;
                        carried += audit.carried;
                        unformed += audit.unformed;
                        for why in &audit.unsupported {
                            let kind = format!("{why:?}");
                            let kind = kind.split(['(', ' ']).next().unwrap_or_default().to_owned();
                            *unsupported.entry(kind).or_default() += 1;
                        }
                        for defect in &audit.defects {
                            defects.push(format!(
                                "{name}\t{}\t{}\t{defect}",
                                record.function, run.under
                            ));
                        }
                    }
                    // INV-2 rejects the function before any derivation runs.
                    Err(failure) if failure.0 == OVER_CARRYING_LIMIT => {}
                    Err(failure) => {
                        defects.push(format!(
                            "{name}\t{}\t{}\t{}",
                            record.function, run.under, failure.0
                        ));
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
            .map(|character| {
                if character.is_ascii_digit() {
                    '#'
                } else {
                    character
                }
            })
            .collect::<String>();
        kinds.entry(kind).or_insert((0, defect)).0 += 1;
    }
    assert!(
        defects.is_empty(),
        "{} defects in {runs} runs ({answered} records answered, unsupported stops {unsupported:?}, {unformed} facts and own goals not formed), in {} kinds, the first 40 each with its count and first case:\n{}",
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
    assert!(
        answered > 0 && own > 0,
        "{answered} shared records answered, {own} of the checker's own"
    );
    assert!(
        invariants > 0 && carried > 0,
        "{invariants} invariant records answered, {carried} carried invariants owed with no record"
    );
    let at_exits = judged_outcomes
        .iter()
        .filter(|((kind, _), _)| kind == "Postcondition")
        .map(|(_, count)| *count)
        .sum::<usize>();
    assert!(
        at_exits > 0,
        "the one derivation answers postconditions at exits: {judged_outcomes:?}"
    );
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
                        failures.push(format!(
                            "{}\t{}\t{}",
                            case_name(case),
                            function.function,
                            failure.0
                        ));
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
                        if matches!(
                            apart,
                            Apart::Rejected(_) | Apart::Unproved(_) | Apart::Gap(_)
                        ) {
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
        failures
            .iter()
            .take(40)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        functions > 3000
            && pairs.get("granted").is_some_and(|count| *count > 0)
            && loops.get("granted").is_some_and(|count| *count > 0)
            && cells > 0,
        "the corpus reaches the permission"
    );
}

/// The cases whose loops accumulate a cell by values [PAR-4]: each case's loop that writes its
/// cells is granted with a cell by the named row, or by marks where the row is `mark`, or by either
/// where none is named. The specification judges by values the `par2-neg-` cases below the first
/// group; each one's ground is in `research/investigations/spec-redesign/T7-TARGETS.md`.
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
    ("par2-pos-indexed-fields-test-undecided.wf", ""),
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
    (
        "par2-neg-indexed-helper-aliased-read.wf",
        &[("reduce", "refuted", &["+wrap"])],
    ),
    (
        "par2-neg-indexed-helper-argument-read.wf",
        &[
            ("mark", "granted", &["ior"]),
            ("reduce", "granted", &["ior"]),
        ],
    ),
    (
        "par2-neg-indexed-helper-check-before-update.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    (
        "par2-neg-indexed-helper-mixed-operations.wf",
        &[
            ("mark", "granted", &["ior"]),
            ("reduce", "refuted", &["ixor", "ior"]),
        ],
    ),
    (
        "par2-neg-indexed-helper-recursive.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    (
        "par2-neg-indexed-helper-unsummarized.wf",
        &[("reduce", "refuted", &[])],
    ),
];

/// Each counted loop of a case's concrete inventory: its function, verdict
/// and cells.
fn case_loops(case: &CaseRecords) -> Vec<(String, String, Vec<String>)> {
    let mut loops = Vec::new();
    for group in case.permissions.iter().filter(|group| group.concrete) {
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
                loops.push((
                    function.function.clone(),
                    verdict_name(&counted.verdict).to_owned(),
                    cells,
                ));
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
        let loops = case_loops(
            cases
                .get(*name)
                .unwrap_or_else(|| panic!("{name} is in the corpus")),
        );
        let granted = loops.iter().any(|(_, verdict, cells)| {
            verdict == "granted"
                && !cells.is_empty()
                && (row.is_empty() || cells.iter().all(|cell| cell.as_str() == *row))
        });
        if !granted {
            wrong.push(format!(
                "{name}: no loop is granted accumulating by {row:?}: {loops:?}"
            ));
        }
    }
    for name in NOT_ACCUMULATING {
        let loops = case_loops(
            cases
                .get(*name)
                .unwrap_or_else(|| panic!("{name} is in the corpus")),
        );
        if !loops
            .iter()
            .any(|(_, verdict, _)| matches!(verdict.as_str(), "refuted" | "open"))
        {
            wrong.push(format!(
                "{name}: every loop is granted or excluded: {loops:?}"
            ));
        }
    }
    for (name, expected) in HELPERS {
        let loops = case_loops(
            cases
                .get(*name)
                .unwrap_or_else(|| panic!("{name} is in the corpus")),
        );
        let expected = expected
            .iter()
            .map(|(function, verdict, cells)| {
                (
                    (*function).to_owned(),
                    (*verdict).to_owned(),
                    cells
                        .iter()
                        .map(|cell| (*cell).to_owned())
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        if loops != expected {
            wrong.push(format!("{name}: {loops:?}, where PAR-4 gives {expected:?}"));
        }
    }
    // One iteration updates `cells[i]` and `cells[i + 1]` by one row.
    let shapes = case_loops(
        cases
            .get("par2-pos-indexed-shapes.wf")
            .expect("par2-pos-indexed-shapes.wf is in the corpus"),
    );
    let two = shapes
        .iter()
        .find(|(function, _, _)| function == "overlapping_maps");
    if !two.is_some_and(|(_, verdict, cells)| {
        verdict == "granted" && !cells.is_empty() && cells.iter().all(|cell| cell == "+wrap")
    }) {
        wrong.push(format!(
            "par2-pos-indexed-shapes: overlapping_maps accumulates by +wrap: {shapes:?}"
        ));
    }
    let helpers = cases
        .keys()
        .filter(|name| name.starts_with("par2-neg-indexed-helper-"))
        .count();
    assert_eq!(helpers, HELPERS.len(), "every helper case is stated");
    assert!(
        wrong.is_empty(),
        "{} cases do not accumulate as PAR-4 reads them:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

#[test]
fn tmp_w2114_state() {
    the_state_builds_for_every_form_of_the_corpus();
}

#[test]
fn tmp_w2114_derivation() {
    the_derivation_runs_over_every_function_of_the_corpus();
}

#[test]
fn tmp_w2114_sources() {
    the_sources_answer_every_record_of_the_corpus();
}

#[test]
fn tmp_w2114_permission() {
    the_permission_judgment_runs_over_every_function_of_the_corpus();
}
