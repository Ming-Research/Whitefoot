//! One check of every conformance case with the new checker's recordings on,
//! shared by the tests that read them: the type properties (C11), the
//! relation formation (C5), the state (C2), the fact sources over it (C4),
//! the overlap permission (C9) and the redundancy judgments over the forms
//! it keeps (C8), each beside the active checker, which stays the
//! acceptance path.
//! These tests read what the recordings saw, and the property and
//! redundancy tests also each case's first refusal.

use std::path::PathBuf;
use std::sync::OnceLock;

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::property::recording::{Record as PropertyRecord, Recording as Properties};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::permission::recording::{GroupRecord, Key, Recording as Permissions};
use crate::semantic::kernel::permission::{Accumulation, Apart, Disposition, Overlapping, Verdict};
use crate::semantic::kernel::state::recording::{Recording as States, StateRecord};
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
        over_cases(&cases, |path| {
            let properties = Properties::start();
            let relations = Relations::start();
            let states = States::with_sources_and_forms();
            let permissions = Permissions::start();
            let refusal = check_case(path);
            let (properties, relations, permissions) = (properties.finish(), relations.finish(), permissions.finish());
            let (states, kept) = states.finish();
            // Judged once every recording has finished, so that forming the
            // kept forms' states again records nothing.
            let redundancy = judge_forms(&kept, &relations, 2).map_err(|failure| failure.0);
            (refusal, properties, relations, states, permissions, redundancy)
        })
        .into_iter()
        .map(|(case, (refusal, properties, relations, states, permissions, redundancy))| CaseRecords {
            case,
            refusal,
            properties,
            relations,
            states,
            permissions,
            redundancy,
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
        let name = case_name(case);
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
            disposition: Disposition::OverCeiling,
            ..
        }) => "over a ceiling",
        Verdict::Excluded(_) => "excluded",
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
                        *certificates
                            .entry(match apart {
                                Apart::Holds => "holds",
                                Apart::Rejects { .. } => "rejects",
                                Apart::NotPosed => "not posed",
                                Apart::NotYetJudgeable => "not yet judgeable",
                            })
                            .or_default() += 1;
                    }
                }
            }
        }
    }
    failures.sort();
    eprintln!(
        "permission over the corpus: {functions} functions, adjacent pairs {pairs:?}, counted loops {loops:?} with {cells} accumulated cells, separation certificates {certificates:?}"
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
    eprintln!("the old and the new permission: {counts:?}");
    assert!(
        refused.is_empty(),
        "{} permissions the active checker grants are refused by the new one with no ledger pair:\n{}",
        refused.len(),
        refused.join("\n")
    );
    assert!(!counts.is_empty(), "the corpus compares permissions");
}

/// [PAR-3] a posed separation certificate keeps its verdict: none holds under
/// the new checker where the active one rejects it, and none is refuted
/// where the active one holds it, unless the ledger pairs its KEY. One the
/// active checker holds and the new one does not prove is counted as not
/// yet judgeable, as are certificates with steps and those not posed; at
/// least one certificate is posed.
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
                        Apart::NotPosed => {
                            *counts.entry("not posed").or_default() += 1;
                            continue;
                        }
                        Apart::NotYetJudgeable => {
                            *counts.entry("with steps, not yet judgeable").or_default() += 1;
                            continue;
                        }
                        Apart::Holds => true,
                        Apart::Rejects { .. } => false,
                    };
                    posed.push(format!("{}\t{}\t{apart:?}", case_name(case), function.function));
                    let Some(old_holds) = old.get(&key) else {
                        *counts.entry("posed, no old verdict").or_default() += 1;
                        continue;
                    };
                    let refuted = matches!(apart, Apart::Rejects { refuted: true, .. });
                    let differs = (holds && !old_holds) || (*old_holds && refuted);
                    if differs && !ledger.contains(&key) {
                        differing.push(format!("{}\t{key:?}\told holds {old_holds}\t{apart:?}", case_name(case)));
                    } else if differs {
                        *counts.entry("differs, paired in the ledger").or_default() += 1;
                    } else if *old_holds && !holds {
                        *counts.entry("old holds, new not proved: not yet judgeable").or_default() += 1;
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
];

/// The cases whose loop leaves two iterations' accesses overlapping: a cell
/// that [PAR-4] does not accumulate, or a read it does not prove apart from
/// the cell.
const NOT_ACCUMULATING: &[&str] = &[
    "par2-neg-indexed-temporary-index-write.wf",
    "par2-neg-signed-saturating.wf",
    "par2-neg-indexed-mark-subscript-read.wf",
    "par2-neg-indexed-copied-cell-root-read.wf",
    "par2-neg-indexed-copied-cell-wrong-cell.wf",
];

/// One counted loop of a case: its function, its verdict and its cells' rows.
type CaseLoop = (&'static str, &'static str, &'static [&'static str]);

/// Each helper case's loops, with what [PAR-4] gives them through a call:
/// the function, the verdict and the cells. `mark`'s own loop writes the
/// element at its binder and is granted; a caller's loop is refused where
/// the callee writes the referent by two rows, reads it other than as an
/// accumulation's old value (a length, a check, a value that reaches a
/// branch), calls itself, or writes a value that is no accumulation.
const HELPERS: &[(&str, &[CaseLoop])] = &[
    (
        "par2-neg-indexed-helper-aliased-operations.wf",
        &[("reduce", "refuted", &["+wrap", "*wrap"])],
    ),
    ("par2-neg-indexed-helper-aliased-read.wf", &[("reduce", "refuted", &["+wrap"])]),
    (
        "par2-neg-indexed-helper-argument-read.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    (
        "par2-neg-indexed-helper-check-before-update.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &[])],
    ),
    (
        "par2-neg-indexed-helper-mixed-operations.wf",
        &[("mark", "granted", &["ior"]), ("reduce", "refuted", &["ixor"])],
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
                    .map(|cell| match cell.accumulation {
                        Accumulation::Row(row) => row.to_owned(),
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
