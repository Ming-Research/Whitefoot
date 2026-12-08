//! One check of every conformance case with the new checker's recordings on,
//! shared by the tests that read them: the type properties (C11), the
//! relation formation (C5), the state (C2) and the fact sources over it
//! (C4), each beside the active checker, which stays the acceptance path.
//! These tests read what the recordings saw, and the property test also each
//! case's first refusal.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use super::conformance_walk::{cases_in, check_case, conformance_cases, over_cases};
use crate::semantic::kernel::certificate::{Outcome as Certified, form};
use crate::semantic::kernel::certificate::recording::{NotPosed, Records as CertificateRecords, Recording as Certificates};
use crate::semantic::kernel::certificate::rejection::Rejection;
use crate::semantic::kernel::derive::Outcome;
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

/// [DER-1, PRF-1] the new derivation proves no local invariant or
/// postcondition the active checker refutes. A case the active checker
/// refuses at a local invariant, naming it as refuted, has no function whose
/// state is not contradictory there and whose invariant of that name the new
/// derivation proves, or, for an invariant with a certificate, whose
/// certificate holds on the stand-in's facts. A case it refuses at a postcondition as refuted [FN-9] has no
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
                    let holds = if posed.certificate {
                        summary
                            .certified
                            .iter()
                            .any(|row| row.node == posed.node && row.verdict == Ok(Certified::Holds))
                    } else {
                        posed.outcome == Some(Outcome::Proved)
                    };
                    if holds && refusal.contains(&posed.name) {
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
            let states = States::keeping(&[]);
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
fn json_string(text: &str, key: &str) -> Option<String> {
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
            let render = rejection.render();
            let field = |key: &str| render.lines().find_map(|line| line.strip_prefix(key)).unwrap_or_default();
            let words = match rejection {
                Rejection::Prf1(_) => field("condition: ").to_owned(),
                Rejection::Prf2(payload) => format!(
                    "`{}`, found by {}{}",
                    payload.name,
                    field("found by: "),
                    payload
                        .takes
                        .map_or_else(String::new, |takes| format!("; values its instance takes: {takes}"))
                ),
            };
            format!("rejects {}: {words}", rejection.rule())
        }
        Ok(Certified::TargetNotDerived(judgment)) => format!(
            "rejects REL-6: the target is not derived with the steps, {}",
            match judgment.outcome {
                Outcome::Refuted => "refuted",
                Outcome::OverCeiling(_) => "over a ceiling",
                Outcome::Open { .. } | Outcome::Proved => "unproved",
            }
        ),
        Ok(Certified::Unsupported(why)) => format!("not judged: {why}"),
        Err(NotPosed::Retired(retired)) => format!("not posed: the draft grammar refuses a {retired:?} step"),
    }
}

/// [PRF-1, PRF-2] every certificate of both case directories is judged
/// beside the active checker and against its target: each local
/// invariant's certificate is judged on the stand-in's facts twice, the
/// second time on a state formed again, with no internal failure and the
/// same verdict, and one whose function has no state by its formation
/// alone; and no case whose ledger target rejects citing PRF-1 or PRF-2
/// has every certificate it judges holding. A row per certificate gives its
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
    let (mut judged, mut skipped) = (0_usize, 0_usize);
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
            let summary = match &record.derivation {
                Ok(summary) => summary,
                Err(failure) if record.outcome.is_ok() => {
                    failures.push(format!("{id}\t{}\tthe judgment fails: {}", record.function, failure.0));
                    continue;
                }
                Err(_) => continue,
            };
            skipped += summary.skipped;
            for row in &summary.certified {
                reached.insert(row.node.clone());
                let words = verdict_words(&row.verdict);
                *tally
                    .entry(words.split(':').next().unwrap_or_default().to_owned())
                    .or_default() += 1;
                if let Ok(verdict) = &row.verdict
                    && !matches!(verdict, Certified::Unsupported(_))
                {
                    judged += 1;
                    verdicts.push(verdict.clone());
                }
                rows.insert(format!("{id}\t{}\t{}\t{old}\t{target_words}\t{words}", record.function, row.name));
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
            *tally
                .entry(words.split(':').next().unwrap_or_default().to_owned())
                .or_default() += 1;
            if let Ok(Some(verdict @ Certified::Rejected(_))) = formed {
                judged += 1;
                verdicts.push(verdict);
            }
            rows.insert(format!("{id}\t-\t{}\t{old}\t{target_words}\t{words}", certificate.name));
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
            *tally
                .entry(words.split(':').next().unwrap_or_default().to_owned())
                .or_default() += 1;
            rows.insert(format!("{id}\t-\t-\t{old}\t{target_words}\t{words}"));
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
        "certificates over the corpus: {} cases, {} rows, {judged} judged, {skipped} stand-in facts skipped, {tally:?}\ncase\tfunction\tinvariant\tactive checker\ttarget\tnew checker\n{}",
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
    assert!(judged > 0, "the corpus judges certificates");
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
