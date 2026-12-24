//! The shortcut study (#790): the new checker's one derivation over every
//! function of a downstream program with its shortcut on and off, beside the
//! active checker, which accepts the program as always.
//!
//! The command line runs no derivation, and the draft's rules reject the
//! pinned Firn before the derivation runs, so the study checks the program
//! under the active rules while a recording hands each built function to the
//! study (`Recording::visiting`), and judges its fact sources there. The
//! ignored test [`shortcut_study_over_downstream`] runs on demand over a
//! pinned downstream checkout; the other tests run the same functions over a
//! small program and show that the comparison names a wrong answer.
//!
//! - `check` judges each function in both settings with the walk's
//!   contradiction question asked, as the compiler's tests judge, and fails
//!   on any answer that differs.
//! - `time` judges each function in both settings as the checker would, with
//!   no contradiction question: once to warm the function's memory and
//!   compare the answers, then `rounds` rounds that alternate the settings,
//!   keeping each function's fastest round, and a few rounds with the
//!   derivation's phases timed.
//! - `compare` records what the active checker answered for each record and
//!   compares it with the new checker's, as the corpus test does
//!   (`compare_old_new`); it names each record the active checker discharged
//!   and the new one does not prove, with why, and counts by kind and reason
//!   the records the new one leaves unanswered. It asks whether a proved
//!   goal's state is contradictory only in the functions with a goal the new
//!   checker proves and the active one does not.
//! - `permission` compares the two checkers' permission of each adjacent pair,
//!   run and counted loop, and names each on which they differ and each loop
//!   the new one refuses, with why.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use super::kernel_corpus::{OldNew, compare_old_new, contradiction_unasked};
use crate::ir::IrFunction;
use crate::semantic::{AnalysisInputs, RelationPlace};
use crate::semantic::kernel::derive::phases::{self, Seconds};
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::permission::recording::{GroupRecord, Key, Recording as Permissions};
use crate::semantic::kernel::permission::{Exclusion, PairPermission, Permissions as NewPermissions, Verdict, report};
use crate::semantic::kernel::redundancy::{self, Posed};
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::obligations;
use crate::semantic::kernel::sources::{self, Answer, Context, ExitAnswer, Names, Slot, Sources, Unsupported, Vacuity};
use crate::semantic::kernel::state::recording::{ActiveAnswers, JudgedSources, Recording as States, StateRecord};
use crate::semantic::kernel::state::{State, StateFailure, Types};
use crate::semantic::model::CheckedFunction;
use crate::{CompilerLimits, NodePath, RuleSet, SourceInput};

/// The two settings of the shortcut, the first the checker's.
const SETTINGS: [(&str, Shortcuts); 2] = [("on", Shortcuts::On), ("off", Shortcuts::Off)];

/// The rounds of each function that time the derivation's phases.
const PHASE_ROUNDS: usize = 3;

/// What the closure the architect's condition weighs would cost for each
/// obligation it proves, in seconds: the top of the 1 to 3 microseconds
/// `research/investigations/derivation-shortcuts/RESULTS.md` measured.
const CLOSURE_SECONDS_PER_OBLIGATION: f64 = 3.0e-6;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    Check,
    Time,
    Compare,
    Permission,
}

/// How a study runs.
#[derive(Clone, Copy)]
struct Plan {
    mode: Mode,
    /// The rounds that time each function, in `Mode::Time`.
    rounds: usize,
    /// A change to the answers of the setting that is on before the two are
    /// compared, which a test uses to show a wrong answer is named.
    tamper: Option<fn(&mut Sources)>,
    /// The one function a test studies, where it studies one.
    only: Option<&'static str>,
    /// The share of the functions this study judges, as the index of its
    /// shard and the number of shards: a function belongs to the shard its
    /// name's hash selects, so the shards partition a program's functions.
    shard: Option<(u64, u64)>,
}

/// The shard a function name belongs to among `count`, by the FNV-1a hash
/// of its bytes, which no run or machine changes.
pub(super) fn shard_of(name: &str, count: u64) -> u64 {
    let hash = name.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3));
    hash % count
}

/// What a function's derivations cost in one setting.
#[derive(Clone, Copy, Default)]
struct Spent {
    judge: Duration,
    phases: Seconds,
    probes: usize,
    splits: usize,
    decided_by_probes: usize,
    shortcut: usize,
}

/// What the study keeps of the functions it visits.
#[derive(Default)]
struct Study {
    functions: usize,
    /// The functions whose state or sources did not form in either setting,
    /// by reason, its numbers masked.
    unsupported: BTreeMap<String, usize>,
    /// The obligations judged in both settings, by kind and outcome.
    answers: BTreeMap<String, usize>,
    obligations: usize,
    /// Each answer that differs between the settings, and each function one
    /// setting judged and the other did not.
    differences: Vec<String>,
    /// The seconds of the fastest round of each function, untimed by phase.
    judged: [Spent; 2],
    /// The same of the rounds that time the phases.
    phased: [Spent; 2],
}

/// One judgment of a function's fact sources.
struct Run {
    sources: Sources,
    work: Work,
    judge: Duration,
    phases: Seconds,
}

/// Judges the function's fact sources over a state formed afresh, timing
/// the judgment alone, and its phases where `phased`.
fn run(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
    names: &Names,
    shortcuts: Shortcuts,
    vacuity: Vacuity,
    phased: bool,
) -> Result<Run, StateFailure> {
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    let mut state = State::new(form, function.id, inputs.callees, types)?;
    let context = Context {
        function,
        contracts: inputs.contracts,
        names,
        taken: None,
        vacuity,
        alone: None,
    };
    if phased {
        phases::start();
    }
    let began = Instant::now();
    let judged = sources::judge_state(&mut state, &context, shortcuts);
    let judge = began.elapsed();
    let timed = if phased { phases::take() } else { Seconds::default() };
    let (sources, work) = judged?;
    Ok(Run {
        sources,
        work,
        judge,
        phases: timed,
    })
}

/// The answers of one record's slot.
pub(super) fn answers_of(slot: &Slot) -> Vec<&Answer> {
    match slot {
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
    }
}

pub(super) fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Proved => "proved",
        Outcome::Refuted => "refuted",
        Outcome::Open { .. } => "open",
        Outcome::OverCeiling(_) => "over-ceiling",
    }
}

/// Counts each answer of `sources` by its record's kind and its outcome.
fn tally(function: &CheckedFunction, sources: &Sources, into: &mut BTreeMap<String, usize>) -> usize {
    let mut count = 0;
    for (record, slot) in function.obligations.iter().zip(&sources.answers) {
        let kind = format!("{:?}", obligations::kind(function, record));
        let kind = kind.split('(').next().unwrap_or_default();
        for answer in answers_of(slot) {
            *into.entry(format!("{kind}/{}", outcome_name(&answer.outcome))).or_default() += 1;
            count += 1;
        }
    }
    count
}

/// Each answer, and each other part of the sources, that differs between
/// the two, in words.
fn differences(on: &Sources, off: &Sources) -> Vec<String> {
    let mut found = Vec::new();
    for index in 0..on.answers.len().max(off.answers.len()) {
        let (left, right) = (format!("{:?}", on.answers.get(index)), format!("{:?}", off.answers.get(index)));
        if left != right {
            found.push(format!("record {index}: on {left}; off {right}"));
        }
    }
    let rest = |sources: &Sources| {
        format!(
            "{:?}",
            (
                &sources.unanswered,
                &sources.unrecorded,
                &sources.draft_only,
                &sources.unselected,
                &sources.unformed,
                &sources.certificates
            )
        )
    };
    if rest(on) != rest(off) {
        found.push(format!("the sources' other parts: on {}; off {}", rest(on), rest(off)));
    }
    found
}

fn masked(reason: &str) -> String {
    reason
        .chars()
        .map(|character| if character.is_ascii_digit() { '#' } else { character })
        .collect()
}

fn describe(run: &Result<Run, StateFailure>) -> String {
    match run {
        Ok(_) => "judged".to_owned(),
        Err(failure) => failure.0.clone(),
    }
}

fn keep(best: &mut Option<Spent>, run: &Run) {
    let spent = Spent {
        judge: run.judge,
        phases: run.phases,
        probes: run.work.probes_root + run.work.probes_below,
        splits: run.work.splits,
        decided_by_probes: run.work.decided_by_probes,
        shortcut: run.work.shortcut,
    };
    if best.is_none_or(|kept| spent.judge < kept.judge) {
        *best = Some(spent);
    }
}

/// Judges one function in both settings and adds what it finds to `study`.
fn visit(study: &Mutex<Study>, plan: Plan, function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) {
    if plan.only.is_some_and(|name| function.name != name) {
        return;
    }
    if plan.shard.is_some_and(|(index, count)| shard_of(&function.name, count) != index) {
        return;
    }
    let names = Names::of(function, form, inputs);
    let vacuity = if plan.mode == Mode::Check { Vacuity::Asked } else { Vacuity::Unasked };
    let [on, off] = SETTINGS.map(|(_, shortcuts)| run(function, form, inputs, &names, shortcuts, vacuity, false));
    let mut found = Vec::new();
    let mut unsupported = None;
    let mut tallied = (BTreeMap::new(), 0);
    match (on, off) {
        (Ok(mut on), Ok(off)) => {
            if let Some(tamper) = plan.tamper {
                tamper(&mut on.sources);
            }
            found = differences(&on.sources, &off.sources);
            tallied.1 = tally(function, &on.sources, &mut tallied.0);
        }
        (Err(on), Err(off)) if on == off => unsupported = Some(masked(&on.0)),
        (on, off) => found.push(format!("on: {}; off: {}", describe(&on), describe(&off))),
    }
    let mut fastest = [None; 2];
    let mut phased_fastest = [None; 2];
    if unsupported.is_none() && found.is_empty() && plan.mode == Mode::Time {
        for round in 0..plan.rounds {
            for index in if round.is_multiple_of(2) { [0, 1] } else { [1, 0] } {
                if let Ok(judged) = run(function, form, inputs, &names, SETTINGS[index].1, vacuity, false) {
                    keep(&mut fastest[index], &judged);
                }
            }
        }
        for round in 0..PHASE_ROUNDS {
            for index in if round.is_multiple_of(2) { [0, 1] } else { [1, 0] } {
                if let Ok(judged) = run(function, form, inputs, &names, SETTINGS[index].1, vacuity, true) {
                    keep(&mut phased_fastest[index], &judged);
                }
            }
        }
    }
    let mut study = study.lock().unwrap_or_else(PoisonError::into_inner);
    study.functions += 1;
    if let Some(reason) = unsupported {
        *study.unsupported.entry(reason).or_default() += 1;
        return;
    }
    study.differences.extend(found.into_iter().map(|difference| format!("{}: {difference}", function.name)));
    study.obligations += tallied.1;
    for (key, count) in tallied.0 {
        *study.answers.entry(key).or_default() += count;
    }
    let Study { judged, phased, .. } = &mut *study;
    for (((judged, fastest), phased), phased_fastest) in judged.iter_mut().zip(fastest).zip(phased.iter_mut()).zip(phased_fastest) {
        add(judged, fastest);
        add(phased, phased_fastest);
    }
}

fn add(total: &mut Spent, spent: Option<Spent>) {
    let Some(spent) = spent else {
        return;
    };
    total.judge += spent.judge;
    total.probes += spent.probes;
    total.splits += spent.splits;
    total.decided_by_probes += spent.decided_by_probes;
    total.shortcut += spent.shortcut;
    let (left, right) = (total.phases, spent.phases);
    total.phases = Seconds {
        facts: left.facts + right.facts,
        formed: left.formed + right.formed,
        part: left.part + right.part,
        part_decision: left.part_decision + right.part_decision,
        part_decision_proved: left.part_decision_proved + right.part_decision_proved,
        search: left.search + right.search,
        parts_tried: left.parts_tried + right.parts_tried,
        parts_proved: left.parts_proved + right.parts_proved,
    };
}

/// Checks `check` under the active rules while `study` judges each function
/// built, and gives what the study kept.
fn studied(plan: Plan, check: impl FnOnce() -> Result<(), String>) -> Result<Study, String> {
    let study = Arc::new(Mutex::new(Study::default()));
    let visited = Arc::clone(&study);
    let recording = States::visiting(move |function, form, inputs| visit(&visited, plan, function, form, inputs));
    // The active rules fill the unit's contract table only where a recording
    // asks them to, and the study keeps no record of the formations.
    let relations = Relations::contracts_only();
    let checked = check();
    drop(recording);
    drop(relations.finish());
    checked?;
    let mut study = study.lock().unwrap_or_else(PoisonError::into_inner);
    Ok(std::mem::take(&mut *study))
}

/// The program `graph` names checked as every module's own verdict does.
pub(super) fn check_program(graph_path: &Path) -> Result<(), String> {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_program_graph(graph_path, limits).map_err(|error| format!("{error:?}"))?;
    let directory = graph_path.parent().ok_or_else(|| "the module graph has no directory".to_owned())?;
    let sources = crate::discover_module_sources(directory, &graph).map_err(|error| error.to_string())?;
    let inputs = sources
        .iter()
        .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
        .collect::<Vec<_>>();
    crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Active).map_err(|failure| failure.to_string())
}

/// The one-file program `source` checked under the active rules.
fn check_source(source: &str) -> Result<(), String> {
    crate::check_under(&[SourceInput::new("study.wf", source.as_bytes())], CompilerLimits::default(), RuleSet::Active)
        .map_err(|failure| failure.to_string())
}

/// The records `compare` forms over `check`: each function's sources judged
/// as the draft's check judges them, and what the active checker answered.
fn recorded(check: impl Fn() -> Result<(), String>) -> Result<Vec<StateRecord>, String> {
    let mut records = records_of(States::judging_sources(), &check)?;
    ask_contradictions(&mut records, &check)?;
    Ok(records)
}

/// What `states` records over `check`.
fn records_of(states: States, check: &impl Fn() -> Result<(), String>) -> Result<Vec<StateRecord>, String> {
    let relations = Relations::start();
    let checked = check();
    let (records, _) = states.finish();
    drop(relations.finish());
    checked?;
    Ok(records)
}

/// Judges again, asking whether each proved goal's state is contradictory,
/// the functions of `records` where the comparison needs it, over one more
/// `check`; none where no record needs it. The question decides a whole
/// state for each goal, and asked of every goal it takes a program's
/// comparison past a job's limit.
fn ask_contradictions(records: &mut [StateRecord], check: &impl Fn() -> Result<(), String>) -> Result<(), String> {
    let unasked = contradiction_unasked(records);
    if unasked.is_empty() {
        return Ok(());
    }
    for asked in records_of(States::judging_asked(unasked), check)? {
        if asked.judged.is_some()
            && let Some(record) = records
                .iter_mut()
                .find(|record| record.function == asked.function && record.active.is_some())
        {
            record.judged = asked.judged;
        }
    }
    let left = contradiction_unasked(records);
    if left.is_empty() { Ok(()) } else { Err(format!("no contradiction was asked in {left:?}")) }
}

fn seconds(duration: Duration) -> f64 {
    duration.as_secs_f64()
}

/// The rows a study reports: what it found, and in `Mode::Time` what each
/// setting cost.
fn rows(study: &Study, plan: Plan) -> Vec<(String, String)> {
    let mut rows = vec![
        ("functions".to_owned(), study.functions.to_string()),
        ("obligations".to_owned(), study.obligations.to_string()),
        ("differences".to_owned(), study.differences.len().to_string()),
    ];
    for (reason, count) in &study.unsupported {
        rows.push((format!("unsupported: {reason}"), count.to_string()));
    }
    for (key, count) in &study.answers {
        rows.push((format!("answers {key}"), count.to_string()));
    }
    if plan.mode != Mode::Time {
        return rows;
    }
    for (index, (name, _)) in SETTINGS.iter().enumerate() {
        let (spent, phased) = (study.judged[index], study.phased[index]);
        rows.push((format!("{name} derivation seconds"), format!("{:.6}", seconds(spent.judge))));
        rows.push((format!("{name} probes"), spent.probes.to_string()));
        rows.push((format!("{name} splits"), spent.splits.to_string()));
        rows.push((format!("{name} decided by probes"), spent.decided_by_probes.to_string()));
        rows.push((format!("{name} proved by the shortcut"), spent.shortcut.to_string()));
        rows.push((format!("{name} phased derivation seconds"), format!("{:.6}", seconds(phased.judge))));
        let phases = phased.phases;
        for (phase, time) in [
            ("facts", phases.facts),
            ("formed", phases.formed),
            ("part", phases.part),
            ("part decision", phases.part_decision),
            ("part decision of the proved", phases.part_decision_proved),
            ("search", phases.search),
        ] {
            rows.push((format!("{name} phase {phase} seconds"), format!("{:.6}", seconds(time))));
        }
        rows.push((format!("{name} parts tried"), phases.parts_tried.to_string()));
        rows.push((format!("{name} parts proved"), phases.parts_proved.to_string()));
        let timed = phases.facts + phases.formed + phases.part + phases.part_decision + phases.search;
        rows.push((
            format!("{name} phased derivation seconds outside the timed phases"),
            format!("{:.6}", (seconds(phased.judge) - seconds(timed)).max(0.0)),
        ));
    }
    // The condition for adding the difference closure: the share of the
    // phased derivation with the shortcut on that its decisions on the
    // connected part take, and the most the closure could save, which takes
    // the closure to prove every obligation the shortcut proves.
    let on = study.phased[0];
    let share = seconds(on.phases.part_decision) / seconds(on.judge).max(f64::MIN_POSITIVE);
    let saving = (seconds(on.phases.part_decision_proved)
        - on.phases.parts_proved as f64 * CLOSURE_SECONDS_PER_OBLIGATION)
        .max(0.0);
    // Read the other way, a closure placed before the problem is formed would
    // spare the forming, the taking of the part and its decision, where it
    // proved everything the shortcut proves: the most that could save.
    let before = seconds(on.phases.formed + on.phases.part + on.phases.part_decision);
    rows.push(("closure, placed before forming the problem: the most it could save, seconds".to_owned(), format!("{before:.6}")));
    rows.push(("closure condition (i): the part decision's share of the derivation with the shortcut on".to_owned(), format!("{share:.4}")));
    rows.push(("closure condition (ii): the most the closure could save, seconds".to_owned(), format!("{saving:.6}")));
    rows
}

fn variable(name: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| panic!("{name} is not set"))
}

/// The study over a pinned downstream checkout. `WHITEFOOT_SHORTCUT_PROGRAM`
/// names the program (`firn`, `halo` or `snowghost`), `_SOURCE` its checkout,
/// `_MODE` the mode (`check`, `time`, `compare` or `permission`), `_ROUNDS` the timing
/// rounds of `time` (5 where unset), `_SHARD` the share of the functions that
/// `check` or `time` judges as `INDEX/COUNT` (all where unset; the other modes
/// take none) and `_REPORT` the file the rows are written to, a line
/// `program`, tab, key, tab, value for each.
#[test]
#[ignore = "research study run on demand with a pinned downstream checkout"]
fn shortcut_study_over_downstream() {
    let program = variable("WHITEFOOT_SHORTCUT_PROGRAM");
    let source = PathBuf::from(variable("WHITEFOOT_SHORTCUT_SOURCE"));
    let report = PathBuf::from(variable("WHITEFOOT_SHORTCUT_REPORT"));
    let mode = match variable("WHITEFOOT_SHORTCUT_MODE").as_str() {
        "check" => Mode::Check,
        "time" => Mode::Time,
        "compare" => Mode::Compare,
        "permission" => Mode::Permission,
        other => panic!("the mode is check, time, compare or permission, not {other}"),
    };
    let rounds = std::env::var("WHITEFOOT_SHORTCUT_ROUNDS").map_or(5, |rounds| rounds.parse().expect("the rounds are a number"));
    assert!(rounds > 0 || mode != Mode::Time, "a timing study runs at least one round");
    let shard = std::env::var("WHITEFOOT_SHORTCUT_SHARD").ok().map(|shard| {
        let (index, count) = shard.split_once('/').expect("the shard is INDEX/COUNT");
        let (index, count) = (index.parse::<u64>().expect("the index is a number"), count.parse::<u64>().expect("the count is a number"));
        assert!(index < count, "the shard index is below the count");
        (index, count)
    });
    assert!(shard.is_none() || matches!(mode, Mode::Check | Mode::Time), "only check and time judge a share of the functions");
    let graph = source.join(match program.as_str() {
        "firn" => "firn/modules.wfg",
        "halo" => "tests/halo-e2e/modules.wfg",
        "snowghost" => "renderer/modules.wfg",
        other => panic!("the program is firn, halo or snowghost, not {other}"),
    });
    assert!(graph.is_file(), "the checkout has no {}", graph.display());
    let plan = Plan { mode, rounds, tamper: None, only: None, shard };
    println!(
        "SHORTCUT STUDY {program} {mode:?} threads={} rounds={rounds} shard={shard:?}",
        std::thread::available_parallelism().map_or(1, usize::from)
    );
    let mut written = Vec::new();
    if mode == Mode::Permission {
        let groups = permitted(|| check_program(&graph)).unwrap_or_else(|why| panic!("the active check of {program} fails: {why}"));
        let loops = compare_permissions(&groups);
        print_lines(&program, "GAP", &loops.lines);
        written.extend(loops.counts.iter().map(|(key, count)| (key.clone(), count.to_string())));
        print_rows(&program, &written);
        write_report(&report, &program, &written);
        assert!(!loops.counts.is_empty(), "no permission of {program} was judged by both checkers");
        return;
    }
    if mode == Mode::Compare {
        let records = recorded(|| check_program(&graph)).unwrap_or_else(|why| panic!("the active check of {program} fails: {why}"));
        let compared = compare_old_new(&program, &records);
        written.extend(old_new_rows(&compared));
        let gaps = gaps_of(&records);
        written.extend(gaps.counts.iter().map(|(key, count)| (key.clone(), count.to_string())));
        print_lines(&program, "GAP", &gaps.lines);
        for (kind, lines) in &compared.only_new {
            print_lines(&program, &format!("only the new checker proves {kind}"), lines);
        }
        print_rows(&program, &written);
        write_report(&report, &program, &written);
        assert!(
            compared.refuted_proved.is_empty(),
            "{} obligations the active checker refutes are proved by the new:\n{}",
            compared.refuted_proved.len(),
            compared.refuted_proved.join("\n")
        );
        return;
    }
    let study = studied(plan, || check_program(&graph)).unwrap_or_else(|why| panic!("the active check of {program} fails: {why}"));
    written.extend(rows(&study, plan));
    print_rows(&program, &written);
    write_report(&report, &program, &written);
    // The line that carries the three numbers the acceptance condition reads.
    println!(
        "SHORTCUT STUDY {program} functions={} obligations={} differences={}",
        study.functions,
        study.obligations,
        study.differences.len()
    );
    assert!(study.differences.is_empty(), "the settings differ:\n{}", study.differences.join("\n"));
    assert!(study.functions > 0 && study.obligations > 0, "no obligation of {program} was judged in both settings");
}

/// Lines a study names, and counts of what it found by key.
#[derive(Default)]
pub(super) struct Named {
    pub(super) lines: Vec<String>,
    pub(super) counts: BTreeMap<String, usize>,
}

impl Named {
    fn count(&mut self, key: String) {
        *self.counts.entry(key).or_default() += 1;
    }
}

/// Why the new checker does not prove the goal of `answer`.
fn why_open(answer: &Answer) -> Option<String> {
    if answer.outcome == Outcome::Proved {
        return (answer.contradictory == Some(true)).then(|| "proved in a contradictory state".to_owned());
    }
    let owed = answer.payload.as_ref().map_or_else(
        || format!("{:?}", answer.goal),
        |payload| {
            format!(
                "{} at `{}`: {}; first not derived: {}",
                payload.rule,
                payload.construct,
                payload.obligation,
                payload.first_not_derived.as_deref().unwrap_or("-")
            )
        },
    );
    Some(format!("{}: {}", outcome_name(&answer.outcome), owed.split_whitespace().collect::<Vec<_>>().join(" ")))
}

/// Each record the active checker discharged that the new one does not prove,
/// with why, and the records the new one leaves unanswered counted by kind and
/// reason, and each condition the new one decides with what the active one
/// says of it [OP-5]. A certificate's step bounds are answered by the
/// certificate, and are counted apart.
fn gaps_of(records: &[StateRecord]) -> Named {
    let mut named = Named::default();
    for record in records {
        let (Some(Ok(judged)), Some(active)) = (&record.judged, &record.active) else {
            continue;
        };
        let stops = judged.sources.unanswered.iter().map(|(index, why)| (*index as usize, why)).collect::<BTreeMap<_, _>>();
        for certified in &judged.sources.certificates {
            if matches!(redundancy::certificate(&certified.node, &certified.verdict), Posed::Judged(Some(_))) {
                named.count("certificates the new checker calls redundant".to_owned());
                named.lines.push(format!("redundant certificate\t{}\t{}", record.function, certified.name));
            }
        }
        for (index, slot) in judged.sources.answers.iter().enumerate() {
            let kind = format!("{:?}", judged.kinds[index]);
            if let Some(why) = stops.get(&index) {
                let why = format!("{why:?}");
                named.count(format!("unanswered {kind}: {}", masked(&why).chars().take(160).collect::<String>()));
                named.lines.push(format!("unanswered {kind}\t{}\t{:?}\t{why}", record.function, judged.sources.keys[index]));
                continue;
            }
            if matches!(slot, Slot::Certified) {
                named.count(format!("answered by its certificate {kind}"));
                continue;
            }
            let discharged = active.discharged.get(index).copied().flatten();
            if let Slot::Condition(Some(decided)) = slot {
                let active = match discharged {
                    Some(true) => "admits",
                    Some(false) => "rejects",
                    None => "gives no answer",
                };
                named.count(format!("conditions the new checker decides and the active checker {active}"));
                named.lines.push(format!(
                    "decided {}, the active checker {active}\t{}\t{:?}\t{}\t{}",
                    decided.truth,
                    record.function,
                    judged.sources.keys[index],
                    decided.condition.split_whitespace().collect::<Vec<_>>().join(" "),
                    decided.facts.join("; ")
                ));
                continue;
            }
            if matches!(slot, Slot::Condition(None)) && discharged == Some(false) {
                named.count("conditions the new checker admits and the active checker rejects".to_owned());
                named.lines.push(format!("admitted, the active checker rejects\t{}\t{:?}", record.function, judged.sources.keys[index]));
                continue;
            }
            if discharged != Some(true) {
                continue;
            }
            let open = answers_of(slot).into_iter().filter_map(why_open).collect::<Vec<_>>();
            if !open.is_empty() {
                named.lines.push(format!("not proved {kind}\t{}\t{:?}\t{}", record.function, judged.sources.keys[index], open.join(" | ")));
                let contradictory = open.iter().all(|why| why == "proved in a contradictory state");
                named.count(format!("not proved {kind}{}", if contradictory { " (state contradictory)" } else { "" }));
            }
        }
    }
    named
}

/// The permissions both checkers give over `check`.
fn permitted(check: impl FnOnce() -> Result<(), String>) -> Result<Vec<GroupRecord>, String> {
    let relations = Relations::contracts_only();
    let permissions = Permissions::start();
    let checked = check();
    drop(relations.finish());
    checked?;
    Ok(permissions.finish())
}

/// Each adjacent pair, run and counted loop of the inventories the active
/// checker judged, counted by the two checkers' permissions. A pair or run on
/// which they differ and a loop that one of them does not grant is named, with
/// the active checker's denial and the new checker's report. A run of one
/// checker is the other's where one of the other's runs holds its statements;
/// otherwise its first adjacent pair that no run of the other holds is named.
/// A pair the active checker leaves out of its report is compared by the
/// verdict its runs take.
pub(super) fn compare_permissions(groups: &[GroupRecord]) -> Named {
    let mut named = Named::default();
    for group in groups {
        let Some(old) = &group.old else {
            continue;
        };
        let old = old.iter().map(|verdict| (&verdict.key, verdict)).collect::<HashMap<_, _>>();
        for function in &group.functions {
            let permissions = match &function.permissions {
                Ok(permissions) => permissions,
                Err(why) => {
                    named.count("functions with no judged permission".to_owned());
                    named.lines.push(format!("not judged\t{}\t{}", function.function, why.0));
                    continue;
                }
            };
            let shown = |permissions: &NewPermissions| {
                report::lines(permissions, |node| shortened(&function.spell(node))).join(" | ")
            };
            let shown_pair = |pair: &PairPermission| shown(&NewPermissions { pairs: vec![pair.clone()], ..NewPermissions::default() });
            let active = |key: &Key| match old.get(key) {
                Some(verdict) if verdict.granted => ("granted", ""),
                Some(verdict) => ("refused", verdict.denial.as_str()),
                None => ("no verdict", ""),
            };
            let new = |verdict: &Verdict| if *verdict == Verdict::Granted { "granted" } else { "refused" };
            for pair in &permissions.pairs {
                let key = function.key(&pair.first, "PAR-1");
                let ((old, denial), new) = (active(&key), new(&pair.verdict));
                named.count(format!("pairs: active {old}, new {new}"));
                if matches!((old, new), ("granted", "refused") | ("refused", "granted")) {
                    named.lines.push(format!("pair: active {old}, new {new}\t{}\t{}\t{denial}\t{}", key.module, key.function, shown_pair(pair)));
                }
            }
            for counted in &permissions.loops {
                let key = function.key(&counted.node, "PAR-2");
                let ((old, denial), new) = (active(&key), new(&counted.verdict));
                named.count(format!("loops: active {old}, new {new}"));
                if (old, new) != ("granted", "granted") {
                    let alone = NewPermissions { loops: vec![counted.clone()], ..NewPermissions::default() };
                    named.lines.push(format!("loop: active {old}, new {new}\t{}\t{}\t{denial}\t{}", key.module, key.function, shown(&alone)));
                }
            }
            let Some(old_runs) = &function.old_runs else {
                continue;
            };
            for (whose, runs, others) in [("active", old_runs, &permissions.runs), ("new", &permissions.runs, old_runs)] {
                for run in runs {
                    let pair_of = |two: &[NodePath]| {
                        permissions.pairs.iter().find(|pair| *two == [pair.first.clone(), pair.second.clone()])
                    };
                    let held = others.iter().any(|other| run.iter().all(|member| other.contains(member)));
                    let refuses = |two: &[NodePath]| pair_of(two).is_some_and(|pair| pair.verdict != Verdict::Granted);
                    let how = if held {
                        "in one of the other's"
                    } else if whose == "active" && run.windows(2).any(refuses) {
                        "with a pair the other refuses"
                    } else if others.iter().any(|other| other[1..].contains(&run[0])) {
                        "from inside one of the other's that begins earlier"
                    } else {
                        "in none of the other's"
                    };
                    named.count(format!("runs: {whose}, {how}"));
                    if held {
                        continue;
                    }
                    let key = function.key(&run[0], "PAR-1");
                    let apart = run
                        .windows(2)
                        .find(|two| refuses(two))
                        .or_else(|| run.windows(2).find(|two| !others.iter().any(|other| other.windows(2).any(|pair| pair == *two))));
                    let (denial, shown) = apart.map_or(("", String::new()), |two| {
                        let denial = active(&function.key(&two[0], "PAR-1")).1;
                        let pair = pair_of(two).map_or_else(|| format!("{} then {}: no pair", function.spell(&two[0]), function.spell(&two[1])), shown_pair);
                        (denial, pair)
                    });
                    let line = format!("run of {}: {whose}, {how}\t{}\t{}\t{denial}\t{} | {shown}", run.len(), key.module, key.function, shortened(&function.spell(&run[0])));
                    named.lines.push(line);
                }
            }
        }
    }
    named
}

/// The first 200 characters of a statement's text, and its line.
fn shortened(spelled: &str) -> String {
    let (text, line) = spelled.rsplit_once(" (line ").unwrap_or((spelled, "?)"));
    format!("{} (line {line}", text.chars().take(200).collect::<String>())
}

fn print_lines(program: &str, what: &str, lines: &[String]) {
    for line in lines {
        println!("SHORTCUT STUDY {program} {what} {line}");
    }
}

fn old_new_rows(compared: &OldNew) -> Vec<(String, String)> {
    let mut rows = vec![
        ("records both checkers answered".to_owned(), compared.compared.to_string()),
        ("exits compared for the subscripts postconditions read".to_owned(), compared.postcondition_reads.to_string()),
        ("functions the new checker gave no judgment".to_owned(), compared.unsupported_functions.to_string()),
        ("records the new checker left unanswered".to_owned(), compared.unanswered_records.to_string()),
        ("refuted by the active checker and proved by the new".to_owned(), compared.refuted_proved.len().to_string()),
    ];
    for (kind, lines) in &compared.only_active {
        rows.push((format!("only the active checker discharges {kind}"), lines.len().to_string()));
    }
    for (kind, lines) in &compared.only_new {
        rows.push((format!("only the new checker proves {kind}"), lines.len().to_string()));
    }
    for (kind, count) in &compared.refuted {
        rows.push((format!("refuted by the active checker {kind}"), count.to_string()));
    }
    rows
}

fn print_rows(program: &str, rows: &[(String, String)]) {
    for (key, value) in rows {
        println!("SHORTCUT STUDY {program} {key} = {value}");
    }
}

fn write_report(report: &Path, program: &str, rows: &[(String, String)]) {
    let text = rows.iter().map(|(key, value)| format!("{program}\t{key}\t{value}\n")).collect::<String>();
    std::fs::write(report, text).expect("the report is written");
}

/// One function whose exact addition needs its requirement to be proved.
const BUMP: &str = "fn bump(x: u64) -> result: u64 pure contract {
  requires x < 1000_u64;
} {
  let y = x + 1_u64;
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// A plan that studies `bump` alone, with two timing rounds.
fn plan(mode: Mode) -> Plan {
    Plan { mode, rounds: 2, tamper: None, only: Some("bump"), shard: None }
}

/// The judged sources and the state record of `bump`.
fn judged_records(source: &str) -> Vec<StateRecord> {
    let kept = Arc::new(Mutex::new(Vec::new()));
    let visited = Arc::clone(&kept);
    let recording = States::visiting(move |function, form, inputs| {
        if function.name != "bump" {
            return;
        }
        let judged = sources::judged(function, form, inputs, Shortcuts::On, Vacuity::Asked)
            .map(|(sources, _)| JudgedSources::of(function, sources, Vec::new()));
        visited.lock().unwrap_or_else(PoisonError::into_inner).push(StateRecord {
            id: function.id,
            function: function.name.clone(),
            outcome: Ok(()),
            derivation: Err(StateFailure("not exercised".to_owned())),
            sources: Vec::new(),
            judged: Some(judged),
            active: None,
        });
    });
    let relations = Relations::contracts_only();
    check_source(source).expect("the program is accepted");
    drop(recording);
    drop(relations.finish());
    let mut kept = kept.lock().unwrap_or_else(PoisonError::into_inner);
    std::mem::take(&mut *kept)
}

fn bump_record() -> StateRecord {
    judged_records(BUMP).into_iter().find(|record| record.function == "bump").expect("the program has bump")
}

/// The index of the first record answered as proved in a state that is not
/// contradictory, and its answer.
fn first_proved(record: &StateRecord) -> usize {
    let Some(Ok(judged)) = &record.judged else {
        panic!("bump's sources are judged");
    };
    judged
        .sources
        .answers
        .iter()
        .position(|slot| matches!(slot, Slot::One(answer) if answer.outcome == Outcome::Proved && answer.contradictory == Some(false)))
        .expect("bump's exact addition is proved")
}

/// [OP-17] the comparison between the two settings names the one answer that
/// differs, and is silent where none does. A comparison that only counted
/// the answers would say nothing for the first.
#[test]
fn the_comparison_between_the_settings_names_the_answer_that_differs() {
    let record = bump_record();
    let Some(Ok(judged)) = &record.judged else {
        panic!("bump's sources are judged");
    };
    assert!(differences(&judged.sources, &judged.sources.clone()).is_empty());
    let index = first_proved(&record);
    let mut changed = judged.sources.clone();
    let Slot::One(answer) = &mut changed.answers[index] else {
        panic!("the record has one answer");
    };
    answer.outcome = Outcome::Refuted;
    let found = differences(&judged.sources, &changed);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with(&format!("record {index}:")), "{found:?}");
}

/// [DER-1] the study judges the functions of a program in both settings,
/// beside the active checker, with the contract table filled and no record
/// of the relation formation kept: the exact addition of `bump` is proved
/// only from its requirement, so a visitor that was never called, or a
/// contract table left empty, would judge no obligation or leave it open.
/// The study's two settings agree, and in `time` mode each setting's seconds
/// and the phases are counted.
#[test]
fn the_study_judges_both_settings_of_a_program_beside_the_active_checker() {
    for mode in [Mode::Check, Mode::Time] {
        let study = studied(plan(mode), || check_source(BUMP)).expect("the program is accepted");
        assert_eq!(study.functions, 1, "{mode:?}: bump alone");
        assert!(study.differences.is_empty(), "{mode:?}: {:?}", study.differences);
        assert!(study.answers.contains_key("IntegerDomain/proved"), "{mode:?}: {:?}", study.answers);
        assert!(study.obligations > 0, "{mode:?}");
        if mode == Mode::Time {
            assert!(study.judged.iter().all(|spent| spent.judge > Duration::ZERO), "each setting's time is kept");
            assert!(study.phased[0].phases.formed > Duration::ZERO, "the phases of the setting that is on are timed");
            assert_eq!(study.judged[1].shortcut, 0, "the shortcut proves nothing where it is off");
        }
    }
    let records = Relations::contracts_only();
    check_source(BUMP).expect("the program is accepted");
    assert!(records.finish().is_empty(), "a recording that fills the contract table keeps no relation record");
}

/// [DER-1] an answer of one setting that the other does not give is
/// reported as a difference by the study, naming the function and the
/// record: the study of a shortcut that proved what the search does not
/// would fail the same way.
#[test]
fn a_setting_that_answers_differently_is_reported() {
    fn open_the_first_answer(sources: &mut Sources) {
        for slot in &mut sources.answers {
            if let Slot::One(answer) = slot {
                answer.outcome = Outcome::Open { undecided: Vec::new() };
                return;
            }
        }
    }
    let tampered = Plan { tamper: Some(open_the_first_answer), ..plan(Mode::Check) };
    let study = studied(tampered, || check_source(BUMP)).expect("the program is accepted");
    assert!(study.differences.iter().any(|difference| difference.starts_with("bump: record ")), "{:?}", study.differences);
}

/// What the corpus test's comparison says of the records of one run, from
/// the sources of `bump` and an answer of the active checker set for each of
/// its records.
#[test]
fn the_old_new_comparison_classifies_each_record_of_a_run() {
    let record = bump_record();
    let index = first_proved(&record);
    let Some(Ok(judged)) = &record.judged else {
        panic!("bump's sources are judged");
    };
    let records = judged.sources.answers.len();
    let with = |discharged: bool, refused: Option<(usize, String)>| {
        let mut record = record.clone();
        record.active = Some(ActiveAnswers { discharged: vec![Some(discharged); records], refused });
        record
    };
    // The active checker discharged it too: no difference.
    let same = compare_old_new("run", &[with(true, None)]);
    assert!(same.compared >= 1 && same.only_active.is_empty() && same.only_new.is_empty() && same.refuted_proved.is_empty());
    // The active checker did not discharge it and the new proves it.
    let only_new = compare_old_new("run", &[with(false, None)]);
    assert!(only_new.only_new.values().map(Vec::len).sum::<usize>() >= 1 && only_new.only_active.is_empty());
    // The active checker refutes it and the new proves it: a defect.
    let refuted = compare_old_new("run", &[with(false, Some((index, "refuted".to_owned())))]);
    assert_eq!(refuted.refuted_proved.len(), 1, "{:?}", refuted.refuted_proved);
    assert!(refuted.refuted_proved[0].starts_with("run\tbump\t"), "{:?}", refuted.refuted_proved);
    // The active checker discharged it and the new does not prove it.
    let mut open = record.clone();
    let Some(Ok(judged)) = &mut open.judged else {
        panic!("bump's sources are judged");
    };
    let Slot::One(answer) = &mut judged.sources.answers[index] else {
        panic!("the record has one answer");
    };
    answer.outcome = Outcome::Open { undecided: Vec::new() };
    open.active = Some(ActiveAnswers { discharged: vec![Some(true); records], refused: None });
    let only_active = compare_old_new("run", &[open]);
    assert!(only_active.only_active.values().map(Vec::len).sum::<usize>() >= 1 && only_active.only_new.is_empty());
}

/// A record the new checker does not prove is named with its rule and its
/// goal, one it leaves unanswered with the reason, and one it proves is not
/// named.
#[test]
fn each_record_only_the_active_checker_discharges_is_named_with_why() {
    let mut record = bump_record();
    let index = first_proved(&record);
    let Some(Ok(judged)) = &mut record.judged else {
        panic!("bump's sources are judged");
    };
    record.active = Some(ActiveAnswers { discharged: vec![Some(true); judged.sources.answers.len()], refused: None });
    assert!(gaps_of(std::slice::from_ref(&record)).lines.is_empty());
    let Some(Ok(judged)) = &mut record.judged else {
        panic!("bump's sources are judged");
    };
    let mut unanswered = judged.clone();
    let Slot::One(answer) = &mut judged.sources.answers[index] else {
        panic!("the record has one answer");
    };
    answer.outcome = Outcome::Open { undecided: Vec::new() };
    let open = gaps_of(std::slice::from_ref(&record));
    assert_eq!(open.counts.get("not proved IntegerDomain"), Some(&1), "{:?}", open.counts);
    assert!(open.lines.len() == 1 && open.lines[0].contains("\tbump\t") && open.lines[0].contains("open: "), "{:?}", open.lines);
    unanswered.sources.answers[index] = Slot::Unanswered;
    unanswered.sources.unanswered.push((u32::try_from(index).expect("a small index"), Unsupported::RangeClause));
    record.judged = Some(Ok(unanswered));
    let silent = gaps_of(&[record]);
    assert_eq!(silent.counts.get("unanswered IntegerDomain: RangeClause"), Some(&1), "{:?}", silent.counts);
}

/// [PAR-1, PAR-2] a pair, run or loop is counted by both checkers' permissions,
/// and one the new checker refuses is named with why: the first loop writes
/// one element each, the second one element for all.
#[test]
fn each_permission_the_new_checker_refuses_is_named_with_why() {
    let source = "fn each(cells: &Array<u64, 8>) -> result: unit writes(cells) {
  for (i in 0_u64..8_u64) {
    set cells^[i] = i;
  }
  return unit;
}

fn one(cells: &Array<u64, 8>) -> result: unit writes(cells) {
  for (i in 0_u64..8_u64) {
    set cells^[0_u64] = i;
  }
  return unit;
}

fn put(cell: &u64) -> result: unit writes(cell) {
  set cell^ = 1_u64;
  return unit;
}

fn three(a: &u64, b: &u64, c: &u64) -> result: unit writes(a), writes(b), writes(c) {
  put(cell: a);
  put(cell: b);
  put(cell: c);
  return unit;
}

fn guarded(a: &u64, b: &u64, go: Bool) -> result: unit writes(a), writes(b) {
  if go {
    put(cell: a);
  }
  put(cell: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let mut groups = permitted(|| check_source(source)).expect("the program is accepted");
    let loops = compare_permissions(&groups);
    assert_eq!(loops.counts.get("loops: active granted, new granted"), Some(&1), "{:?} {:?}", loops.counts, loops.lines);
    assert_eq!(loops.counts.get("loops: active refused, new refused"), Some(&1), "{:?} {:?}", loops.counts, loops.lines);
    assert!(loops.lines.len() == 1 && loops.lines[0].contains("\tone\t") && loops.lines[0].contains("not granted"), "{:?}", loops.lines);
    // A pair with no call, which the active checker does not report, is
    // compared by the verdict its runs take.
    assert!(!loops.counts.keys().any(|key| key.starts_with("pairs: active no verdict")), "{:?}", loops.counts);
    // The active checker names a branch by the one call it does.
    assert_eq!(loops.counts.get("pairs: active granted, new granted"), Some(&3), "{:?}", loops.counts);
    assert_eq!(loops.counts.get("runs: active, in one of the other's"), Some(&2), "{:?}", loops.counts);
    assert_eq!(loops.counts.get("runs: new, in one of the other's"), Some(&2), "{:?}", loops.counts);
    // A pair and the run the new checker does not give are named.
    let permissions = groups
        .iter_mut()
        .filter(|group| group.old.is_some())
        .flat_map(|group| &mut group.functions)
        .find(|record| record.function == "three")
        .and_then(|record| record.permissions.as_mut().ok())
        .expect("the function is judged");
    permissions.runs.clear();
    permissions.pairs[1].verdict = Verdict::Excluded(Exclusion::Leaves);
    let changed = compare_permissions(&groups);
    for (key, line) in [
        ("pairs: active granted, new refused", "pair: active granted, new refused\t"),
        ("runs: active, with a pair the other refuses", "run of 3: active, with a pair the other refuses\t"),
    ] {
        assert_eq!(changed.counts.get(key), Some(&1), "{:?}", changed.counts);
        assert!(changed.lines.iter().any(|named| named.starts_with(line)), "{:?}", changed.lines);
    }
}

/// A subscript a postcondition reads has one record for each exit, and each
/// is compared: one the new checker leaves open or unanswered is one
/// difference where the active checker discharged it, and one it proves is
/// one where the active checker did not.
#[test]
fn the_old_new_comparison_pairs_a_postcondition_s_subscript_exit_by_exit() {
    #[derive(Clone, Copy)]
    enum Second {
        Proved,
        Open,
        Unanswered,
    }
    let source = format!(
        "fn probe(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 pure contract {{\n  requires i < 4_u64;\n  ensures r <= rows^[i].len;\n}} {{\n  if i > 0_u64 {{\n    return 0_u64;\n  }}\n  return 0_u64;\n}}\n\n{BUMP}"
    );
    let records = recorded(|| check_source(&source)).expect("the program is accepted");
    let record = records.into_iter().find(|record| record.function == "probe").expect("probe is judged");
    // How many exits are compared, and the differences each way, where the
    // second exit's answer is `second`.
    let compared = |discharged: bool, second: Second| {
        let mut record = record.clone();
        let Some(Ok(judged)) = &mut record.judged else {
            panic!("probe's sources are judged");
        };
        let reads = (0..judged.kinds.len())
            .filter(|index| judged.kinds[*index] == obligations::RecordKind::RelationBounds(RelationPlace::Postcondition))
            .collect::<Vec<_>>();
        assert_eq!(reads.len(), 2, "a record for each return");
        let Slot::Exits(exits) = &mut judged.sources.answers[reads[1]] else {
            panic!("the read is answered at its exit");
        };
        match second {
            Second::Proved => {}
            Second::Open => {
                let [ExitAnswer::Judged { answer, .. }] = exits.as_mut_slice() else {
                    panic!("the exit owes the read");
                };
                answer.outcome = Outcome::Open { undecided: Vec::new() };
            }
            Second::Unanswered => {
                exits.clear();
                let record = u32::try_from(reads[1]).expect("few records");
                judged.sources.unanswered.push((record, sources::Unsupported::Unreached));
            }
        }
        let active = record.active.as_mut().expect("the active checker answered probe");
        for read in reads {
            active.discharged[read] = Some(discharged);
        }
        let compared = compare_old_new("run", &[record]);
        let of = |lines: &std::collections::BTreeMap<String, Vec<String>>| lines.get("RelationBounds(Postcondition)").map_or(0, Vec::len);
        (compared.postcondition_reads, of(&compared.only_active), of(&compared.only_new))
    };
    assert_eq!(compared(true, Second::Proved), (2, 0, 0));
    assert_eq!(compared(true, Second::Open), (2, 1, 0));
    assert_eq!(compared(true, Second::Unanswered), (1, 1, 0));
    assert_eq!(compared(false, Second::Proved), (2, 0, 2));
    assert_eq!(compared(false, Second::Open), (2, 0, 1));
}

/// The exits of one record are compared each by itself, so a proved one asks
/// whether its state is contradictory though another exit is open, and an
/// open one asks nothing. A proof in a contradictory state is none of the new
/// checker's alone.
#[test]
fn a_proved_exit_beside_an_open_one_is_asked_whether_its_state_is_contradictory() {
    let source = format!(
        "fn probe(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64 pure contract {{\n  requires i < 4_u64;\n  ensures r <= rows^[i].len;\n}} {{\n  if i > 0_u64 {{\n    return 0_u64;\n  }}\n  return 0_u64;\n}}\n\n{BUMP}"
    );
    let records = recorded(|| check_source(&source)).expect("the program is accepted");
    let record = records.into_iter().find(|record| record.function == "probe").expect("probe is judged");
    // Whether the function is asked, and the proofs of the new checker's
    // alone, where the proved exit's answer to the question is `contradictory`.
    let compared = |contradictory: Option<bool>| {
        let mut record = record.clone();
        let Some(Ok(judged)) = &mut record.judged else {
            panic!("probe's sources are judged");
        };
        let read = judged
            .kinds
            .iter()
            .position(|kind| *kind == obligations::RecordKind::RelationBounds(RelationPlace::Postcondition))
            .expect("the postcondition reads a subscript");
        let Slot::Exits(exits) = &mut judged.sources.answers[read] else {
            panic!("the read is answered at its exit");
        };
        let mut open = exits[0].clone();
        for (exit, outcome, contradictory) in [
            (&mut exits[0], Outcome::Proved, contradictory),
            (&mut open, Outcome::Open { undecided: Vec::new() }, None),
        ] {
            let ExitAnswer::Judged { answer, .. } = exit else {
                panic!("the exit owes the read");
            };
            answer.outcome = outcome;
            answer.contradictory = contradictory;
        }
        exits.push(open);
        let active = record.active.as_mut().expect("the active checker answered probe");
        active.discharged.fill(Some(true));
        active.discharged[read] = Some(false);
        let records = [record];
        let only_new = compare_old_new("run", &records).only_new.values().map(Vec::len).sum::<usize>();
        (contradiction_unasked(&records).contains("probe"), only_new)
    };
    assert_eq!(compared(None), (true, 1), "not asked yet");
    assert_eq!(compared(Some(false)), (false, 1), "a proof of the new checker's alone");
    assert_eq!(compared(Some(true)), (false, 0), "a proof in a contradictory state");
}

/// The comparison runs over a real check: the records the active checker
/// answered pair with the new checker's, and the exact addition's pair is one
/// both prove.
#[test]
fn the_old_new_comparison_runs_over_a_checked_program() {
    let records = recorded(|| check_source(BUMP)).expect("the program is accepted");
    let records = records.into_iter().filter(|record| record.function == "bump").collect::<Vec<_>>();
    assert_eq!(records.len(), 1, "one record of bump");
    let compared = compare_old_new("study", &records);
    assert!(compared.compared >= 1, "{} records compared", compared.compared);
    assert!(compared.refuted_proved.is_empty(), "{:?}", compared.refuted_proved);
    assert!(compared.only_active.is_empty() && compared.only_new.is_empty(), "{:?} {:?}", compared.only_active, compared.only_new);
}

/// A function whose requirements contradict each other, so that every goal
/// of it is proved in a contradictory state.
const NEVER: &str = "fn bump(x: u64, y: u64) -> result: u64 pure contract {
  requires x < y;
  requires y < x;
} {
  let z = x + 1_u64;
  return z;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// A comparison asks whether a proved goal's state is contradictory only
/// where the active checker did not discharge the goal: over `bump` as the
/// active checker answers it nothing is asked, and with the active checker's
/// answers taken away the function is judged again, and the goals its
/// contradictory requirements prove are none the new checker alone proves.
#[test]
fn a_contradiction_is_asked_only_where_the_active_checker_did_not_discharge_the_goal() {
    let check = || check_source(NEVER);
    let mut records = recorded(check).expect("the program is accepted");
    let asked = |records: &[StateRecord]| {
        let record = records.iter().find(|record| record.function == "bump").expect("bump is recorded");
        let Some(Ok(judged)) = &record.judged else {
            panic!("bump's sources are judged");
        };
        let answers = judged.sources.answers.iter().flat_map(answers_of).map(|answer| answer.contradictory).collect::<Vec<_>>();
        assert!(!answers.is_empty(), "bump has a goal");
        answers
    };
    assert!(asked(&records).iter().all(Option::is_none), "{:?}", asked(&records));
    for record in &mut records {
        if let Some(active) = &mut record.active {
            active.discharged.fill(Some(false));
        }
    }
    assert!(!compare_old_new("run", &records).only_new.is_empty(), "the goals look proved before the question");
    ask_contradictions(&mut records, &check).expect("the functions are asked");
    assert!(asked(&records).contains(&Some(true)), "{:?}", asked(&records));
    let compared = compare_old_new("run", &records);
    let bump = compared.only_new.values().flatten().filter(|line| line.contains("\tbump\t")).count();
    assert_eq!(bump, 0, "{:?}", compared.only_new);
}
