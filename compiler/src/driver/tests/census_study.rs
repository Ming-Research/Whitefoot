//! The counting study (#1751): the new checker's fact sources and overlap
//! permission over every built function of a program, with what
//! [`crate::semantic::kernel::derive::census`] counts of each.
//!
//! The command line runs no derivation, so a check under the active rules (or
//! the draft's, for the draft's cases) hands each built function to the study,
//! which judges its sources there; the permission is judged when the
//! permission recording finishes. The ignored test [`census_over_target`]
//! runs on demand (research/investigations/checker-case-counts); the other
//! tests run the same functions over small programs whose counts are derived
//! by hand.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use super::conformance_walk::{cases_in, over_cases};
use super::shortcut_study::{answers_of, check_program, outcome_name, shard_of};
use crate::ir::IrFunction;
use crate::semantic::AnalysisInputs;
use crate::semantic::kernel::derive::census::{self, Counts, Level, MAX_LEVEL, PROBE_LEVEL, ProblemCount};
use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::permission::recording::Recording as Permissions;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::{self, Context, Names, Sources, Vacuity, obligations};
use crate::semantic::kernel::state::recording::Recording as States;
use crate::semantic::kernel::state::{State, Types};
use crate::semantic::model::CheckedFunction;
use crate::{NodePath, semantic::kernel::derive::Outcome};
use crate::{CompilerLimits, RuleSet, SourceInput};

/// The most lines listed for one kind of exception.
const LISTED: usize = 2000;

/// What the study keeps of every function it judged.
#[derive(Default)]
struct Tally {
    functions: usize,
    /// Functions already counted, by name and counts: a library function
    /// built for each program is counted once.
    seen: HashSet<String>,
    names: BTreeSet<String>,
    unsupported: BTreeMap<String, usize>,
    /// The histograms, by quantity and bucket.
    histograms: BTreeMap<(&'static str, String), usize>,
    /// The greatest value of each quantity and where it occurs.
    greatest: BTreeMap<&'static str, (usize, String)>,
    /// The exceptions, by kind: where each occurs.
    listed: BTreeMap<&'static str, Vec<String>>,
    /// The totals over the problems, by quantity.
    sums: BTreeMap<&'static str, usize>,
    /// The records proved only where a join's choice nests, whose nodes are
    /// spelled once the unit's check ends: the function, the node and what
    /// is asked there.
    flipped: Vec<(String, NodePath, String)>,
    /// The case trials of each proof with joins nested, where a test lowers
    /// the run's limit to run them out.
    nested_trials: Option<usize>,
}

/// The bucket of a count: each number to 16, then powers of two.
fn bucket(value: usize) -> String {
    if value <= 16 {
        format!("{value:05}")
    } else {
        let top = value.next_power_of_two();
        format!("{:05}-{top:05}", top / 2 + 1)
    }
}

impl Tally {
    fn quantity(&mut self, name: &'static str, value: usize, place: &str) {
        *self.histograms.entry((name, bucket(value))).or_default() += 1;
        let greatest = self.greatest.entry(name).or_insert((value, place.to_owned()));
        if value > greatest.0 {
            *greatest = (value, place.to_owned());
        }
    }

    fn list(&mut self, kind: &'static str, place: String) {
        self.listed.entry(kind).or_default().push(place);
    }

    fn problem(&mut self, problem: &ProblemCount, place: &str) {
        let function = place;
        let place = format!("{place} {} size={} cases={}", problem.kind, problem.size, problem.cases);
        self.quantity("size", problem.size, &place);
        if problem.over_ceiling {
            self.list("over a ceiling", place);
            return;
        }
        self.quantity("open items", problem.items, &place);
        self.quantity("cases", problem.cases, &place);
        self.quantity("splits", problem.splits, &place);
        self.quantity("inequalities", problem.inequalities, &place);
        for (name, trials) in ["trials with joins kept", "trials with joins nested"].into_iter().zip(problem.trials.into_iter().flatten()) {
            match trials {
                Some(trials) => *self.sums.entry(name).or_default() += trials,
                None => *self.sums.entry(if name.ends_with("kept") { "out of trials, joins kept" } else { "out of trials, joins nested" }).or_default() += 1,
            }
        }
        let level = match problem.level {
            None => "open".to_owned(),
            Some(Level::At(level)) => level.to_string(),
            Some(Level::Above) => format!("above {MAX_LEVEL}"),
            Some(Level::Unknown) => "unknown".to_owned(),
        };
        *self.histograms.entry(("level", level)).or_default() += 1;
        match problem.level {
            // By function, since a rejected case leaves many.
            None => self.list("open", function.to_owned()),
            Some(Level::At(level)) if level > PROBE_LEVEL => self.list("level above 2", format!("{place} level={level}")),
            Some(Level::Above) => self.list("level above 2", format!("{place} level above {MAX_LEVEL}")),
            Some(Level::Unknown) => self.list("level unknown", place.clone()),
            Some(Level::At(_)) => {}
        }
        if problem.only_with_joins {
            self.list("proved at 2 only where joins nest", place.clone());
        }
        if problem.joins_out_of_trials {
            self.list("out of trials with joins nested", place.clone());
        }
        if let Some(violation) = &problem.violation {
            self.list("violation", format!("{place}: {violation}"));
        }
    }

    fn function(&mut self, unit: &str, name: &str, counts: &Counts) {
        self.functions += 1;
        self.names.insert(name.to_owned());
        let key = format!(
            "{name} {:?} {:?} {:?} {:?} {:?} {:?}",
            counts.problems, counts.expansions, counts.headers, counts.joins, counts.undescribed, counts.unknown_joins
        );
        if !self.seen.insert(key) {
            return;
        }
        let place = format!("{unit}: {name}");
        for problem in &counts.problems {
            self.problem(problem, &place);
        }
        for expansion in &counts.expansions {
            self.quantity("relation nodes", expansion.nodes, &place);
            self.quantity("alternatives", expansion.alternatives, &place);
            self.quantity("alternative literals", expansion.literals, &place);
        }
        for ((_, root), paths) in &counts.headers {
            if paths.entering_shapes > 1 || paths.added_shapes > 1 {
                self.list(
                    "header shapes above 1",
                    format!("{place} root={root} entering={} added={}", paths.entering_shapes, paths.added_shapes),
                );
            }
            self.quantity("header entering shapes", paths.entering_shapes, &place);
            self.quantity("header back-edge shapes", paths.added_shapes, &place);
            self.quantity("header entering places", paths.entering, &place);
            self.quantity("header described places", paths.described, &place);
        }
        for places in &counts.joins {
            self.quantity("join places", *places, &place);
        }
        for unknown in counts.undescribed.values().flatten() {
            self.list("header reference not described", format!("{place} {unknown}"));
        }
        for holder in &counts.unknown_joins {
            self.list("join reference not counted", format!("{place} holder={holder}"));
        }
    }

    /// One line for a unit counted alone: the greatest of each quantity and
    /// the problems at each level.
    fn line(&self) -> String {
        let greatest = self.greatest.iter().map(|(name, (value, _))| format!("{name}={value}"));
        let levels = self
            .histograms
            .iter()
            .filter(|((name, _), _)| *name == "level")
            .map(|((_, level), count)| format!("level {level}: {count}"));
        let sums = self.sums.iter().map(|(name, total)| format!("{name}={total}"));
        greatest.chain(levels).chain(sums).collect::<Vec<_>>().join(", ")
    }

    fn rows(&self, target: &str) -> Vec<String> {
        let mut rows = vec![format!("functions = {}", self.functions)];
        rows.extend(self.unsupported.iter().map(|(why, count)| format!("unsupported: {why} = {count}")));
        // One row for each quantity, so that a job's log holds them all.
        let mut histograms: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for ((name, bucket), count) in &self.histograms {
            histograms.entry(name).or_default().push(format!("{bucket}:{count}"));
        }
        rows.extend(histograms.into_iter().map(|(name, buckets)| format!("histogram {name} = {}", buckets.join(" "))));
        rows.extend(self.greatest.iter().map(|(name, (value, place))| format!("greatest {name} = {value} at {place}")));
        rows.extend(self.sums.iter().map(|(name, total)| format!("sum {name} = {total}")));
        for (kind, places) in &self.listed {
            rows.push(format!("listed {kind} = {}", places.len()));
            let mut times: BTreeMap<&str, usize> = BTreeMap::new();
            for place in places {
                *times.entry(place).or_default() += 1;
            }
            rows.extend(times.into_iter().take(LISTED).map(|(place, times)| format!("  {kind}: {place} ({times})")));
        }
        rows.into_iter().map(|row| format!("CENSUS {target} {row}")).collect()
    }
}

/// One checked unit: a case, a program or a downstream graph.
#[derive(Clone)]
enum Unit {
    /// A source file or a module program's directory, under these rules.
    Case(PathBuf, RuleSet),
    /// A downstream module graph, under the active rules.
    Graph(PathBuf),
    /// A source text, under the active rules.
    Text(String, String),
}

impl Unit {
    fn name(&self) -> String {
        match self {
            Self::Case(path, rules) => {
                let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("?");
                if *rules == RuleSet::Draft { format!("{name} (draft)") } else { name.to_owned() }
            }
            Self::Graph(path) => path.display().to_string(),
            Self::Text(name, _) => name.clone(),
        }
    }

    /// Checks the unit and gives its first rejection. A rejection is no
    /// failure of the study, whose functions are those the check built.
    fn check(&self) -> Option<String> {
        let limits = CompilerLimits::default();
        let one = |name: &str, bytes: &[u8], rules| {
            crate::check_under(&[SourceInput::new(name, bytes)], limits, rules).err().map(|failure| failure.to_string())
        };
        match self {
            Self::Graph(path) => check_program(path).err(),
            Self::Text(name, source) => one(name, source.as_bytes(), RuleSet::Active),
            Self::Case(path, rules) if path.is_dir() => {
                let graph = crate::form_module_program_graph(&path.join("modules.wfg"), limits).ok()?;
                let sources = crate::discover_module_sources(path, &graph).ok()?;
                let inputs = sources
                    .iter()
                    .map(|source| SourceInput::new(&source.logical_path, &source.bytes).in_module(source.module, source.role))
                    .collect::<Vec<_>>();
                let mut refusal = crate::check_module_program_under(&graph, &inputs, limits, *rules)
                    .err()
                    .map(|failure| failure.to_string());
                for entry in graph.entries() {
                    let checked = crate::check_module_entry_under(
                        &graph,
                        &inputs,
                        crate::ModuleEntry::Named(entry.name()),
                        limits,
                        *rules,
                    );
                    if let Err(failure) = checked {
                        refusal.get_or_insert(failure.to_string());
                    }
                }
                refusal
            }
            Self::Case(path, rules) => {
                let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("case.wf");
                one(name, &std::fs::read(path).ok()?, *rules)
            }
        }
    }
}

/// Judges one built function's fact sources and counts them.
fn visit(
    tally: &Mutex<Tally>,
    unit: &str,
    shard: Option<(u64, u64)>,
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) {
    if shard.is_some_and(|(index, count)| shard_of(&function.name, count) != index) {
        return;
    }
    let names = Names::of(function, form, inputs);
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    if !flips_only() {
        census::start();
    }
    let context = Context {
        function,
        contracts: inputs.contracts,
        names: &names,
        taken: None,
        vacuity: Vacuity::Unasked,
        alone: None,
    };
    let judge = || {
        State::new(form, function.id, inputs.callees, types).and_then(|mut state| {
            let (sources, _) = sources::judge_state(&mut state, &context, Shortcuts::On)?;
            Ok((sources, state))
        })
    };
    println!("CENSUS judging start {unit}: {}", function.name);
    let began = std::time::Instant::now();
    let judged = judge().and_then(|(sources, mut state)| {
        state.census_paths()?;
        Ok(sources)
    });
    let counts = census::take();
    println!("CENSUS judging done {unit}: {} after {}s", function.name, began.elapsed().as_secs());
    // A program given by file, or a function `_FUNCTION` lists, also names what
    // stays unproved with joins kept.
    if let Ok(kept) = &judged
        && (std::env::var("WHITEFOOT_CENSUS_TARGET").is_ok_and(|target| target == "files")
            || std::env::var("WHITEFOOT_CENSUS_FUNCTION").is_ok_and(|names| names.split(',').any(|name| name == function.name)))
    {
        println!("CENSUS named: {unit}: {} obligations={}", function.name, function.obligations.len());
        for (record, answers) in function.obligations.iter().zip(&kept.answers) {
            let open = answers_of(answers).into_iter().filter(|answer| answer.outcome != Outcome::Proved).count();
            if open > 0 {
                println!("CENSUS unproved: {unit}: {}: {:?} {open}", function.name, record.rule);
            }
        }
    }
    // The same judgment with joins nested, where something is left to prove.
    let started = std::time::Instant::now();
    let flipped = match &judged {
        Ok(kept) if unproved(kept) => {
            println!("CENSUS rejudge start {unit}: {}", function.name);
            let trials = tally.lock().unwrap_or_else(PoisonError::into_inner).nested_trials;
            let (nested, out_of_trials) = census::nesting_joins(trials, judge);
            if out_of_trials > 0 {
                println!("CENSUS nested out of trials: {unit}: {}: {out_of_trials}", function.name);
                let mut tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
                tally.list("function whose rejudge ran out of trials", format!("{unit}: {}", function.name));
            }
            let flipped = nested.map(|(nested, _)| flips(function, kept, &nested));
            println!("CENSUS rejudge done {unit}: {} after {}s", function.name, started.elapsed().as_secs());
            flipped
        }
        _ => Ok(Vec::new()),
    };
    // A run cut short still says what it found and where the time went.
    if let Ok(flipped) = &flipped {
        for (_, asked) in flipped {
            println!("CENSUS nested only: {unit}: {}: {asked}", function.name);
        }
    }
    if started.elapsed().as_secs() >= 60 {
        println!("CENSUS slow with joins nested: {unit}: {} {}s", function.name, started.elapsed().as_secs());
    }
    let mut tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
    match flipped {
        Ok(flipped) => tally.flipped.extend(flipped.into_iter().map(|(node, asked)| (function.name.clone(), node, asked))),
        Err(failure) => *tally.unsupported.entry(format!("joins nested: {}", failure.0)).or_default() += 1,
    }
    if let Err(failure) = judged {
        let why = failure.0.chars().map(|c| if c.is_ascii_digit() { '#' } else { c }).collect::<String>();
        *tally.unsupported.entry(why).or_default() += 1;
    }
    tally.function(unit, &function.name, &counts);
}

/// `_FLIPS` set: only the records nested joins add are named, with no counts,
/// which cost too much on some functions of the downstream programs.
fn flips_only() -> bool {
    std::env::var_os("WHITEFOOT_CENSUS_FLIPS").is_some()
}

fn unproved(sources: &Sources) -> bool {
    sources.answers.iter().flat_map(answers_of).any(|answer| answer.outcome != Outcome::Proved)
}

/// The records of `function` with an answer `kept` leaves unproved and
/// `nested` proves, each as its node and what it asks.
fn flips(function: &CheckedFunction, kept: &Sources, nested: &Sources) -> Vec<(NodePath, String)> {
    let mut out = Vec::new();
    for ((record, kept), nested) in function.obligations.iter().zip(&kept.answers).zip(&nested.answers) {
        let flips = answers_of(kept)
            .into_iter()
            .zip(answers_of(nested))
            .filter(|(kept, nested)| kept.outcome != Outcome::Proved && nested.outcome == Outcome::Proved)
            .map(|(kept, _)| outcome_name(&kept.outcome))
            .collect::<Vec<_>>();
        if !flips.is_empty() {
            let kind = format!("{:?}", obligations::kind(function, record));
            let asked = format!("{:?} {} answers={} {:?}", record.rule, kind.chars().take(160).collect::<String>(), flips.len(), flips);
            out.push((record.site.clone(), asked));
        }
    }
    out
}

/// Counts one unit into `tally`: the fact sources of each function, and the
/// overlap permission of the unit's functions.
/// Gives the unit's first rejection.
fn count_unit(tally: &Arc<Mutex<Tally>>, unit: &Unit, shard: Option<(u64, u64)>) -> Option<String> {
    let name = unit.name();
    let visited = Arc::clone(tally);
    let in_visit = name.clone();
    let permissions = Permissions::start();
    let states = States::visiting(move |function, form, inputs| visit(&visited, &in_visit, shard, function, form, inputs));
    // The active rules fill the unit's contract table only where a recording
    // asks them to.
    let relations = Relations::contracts_only();
    let refusal = unit.check();
    drop(states);
    drop(relations.finish());
    if !flips_only() {
        census::start();
    }
    let groups = permissions.finish();
    let counts = census::take();
    {
        let mut tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
        for (function, node, asked) in std::mem::take(&mut tally.flipped) {
            let text = groups
                .iter()
                .flat_map(|group| &group.functions)
                .filter(|record| record.function == function)
                .find_map(|record| record.spellings.get(&node))
                .map_or_else(|| format!("{node:?}"), |spelling| format!("{} `{}`", spelling.module, spelling.text.replace('\n', " ")));
            tally.list("record proved only where joins nest", format!("{name}: {function}: {text}: {asked}"));
        }
    }
    // The permission's problems are counted once, on one shard.
    if shard.is_none_or(|(index, _)| index == 0) {
        let mut tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
        for failed in groups.iter().flat_map(|group| &group.functions).filter(|f| f.permissions.is_err()) {
            *tally.unsupported.entry(format!("permission of {}", failed.function)).or_default() += 1;
        }
        let permission_problems = Counts {
            problems: counts.problems,
            ..Counts::default()
        };
        tally.function(&name, "the permission", &permission_problems);
    }
    refusal
}

fn variable(name: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| panic!("{name} is not set"))
}

/// The units of a target.
fn units_of(target: &str) -> Vec<Unit> {
    let keep = |path: &Path| path.is_dir() || path.extension().is_some_and(|extension| extension == "wf");
    let cases = |directory: &str, rules| cases_in(directory, keep).into_iter().map(move |path| Unit::Case(path, rules));
    match target {
        "conformance" => cases("tests/conformance/cases", RuleSet::Active).collect(),
        "next" => {
            let mut units = cases("tests/conformance/next/cases", RuleSet::Draft).collect::<Vec<_>>();
            units.extend(ledger_cases().into_iter().map(|path| Unit::Case(path, RuleSet::Draft)));
            units
        }
        "programs" => programs(&repository().join("tests/programs")).into_iter().map(|path| Unit::Case(path, RuleSet::Active)).collect(),
        "shapes" => shapes::all().into_iter().map(|(name, source)| Unit::Text(name, source)).collect(),
        "files" => programs(Path::new(&variable("WHITEFOOT_CENSUS_SOURCE"))).into_iter().map(|path| Unit::Case(path, RuleSet::Active)).collect(),
        "firn" | "halo" | "snowghost" => {
            let source = PathBuf::from(variable("WHITEFOOT_CENSUS_SOURCE"));
            let graph = source.join(match target {
                "firn" => "firn/modules.wfg",
                "halo" => "tests/halo-e2e/modules.wfg",
                _ => "renderer/modules.wfg",
            });
            assert!(graph.is_file(), "the checkout has no {}", graph.display());
            vec![Unit::Graph(graph)]
        }
        other => panic!("unknown target {other}"),
    }
}

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("the package is under the repository root").to_owned()
}

/// Each `.wf` file and module program directory below `directory`.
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

/// The case of each ledger row that is not among the draft's own cases.
fn ledger_cases() -> Vec<PathBuf> {
    let root = repository().join("tests/conformance");
    let mut found = BTreeSet::new();
    for entry in std::fs::read_dir(root.join("next/ledger")).expect("the ledger reads") {
        let text = std::fs::read_to_string(entry.expect("an entry reads").path()).expect("a ledger file reads");
        for row in text.lines() {
            let Some(id) = row.split("\"id\": \"").nth(1).and_then(|rest| rest.split('"').next()) else {
                continue;
            };
            for path in [root.join("cases").join(format!("{id}.wf")), root.join("cases").join(id)] {
                if path.exists() {
                    found.insert(path);
                }
            }
        }
    }
    found.into_iter().collect()
}

/// The names of the functions the library's sources define, to tell which of
/// them the counted programs built.
fn library_functions() -> BTreeSet<String> {
    crate::library::RECORDS
        .iter()
        .filter(|(path, _)| path.ends_with(".wf"))
        .flat_map(|(_, text)| text.lines())
        .filter_map(|line| line.trim_start().strip_prefix("fn "))
        .filter_map(|rest| rest.split(['(', ':', '<']).next())
        .map(str::to_owned)
        .collect()
}

/// The study over one target, `WHITEFOOT_CENSUS_TARGET` (`conformance`,
/// `next`, `programs`, `shapes`, `firn`, `halo` or `snowghost`), with
/// `_SOURCE` a downstream checkout, `_SHARD` the share of functions judged as
/// `INDEX/COUNT`, and `_SKIP` and `_ONLY` comma-separated parts of unit names
/// to leave out or keep. `_TRIALS` lowers the case trials of a run too slow
/// for the default. `_SUMS` set: each problem also sums its case trials
/// without and with nested joins.
#[test]
#[ignore = "research study run on demand"]
fn census_over_target() {
    let target = variable("WHITEFOOT_CENSUS_TARGET");
    let shard = std::env::var("WHITEFOOT_CENSUS_SHARD").ok().map(|shard| {
        let (index, count) = shard.split_once('/').expect("the shard is INDEX/COUNT");
        (index.parse::<u64>().expect("a number"), count.parse::<u64>().expect("a number"))
    });
    let parts = |name: &str| {
        std::env::var(name)
            .unwrap_or_default()
            .split(',')
            .filter(|part| !part.is_empty())
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    if std::env::var_os("WHITEFOOT_CENSUS_SUMS").is_some() {
        census::sum_trials();
    }
    if let Ok(trials) = std::env::var("WHITEFOOT_CENSUS_TRIALS") {
        census::limit_trials(trials.parse().expect("a number"));
    }
    let (skip, only) = (parts("WHITEFOOT_CENSUS_SKIP"), parts("WHITEFOOT_CENSUS_ONLY"));
    let units = units_of(&target)
        .into_iter()
        .filter(|unit| {
            let name = unit.name();
            !skip.iter().any(|part| name.contains(part)) && (only.is_empty() || only.iter().any(|part| name.contains(part)))
        })
        .collect::<Vec<_>>();
    // Each shape's counts are reported by themselves.
    if target == "shapes" || target == "files" {
        for unit in &units {
            let tally = Arc::new(Mutex::new(Tally::default()));
            let started = std::time::Instant::now();
            let refusal = count_unit(&tally, unit, shard);
            let tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
            println!("CENSUS shape {}: {} ({}s)", unit.name(), tally.line(), started.elapsed().as_secs());
            // Some shapes are rejected, for an obligation they leave open.
            let refusal = refusal.unwrap_or_default();
            println!("CENSUS shape {} refusal: {}", unit.name(), refusal.lines().next().unwrap_or("none"));
            if target == "files" {
                for row in tally.rows(&unit.name()).into_iter().filter(|row| row.contains("listed")) {
                    println!("{row}");
                }
            }
            assert!(!tally.listed.contains_key("violation"), "{:?}", tally.listed.get("violation"));
            // A program given by file may be refused before its function is
            // judged; its line above says why.
            assert!(target == "files" || tally.names.contains("probe"), "{} is not judged: {refusal}", unit.name());
            assert!(tally.unsupported.is_empty(), "{:?}", tally.unsupported);
        }
        return;
    }
    // A module program's graph is checked alone; the rest run side by side.
    let tally = Arc::new(Mutex::new(Tally::default()));
    let indexes = (0..units.len()).map(|index| PathBuf::from(index.to_string())).collect::<Vec<_>>();
    over_cases(&indexes, |index| {
        let unit = &units[index.to_str().and_then(|i| i.parse::<usize>().ok()).expect("an index")];
        println!("CENSUS {target} start {}", unit.name());
        let started = std::time::Instant::now();
        let refusal = count_unit(&tally, unit, shard);
        // The downstream programs must check; a case may be a rejected one.
        if let (Unit::Graph(_), Some(why)) = (unit, &refusal) {
            println!("CENSUS {target} rejected: {why}");
        }
        println!("CENSUS {target} done {} after {}s", unit.name(), started.elapsed().as_secs());
    });
    let tally = tally.lock().unwrap_or_else(PoisonError::into_inner);
    for row in tally.rows(&target) {
        println!("{row}");
    }
    let library = library_functions();
    let unvisited = library.iter().filter(|name| !tally.names.contains(*name)).cloned().collect::<Vec<_>>();
    println!("CENSUS {target} library functions not built = {}: {}", unvisited.len(), unvisited.join(" "));
    assert!(tally.functions > 0, "no function of {target} was judged");
    assert!(!tally.listed.contains_key("violation"), "a bounded proof the full search denies");
}

mod shapes;

mod counts;
