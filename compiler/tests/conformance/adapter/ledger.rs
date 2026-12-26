//! The verdict ledger held to its targets beside the walk
//! (`spec/next/README.md`, "The verdict ledger";
//! `research/investigations/spec-redesign/SKELETON.md`, "The side-by-side
//! comparison").
//!
//! Before the switch the active rules are the acceptance path, and the walk
//! holds every manifest case to the manifest's verdict. This test holds each
//! ledger entry that names a target, and so each case new to the redesigned
//! language, to that target under the draft's rules
//! ([`whitefoot::RuleSet::Draft`]): its source verdict, reached through the
//! same front end with no cache, compared by the walk's own matcher with each
//! cited id mapped through the rule map, since the compiler cites the active
//! specification's ids and a target cites the draft's. A rule the draft
//! defines and the active specification does not, which the compiler cites
//! only under the draft's rules, is compared as itself. A `run` target whose
//! program makes a map with `map_new`, names a cancellation state with
//! `cancel_state`, or declares a const whose value holds a construction, is
//! built under the draft's rules, sequentially and with the `--par` lowering,
//! and run, and each exit status is compared: the draft lowers maps its own
//! way, it relates the targets of a statement that names a cancellation state
//! by rules of its own [SHARE-2], and it alone admits a const of an enum
//! [CONST-2], which no active lowering has met. Every other `run` target is
//! compared as acceptance: its draft lowering is the active one, which the walk
//! runs.
//! A manifest case with neither an entry nor a ready line keeps its verdict,
//! with its rule's one destination in the rule map. It is judged beside the
//! entries, as an entry with that target, so that a rule of the draft that
//! moves a verdict no line states fails here.
//! A stop as unsupported under the draft's rules is counted and listed and
//! fails nothing until the switch, which needs the count to be zero.
//!
//! A rejection that meets its target only through the rule map, the compiler
//! citing another id than the target's, does not show that the draft's own rule
//! rejects: it is counted and listed and fails nothing, and the list says which
//! entries' rule is still unanswered. Each ready line of
//! `tests/conformance/next/ready/` is judged too, and one whose target the
//! draft's rules reach fails the test until it moves into the ledger, which
//! then holds the target; the map gives such a target only where the cited id
//! has that one destination.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};

use whitefoot::{
    CompilationFailure, CompilerLimits, ModuleEntry, ModuleProgramFailure, OverlapLowering, RuleSet,
    SourceInput, check_module_entry_under, check_module_program_under, check_under,
    compile_with_overlap_under, discover_module_sources, form_module_program_graph_under,
};

use super::super::corpus::{self, DiagnosticCoordinate, Expectation, Span, Verdict};
use super::super::json::{self, Value};
use super::{execute, failure_verdict};
use crate::support::sanitized;

/// Each active rule id's destinations in the draft: the distinct `new` of its
/// rows that do not retire, a `keep` row's being the id itself
/// (`spec/next/README.md`, "A case's rules").
type RuleMap = BTreeMap<String, BTreeSet<String>>;

/// One ledger line, or the target a manifest case without a line keeps.
#[derive(Debug)]
struct Entry {
    id: String,
    /// The entry's target with its position assertion; `None` for a
    /// removed case, which runs nothing.
    target: Option<(Expectation, Option<Span>)>,
    /// Whether the source is new to the redesigned language, in
    /// `tests/conformance/next/cases/`, and not a manifest case.
    new_case: bool,
}

/// What judging the entries found.
#[derive(Debug, Default)]
struct Report {
    judged: usize,
    failures: Vec<String>,
    unsupported: Vec<String>,
    /// The entries whose rejection meets its target only through the rule map:
    /// the compiler cited another id than the target's.
    mapped_only: Vec<String>,
}

fn repository() -> PathBuf {
    corpus::corpus_directory()
        .parent()
        .and_then(Path::parent)
        .expect("the corpus lives at tests/conformance below the repository root")
        .to_path_buf()
}

fn rule_map_of(text: &str) -> Result<RuleMap, String> {
    let mut map = RuleMap::new();
    for (number, line) in text.lines().enumerate().skip(1) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [old, _part, disposition, new, ..] = fields.as_slice() else {
            return Err(format!(
                "rule map line {}: fewer than four fields",
                number + 1
            ));
        };
        if *old == "-" {
            continue;
        }
        let destinations = map.entry((*old).to_owned()).or_default();
        if *disposition != "retire" {
            destinations.insert((*new).to_owned());
        }
    }
    Ok(map)
}

/// The ids the rules of `text` define: each line that opens with `[ID] `.
fn defined_ids(text: &str) -> BTreeSet<String> {
    let rule_id = |id: &str| {
        id.split_once('-').is_some_and(|(family, number)| {
            !family.is_empty()
                && family.bytes().all(|byte| byte.is_ascii_uppercase())
                && !number.is_empty()
                && number.bytes().all(|byte| byte.is_ascii_digit())
        })
    };
    text.lines()
        .filter_map(|line| {
            let (id, rest) = line.strip_prefix('[')?.split_once(']')?;
            (rest.starts_with(' ') && rule_id(id)).then(|| id.to_owned())
        })
        .collect()
}

/// `map` with each rule `draft` defines and `active` does not, which no row
/// maps as an old id, mapped to itself: the compiler cites such a rule only
/// under the draft's rules, by the draft's own id.
fn with_draft_only_rules(mut map: RuleMap, draft: &str, active: &str) -> RuleMap {
    let active = defined_ids(active);
    for id in defined_ids(draft) {
        if !active.contains(&id) && !map.contains_key(&id) {
            map.insert(id.clone(), BTreeSet::from([id]));
        }
    }
    map
}

/// The text of a specification: its rules file followed by its appendix.
fn specification(files: [PathBuf; 2]) -> String {
    files
        .iter()
        .map(|path| {
            std::fs::read_to_string(path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The rule map of `spec/next/rules/`, with the draft-only rules mapped to
/// themselves.
fn rule_map() -> RuleMap {
    let directory = repository().join("spec").join("next").join("rules");
    let mut map = RuleMap::new();
    for path in files_with_extension(&directory, "tsv") {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        let rows = rule_map_of(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        for (old, destinations) in rows {
            map.entry(old).or_default().extend(destinations);
        }
    }
    let draft = specification([
        repository().join("spec").join("next").join("kernel-spec.md"),
        repository().join("spec").join("next").join("kernel-appendix.md"),
    ]);
    let active = specification([
        repository().join("spec").join("kernel-spec.md"),
        repository().join("spec").join("kernel-appendix.md"),
    ]);
    with_draft_only_rules(map, &draft, &active)
}

fn files_with_extension(directory: &Path, extension: &str) -> Vec<PathBuf> {
    let mut paths = std::fs::read_dir(directory)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", directory.display()))
        .map(|entry| entry.expect("a directory entry").path())
        .filter(|path| path.extension().is_some_and(|found| found == extension))
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

fn entry(value: &Value) -> Result<Entry, String> {
    let id = value
        .get("id")
        .and_then(Value::string)
        .ok_or("id must be a string")?
        .to_owned();
    let class = value
        .get("class")
        .and_then(Value::string)
        .ok_or_else(|| format!("{id}: class must be a string"))?;
    let target = match (value.get("target"), value.get("removed")) {
        (Some(target), None) => {
            let span = target.get("span").map(Span::read).transpose()?;
            Some((corpus::expectation(target)?, span))
        }
        (None, Some(Value::True)) => None,
        _ => {
            return Err(format!(
                "{id}: an entry has exactly one of target and removed"
            ));
        }
    };
    Ok(Entry {
        id,
        target,
        new_case: class == "new-case",
    })
}

fn entries_of(text: &str) -> Result<Vec<Entry>, String> {
    text.lines()
        .enumerate()
        .filter(|(_, line)| !line.trim().is_empty())
        .map(|(number, line)| {
            json::parse(line)
                .and_then(|value| entry(&value))
                .map_err(|error| format!("line {}: {error}", number + 1))
        })
        .collect()
}

/// Every line of the directory `part` of `tests/conformance/next/`, sorted by
/// id: `ledger`, or `ready`, whose lines have the ledger's form.
fn lines_of(part: &str) -> Vec<Entry> {
    let directory = corpus::corpus_directory().join("next").join(part);
    let mut entries = Vec::new();
    for path in files_with_extension(&directory, "jsonl") {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        entries.extend(
            entries_of(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display())),
        );
    }
    entries.sort_by(|left, right| left.id.cmp(&right.id));
    entries
}

/// The entries of the runnable cases of `manifest` that no line of `lines`
/// names: a case keeps the manifest's expectation and position, its rule
/// replaced by that rule's one destination. A case whose rule has none or
/// several needs a line that says which, so it is an error naming the case.
fn unlisted(
    manifest: Vec<corpus::Case>,
    lines: &[&[Entry]],
    map: &RuleMap,
) -> Result<Vec<Entry>, String> {
    let listed = lines
        .iter()
        .copied()
        .flatten()
        .map(|line| line.id.as_str())
        .collect::<BTreeSet<_>>();
    manifest
        .into_iter()
        .filter(|case| !listed.contains(case.id.as_str()))
        .map(|case| {
            let destination = |rule: &str| {
                let mut to = map.get(rule).into_iter().flatten();
                match (to.next(), to.next()) {
                    (Some(only), None) => Ok(only.clone()),
                    _ => Err(format!(
                        "{}: {rule} has no one destination in the rule map, and no line names the case's rule",
                        case.id
                    )),
                }
            };
            let target = match case.expect {
                Expectation::Reject(rule) => Expectation::Reject(destination(&rule)?),
                Expectation::RejectDiagnostics(mut expected) => {
                    for diagnostic in &mut expected {
                        diagnostic.rule = destination(&diagnostic.rule)?;
                    }
                    Expectation::RejectDiagnostics(expected)
                }
                kept => kept,
            };
            Ok(Entry {
                target: Some((target, case.span)),
                id: case.id,
                new_case: false,
            })
        })
        .collect()
}

/// Whether `reached` meets `target` once each cited id is mapped: the walk's
/// matcher, with the target's rule among the destinations of the rule the
/// compiler cited in place of equality.
fn matched(target: &Expectation, span: Option<Span>, reached: &Verdict, map: &RuleMap) -> bool {
    let cites = |cited: Option<&String>, wanted: &str| {
        cited.is_some_and(|cited| map.get(cited).is_some_and(|to| to.contains(wanted)))
    };
    let verdict = match (target, reached) {
        (Expectation::Accept | Expectation::Run(_), Verdict::Accept) => true,
        (Expectation::Run(status), Verdict::Run(reached)) => status == reached,
        (Expectation::Reject(rule), Verdict::Reject(reached)) => {
            reached.len() == 1 && cites(reached[0].rule.as_ref(), rule)
        }
        (Expectation::RejectDiagnostics(expected), Verdict::Reject(reached)) => {
            expected.len() == reached.len()
                && expected.iter().zip(reached).all(|(expected, reached)| {
                    cites(reached.rule.as_ref(), &expected.rule)
                        && reached.coordinate == Some(expected.coordinate)
                        && expected
                            .expected
                            .as_ref()
                            .is_none_or(|terminals| reached.expected.as_ref() == Some(terminals))
                })
        }
        (Expectation::Unsupported, Verdict::Unsupported(_)) => true,
        _ => false,
    };
    verdict
        && span.is_none_or(|span| {
            matches!(reached, Verdict::Reject(reached)
            if reached.len() == 1
                && reached[0].coordinate == Some(DiagnosticCoordinate {
                    source_ordinal: 0,
                    byte_start: span.start,
                    byte_end: span.end,
                }))
        })
}

/// The pairs of a cited id and the target's in which they differ, of a
/// rejection that meets `target`.
fn cited_otherwise(target: &Expectation, reached: &Verdict) -> Vec<(String, String)> {
    let wanted = match target {
        Expectation::Reject(rule) => vec![rule],
        Expectation::RejectDiagnostics(expected) => {
            expected.iter().map(|expected| &expected.rule).collect()
        }
        _ => return Vec::new(),
    };
    let Verdict::Reject(reached) = reached else {
        return Vec::new();
    };
    reached
        .iter()
        .zip(wanted)
        .filter_map(|(reached, wanted)| Some((reached.rule.clone()?, wanted.clone())))
        .filter(|(cited, wanted)| cited != wanted)
        .collect()
}

/// Judges each entry with a target by the verdict `reach` gives it, printing
/// one `entry <id>` line for each; a removed entry runs nothing.
fn judge(entries: &[&Entry], map: &RuleMap, reach: impl Fn(&Entry) -> Verdict) -> Report {
    let mut report = Report::default();
    for &entry in entries {
        let Some((target, span)) = &entry.target else {
            continue;
        };
        report.judged += 1;
        let reached = reach(entry);
        if matches!(reached, Verdict::Unsupported(_)) && *target != Expectation::Unsupported {
            println!("entry {} unsupported", entry.id);
            report
                .unsupported
                .push(format!("  {} reached {reached:?}", entry.id));
        } else if matched(target, *span, &reached, map) {
            println!("entry {} ok", entry.id);
            for (cited, wanted) in cited_otherwise(target, &reached) {
                report.mapped_only.push(format!(
                    "  {} cites {cited} for {wanted} (destinations: {})",
                    entry.id,
                    map[&cited].len()
                ));
            }
        } else {
            println!("entry {} FAILED", entry.id);
            report.failures.push(format!(
                "  {} want {target:?} reached {reached:?}",
                entry.id
            ));
        }
    }
    report
}

/// Reaches every entry of `entries` that has a target, on the walk's threads,
/// and gives the verdicts back by entry, so that what judges them prints and
/// lists in the ledger's order.
fn reach_together(
    entries: &[&Entry],
    reach: impl Fn(&Entry) -> Verdict + Sync,
) -> impl Fn(&Entry) -> Verdict {
    let targeted: Vec<&Entry> = entries
        .iter()
        .copied()
        .filter(|entry| entry.target.is_some())
        .collect();
    let verdicts = super::run_cases(&targeted, super::case_workers(), |entry| {
        let _named = NamedPanic(&entry.id);
        reach(entry)
    });
    let verdicts: BTreeMap<String, Verdict> = targeted
        .iter()
        .map(|entry| entry.id.clone())
        .zip(verdicts)
        .collect();
    move |entry| verdicts[&entry.id].clone()
}

/// Says which entry a worker thread was judging when it panicked, which the
/// thread's own panic message does not.
struct NamedPanic<'a>(&'a str);

impl Drop for NamedPanic<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("verdict ledger: the panic above is from entry {}", self.0);
        }
    }
}

/// The ready lines whose target `reach` now gives: met as an entry's is, but
/// with no cited id that has another destination than the target, since such a
/// citation does not say that the target's rule is the one that rejected.
fn reached_ready_lines(
    lines: &[&Entry],
    map: &RuleMap,
    reach: impl Fn(&Entry) -> Verdict,
) -> Vec<String> {
    lines
        .iter()
        .filter(|line| {
            line.target.as_ref().is_some_and(|(target, span)| {
                let reached = reach(line);
                matched(target, *span, &reached, map)
                    && cited_otherwise(target, &reached)
                        .iter()
                        .all(|(cited, _)| map[cited].len() == 1)
            })
        })
        .map(|line| line.id.clone())
        .collect()
}

/// An entry's source verdict under the draft's rules.
fn reach_under_draft(entry: &Entry) -> Verdict {
    let directory = if entry.new_case {
        corpus::corpus_directory().join("next").join("cases")
    } else {
        corpus::corpus_directory().join("cases")
    };
    if let Err(failure) = check_under_draft(&directory, &entry.id) {
        return failure_verdict(&failure);
    }
    match &entry.target {
        Some((Expectation::Run(_), _)) => run_under_draft(&directory, &entry.id),
        _ => Verdict::Accept,
    }
}

/// The exit status of the case `id` in `directory`, built under the draft's
/// rules, where its program makes a map, names a cancellation state or
/// declares a const that holds a construction;
/// acceptance for any other.
/// The sequential and the parallel build must reach one status.
fn run_under_draft(directory: &Path, id: &str) -> Verdict {
    let Ok(source) = std::fs::read(directory.join(format!("{id}.wf"))) else {
        return Verdict::Accept;
    };
    let text = String::from_utf8_lossy(&source);
    let constructed = text
        .split("\nconst ")
        .skip(1)
        .any(|declared| declared.split(';').next().is_some_and(|value| value.contains('(')));
    if !constructed && !["= map_new::<", "::cancel_state("].iter().any(|form| text.contains(form)) {
        return Verdict::Accept;
    }
    let logical = format!("{id}.wf");
    let inputs = [SourceInput::new(&logical, &source)];
    let run = |overlap| {
        match compile_with_overlap_under(&inputs, CompilerLimits::default(), overlap, RuleSet::Draft) {
            Ok(module) => execute(&sanitized(module), None),
            // The case is accepted, so a stop here is no source verdict.
            Err(failure) => Verdict::Stopped(format!("the {overlap:?} build failed: {failure}")),
        }
    };
    let sequential = run(OverlapLowering::Off);
    if !matches!(sequential, Verdict::Run(_)) {
        return sequential;
    }
    let parallel = run(OverlapLowering::OnWithCallGrain);
    if parallel != sequential {
        return Verdict::Stopped(format!(
            "the --par build reached {parallel:?}, the ordinary build {sequential:?}"
        ));
    }
    sequential
}

/// The source check of the case `id` in `directory` under the draft's rules:
/// a one-record case through the source check, a module-form case through
/// the program check and then each named entry's.
pub(super) fn check_under_draft(directory: &Path, id: &str) -> Result<(), CompilationFailure> {
    check_with(directory, id, RuleSet::Draft)
}

/// Judges each program of `probe2146/` under both rule sets and prints what each says.
#[test]
fn probe_2146() {
    let directory = repository().join("probe2146");
    let mut names: Vec<String> = std::fs::read_dir(&directory)
        .expect("probe directory")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("name"))
        .map(|name| name.strip_suffix(".wf").map(str::to_owned).unwrap_or(name))
        .collect();
    names.sort();
    for name in &names {
        for (label, rules) in [("active", RuleSet::Active), ("draft", RuleSet::Draft)] {
            match check_with(&directory, name, rules) {
                Ok(()) => println!("PROBE {name} {label}: accept"),
                Err(failure) => {
                    let text = failure.to_string();
                    for line in text.lines() {
                        let head: String = line.chars().take(200).collect();
                        let cut = if line.chars().count() > 200 { line.chars().skip(line.chars().count().max(400) - 200).collect() } else { String::new() };
                        println!("PROBE {name} {label}: {head} ... {cut}");
                    }
                }
            }
        }
    }
}

fn check_with(directory: &Path, id: &str, rules: RuleSet) -> Result<(), CompilationFailure> {
    let limits = CompilerLimits::default();
    let root = directory.join(id);
    if !root.join("modules.wfg").is_file() {
        let path = directory.join(format!("{id}.wf"));
        let source = std::fs::read(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        let logical = format!("{id}.wf");
        return check_under(
            &[SourceInput::new(&logical, &source)],
            limits,
            rules,
        );
    }
    let graph = match form_module_program_graph_under(&root.join("modules.wfg"), limits, rules) {
        Ok(graph) => graph,
        Err(ModuleProgramFailure::Compilation(failure)) => return Err(failure),
        Err(ModuleProgramFailure::Discovery(failure)) => panic!("{id}: {failure}"),
    };
    let sources =
        discover_module_sources(&root, &graph).unwrap_or_else(|failure| panic!("{id}: {failure}"));
    let inputs: Vec<_> = sources
        .iter()
        .map(|source| {
            SourceInput::new(&source.logical_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect();
    check_module_program_under(&graph, &inputs, limits, rules)?;
    graph.entries().iter().try_for_each(|named| {
        check_module_entry_under(
            &graph,
            &inputs,
            ModuleEntry::Named(named.name()),
            limits,
            rules,
        )
    })
}

/// The entries this process judges when a caller names them:
/// `WHITEFOOT_LEDGER_ENTRIES` holds ids apart by white space, each an entry's
/// or that of a manifest case with no line, and only those are judged, each as a test named `ledger/<id>`. The fast
/// workflow of the wf-agents engine names one entry as `ledger/<id>` this way
/// (.github/workflows/fast.yml). Unset, every entry is judged.
fn named_entries() -> Option<Vec<String>> {
    let names = std::env::var("WHITEFOOT_LEDGER_ENTRIES").ok()?;
    Some(names.split_whitespace().map(str::to_owned).collect())
}

/// Judges the entries `names` names, one at a time and in the order given,
/// saying of each, as the walk says of a case it was asked for by name
/// (`.github/junit.py` reads these lines): that it started, what it said, and
/// its verdict as a test named `ledger/<id>`, with the seconds the judging
/// took (none for an entry with no target, which runs nothing). An entry the
/// draft's rules cannot yet judge is `ignored`, so that its result reads as
/// skipped with what it said and not as its target reached; it fails nothing,
/// as the ledger's whole walk lists it and fails nothing until the switch. An
/// id no entry has is said and is no test.
fn judge_named(
    entries: &[Entry],
    map: &RuleMap,
    names: &[String],
    say: &mut dyn FnMut(String),
    reach: &dyn Fn(&Entry) -> Verdict,
) -> Report {
    let mut whole = Report::default();
    for name in names {
        let Some(entry) = entries.iter().find(|entry| &entry.id == name) else {
            say(format!("case ledger/{name}: no entry of the ledger has this id"));
            continue;
        };
        say(format!("case ledger/{name} started"));
        let started = std::time::Instant::now();
        let report = judge(&[entry], map, reach);
        let took = started.elapsed();
        for line in &report.failures {
            say(format!("case ledger/{name} said {}", line.trim()));
        }
        for line in &report.unsupported {
            say(format!(
                "case ledger/{name} said unsupported under the draft's rules:{}",
                line.trim().trim_start_matches(entry.id.as_str())
            ));
        }
        for line in &report.mapped_only {
            say(format!(
                "case ledger/{name} said the draft's own rule has not answered:{}",
                line.trim().trim_start_matches(entry.id.as_str())
            ));
        }
        if report.judged == 0 {
            say(format!(
                "case ledger/{name} said has no target: a removed case runs nothing"
            ));
        }
        let word = if !report.failures.is_empty() {
            "FAILED"
        } else if !report.unsupported.is_empty() {
            "ignored"
        } else {
            "ok"
        };
        // A removed entry runs nothing, so it has no seconds.
        let took = (report.judged > 0).then_some(took);
        say(corpus::result_line(&format!("ledger/{name}"), word, took));
        whole.judged += report.judged;
        whole.failures.extend(report.failures);
        whole.unsupported.extend(report.unsupported);
        whole.mapped_only.extend(report.mapped_only);
    }
    whole
}

/// What fails the ledger's walk: an entry that misses its target, and a ready
/// line whose target the draft's rules reach, which the ledger must hold.
fn failures_of_the_walk(report: &Report, reached: &[String]) -> Result<(), String> {
    let mut said = String::new();
    if !report.failures.is_empty() {
        said.push_str(&format!(
            "{} ledger entries, or manifest cases with no line, miss their target under the draft's rules\n{}\n",
            report.failures.len(),
            report.failures.join("\n")
        ));
    }
    if !reached.is_empty() {
        said.push_str(&format!(
            "{} ready lines have a target the draft's rules reach: move each into the ledger, without `waits`\n  {}\n",
            reached.len(),
            reached.join("\n  ")
        ));
    }
    if said.is_empty() { Ok(()) } else { Err(said) }
}

/// The ledger's targets hold under the draft's rules, as do the verdicts of
/// the manifest cases no line names, and no ready line is reached. The walk's
/// parts run this test beside the walk, each over the entries its shard names
/// (`.github/shard-tests.pl`); where entries are named
/// (`WHITEFOOT_LEDGER_ENTRIES`) it judges only those.
#[test]
fn the_ledger_reaches_its_target_under_the_draft_rules() {
    let mut entries = lines_of("ledger");
    let ready = lines_of("ready");
    let map = rule_map();
    let kept = unlisted(corpus::load(), &[&entries, &ready], &map).unwrap_or_else(|error| panic!("{error}"));
    let kept_count = kept.len();
    entries.extend(kept);
    if let Some(names) = named_entries() {
        let report = judge_named(
            &entries,
            &map,
            &names,
            &mut |line| println!("{line}"),
            &reach_under_draft,
        );
        assert!(
            report.failures.is_empty(),
            "{} named ledger entries miss their target under the draft's rules\n{}",
            report.failures.len(),
            report.failures.join("\n")
        );
        return;
    }
    let selected = corpus::shard(entries.iter());
    let report = judge(&selected, &map, reach_together(&selected, reach_under_draft));
    let ready = corpus::shard(ready.iter());
    let reached = reached_ready_lines(&ready, &map, reach_together(&ready, reach_under_draft));
    for line in report.failures.iter().chain(&report.unsupported) {
        println!("{line}");
    }
    // Written past libtest's capture, so that a passing run's log holds the
    // list and the counts too.
    let mut said = "rejections whose target only the rule map gives, so that the draft's own rule has not answered:\n".to_owned();
    for line in &report.mapped_only {
        said.push_str(&format!("{line}\n"));
    }
    said.push_str(&format!(
        "verdict ledger: {} entries with a target judged, {} failed, {} unsupported under the draft's rules, \
         {} met only through the rule map; {} of {} ready lines reached; \
         {kept_count} manifest cases with no line are among the entries of all shards\n",
        report.judged,
        report.failures.len(),
        report.unsupported.len(),
        report.mapped_only.len(),
        reached.len(),
        ready.len()
    ));
    std::io::stderr()
        .write_all(said.as_bytes())
        .expect("write the ledger's report");
    if let Err(said) = failures_of_the_walk(&report, &reached) {
        panic!("{said}");
    }
}

/// A map program is run and held to the exit status its target names.
#[test]
fn a_map_program_with_another_exit_status_misses_its_target() {
    let entries = lines_of("ledger");
    let mut entry = entries
        .into_iter()
        .find(|entry| entry.id == "share-pos-map-as-the-state-one-object")
        .expect("the ledger has the case");
    let map = rule_map();
    assert_eq!(entry.target, Some((Expectation::Run(6), None)));
    let report = judge(&[&entry], &map, reach_under_draft);
    assert!(report.failures.is_empty(), "{report:?}");
    entry.target = Some((Expectation::Run(5), None));
    let report = judge(&[&entry], &map, reach_under_draft);
    assert_eq!(report.failures.len(), 1, "{report:?}");
    assert!(report.failures[0].contains("reached Run(6)"), "{report:?}");
}

const FIXTURE_MAP: &str = "old\tpart\tdisposition\tnew\titem\tnote
KEEP-1\tall\tkeep\tKEEP-1\tS1\t
OLD-2\tall\tmerge\tKEEP-1\tS1\t
SPLIT-3\t1-2\trenumber\tLEFT-3\tS2\t
SPLIT-3\t3-4\trenumber\tRIGHT-3\tS2\t
GONE-4\tall\tretire\t-\tS3\t
-\t-\tnew\tNEW-5\tS3\t
";

fn reject(rule: &str) -> Verdict {
    Verdict::Reject(vec![corpus::RejectedDiagnostic {
        rule: Some(rule.to_owned()),
        coordinate: None,
        expected: None,
    }])
}

#[test]
fn the_rule_map_gives_each_cited_id_its_destinations() {
    let map = rule_map_of(FIXTURE_MAP).expect("the fixture map reads");
    let destinations = |id: &str| {
        map.get(id)
            .map(|to| to.iter().cloned().collect::<Vec<_>>())
            .unwrap_or_default()
    };
    assert_eq!(destinations("KEEP-1"), ["KEEP-1"]);
    assert_eq!(destinations("OLD-2"), ["KEEP-1"]);
    assert_eq!(destinations("SPLIT-3"), ["LEFT-3", "RIGHT-3"]);
    assert!(destinations("GONE-4").is_empty());
    assert!(destinations("NEW-5").is_empty());
    assert!(rule_map_of("old\tpart\nKEEP-1\tall\n").is_err());
}

#[test]
fn ledger_entries_are_held_to_their_targets_under_mapped_rules() {
    let map = rule_map_of(FIXTURE_MAP).expect("the fixture map reads");
    let entries = entries_of(concat!(
        r#"{"id":"merged","target":{"kind":"reject","rule":"KEEP-1"},"class":"renumbered","why":"w"}"#,
        "\n",
        r#"{"id":"split","target":{"kind":"reject","rule":"RIGHT-3"},"class":"renumbered","why":"w"}"#,
        "\n",
        r#"{"id":"differs","target":{"kind":"accept"},"class":"tightened","why":"w"}"#,
        "\n",
        r#"{"id":"retired-cite","target":{"kind":"reject","rule":"GONE-4"},"class":"tightened","why":"w"}"#,
        "\n",
        r#"{"id":"gap","target":{"kind":"accept"},"class":"new-case","why":"w"}"#,
        "\n",
        r#"{"id":"ran","target":{"kind":"run","exit":3},"class":"run-behavior","why":"w"}"#,
        "\n",
        r#"{"id":"gone","removed":true,"replaced_by":[],"obligations":[{"old":null,"new":null,"why":"w"}],"class":"capability-retired","why":"w"}"#,
        "\n",
    ))
    .expect("the fixture ledger reads");
    assert!(
        entries
            .iter()
            .any(|entry| entry.id == "gap" && entry.new_case)
    );
    let all = entries.iter().collect::<Vec<_>>();
    let report = judge(&all, &map, |entry| match entry.id.as_str() {
        "merged" => reject("OLD-2"),
        "split" => reject("SPLIT-3"),
        "differs" => reject("KEEP-1"),
        "retired-cite" => reject("GONE-4"),
        "gap" => Verdict::Unsupported("a capability the draft's front end lacks".to_owned()),
        "ran" => Verdict::Accept,
        other => panic!("entry {other} is judged though it names no target"),
    });
    assert_eq!(report.judged, 6, "{report:?}");
    let failed = report
        .failures
        .iter()
        .map(|line| line.split_whitespace().next().unwrap_or_default())
        .collect::<Vec<_>>();
    assert_eq!(failed, ["differs", "retired-cite"], "{report:?}");
    assert_eq!(report.unsupported.len(), 1, "{report:?}");
    assert!(report.unsupported[0].contains("gap"), "{report:?}");
    // The entries another id's citation meets are listed; one that misses its
    // target is a failure only.
    assert_eq!(
        report.mapped_only,
        [
            "  merged cites OLD-2 for KEEP-1 (destinations: 1)",
            "  split cites SPLIT-3 for RIGHT-3 (destinations: 2)",
        ],
        "{report:?}"
    );
    assert!(entries_of(r#"{"id":"both","target":{"kind":"accept"},"removed":true,"class":"tightened","why":"w"}"#).is_err());
    assert!(entries_of(r#"{"id":"neither","class":"tightened","why":"w"}"#).is_err());
}

/// An entry whose target the compiler cites by the target's own id is met by
/// the draft's rule and is not listed as met through the map; a ready line is
/// listed as reached when it is met so, when its cited id has the target as
/// its one destination, or when it accepts, and not when it misses, stops as
/// unsupported or is met by one of several destinations.
#[test]
fn a_ready_line_is_reached_only_where_the_citation_says_which_rule_rejected() {
    let map = rule_map_of(FIXTURE_MAP).expect("the fixture map reads");
    let line = |id: &str, target: &str| {
        format!(
            r#"{{"id":"{id}","target":{target},"class":"new-case","why":"w","waits":"w"}}"#
        )
    };
    let lines = entries_of(
        &[
            line("own-id", r#"{"kind":"reject","rule":"KEEP-1"}"#),
            line("one-destination", r#"{"kind":"reject","rule":"KEEP-1"}"#),
            line("two-destinations", r#"{"kind":"reject","rule":"RIGHT-3"}"#),
            line("accepts", r#"{"kind":"accept"}"#),
            line("misses", r#"{"kind":"accept"}"#),
            line("stops", r#"{"kind":"accept"}"#),
            r#"{"id":"gone","removed":true,"replaced_by":[],"class":"capability-retired","why":"w","waits":"w"}"#
                .to_owned(),
        ]
        .join("\n"),
    )
    .expect("the fixture lines read");
    let reach = |line: &Entry| match line.id.as_str() {
        "own-id" | "misses" => reject("KEEP-1"),
        "one-destination" => reject("OLD-2"),
        "two-destinations" => reject("SPLIT-3"),
        "accepts" => Verdict::Accept,
        "stops" => Verdict::Unsupported("a capability the draft's front end lacks".to_owned()),
        other => panic!("line {other} is judged though it names no target"),
    };
    let all = lines.iter().collect::<Vec<_>>();
    assert_eq!(
        reached_ready_lines(&all, &map, reach),
        ["own-id", "one-destination", "accepts"]
    );
    let report = judge(&all[..1], &map, reach);
    assert!(report.failures.is_empty() && report.mapped_only.is_empty(), "{report:?}");
    // A reached line fails the walk though every entry meets its target, and a
    // line that is not reached fails nothing.
    assert_eq!(failures_of_the_walk(&report, &[]), Ok(()));
    let said = failures_of_the_walk(&report, &reached_ready_lines(&all[..1], &map, reach))
        .expect_err("a reached ready line fails the walk");
    assert!(
        said.starts_with("1 ready lines have a target the draft's rules reach") && said.contains("own-id"),
        "{said}"
    );
}

/// A manifest case is judged beside the entries when neither the ledger nor
/// the ready lines name it, and is then held to its own expectation and
/// position with its rule mapped. A case whose rule the map does not settle
/// must have a line.
#[test]
fn a_manifest_case_without_a_line_is_held_to_its_own_verdict() {
    let map = rule_map_of(FIXTURE_MAP).expect("the fixture map reads");
    let case = |id: &str, expect: Expectation, span: Option<Span>| corpus::Case {
        id: id.to_owned(),
        expect,
        span,
        reason: None,
        arrange: None,
    };
    let rejects = |rule: &str| Expectation::Reject(rule.to_owned());
    let ledger = entries_of(
        r#"{"id":"in-the-ledger","target":{"kind":"accept"},"class":"tightened","why":"w"}"#,
    )
    .expect("the fixture ledger reads");
    let ready = entries_of(
        r#"{"id":"is-ready","target":{"kind":"accept"},"class":"tightened","why":"w","waits":"w"}"#,
    )
    .expect("the fixture ready line reads");
    let span = Span { start: 3, end: 5 };
    let kept = unlisted(
        vec![
            case("in-the-ledger", rejects("SPLIT-3"), None),
            case("is-ready", rejects("SPLIT-3"), None),
            case("keeps-its-rule", rejects("OLD-2"), Some(span)),
            case("now-accepted", rejects("KEEP-1"), None),
            case("still-accepted", Expectation::Accept, None),
        ],
        &[&ledger, &ready],
        &map,
    )
    .expect("each case without a line has one destination");
    let ids = kept.iter().map(|entry| entry.id.as_str()).collect::<Vec<_>>();
    assert_eq!(ids, ["keeps-its-rule", "now-accepted", "still-accepted"]);
    assert_eq!(kept[0].target, Some((rejects("KEEP-1"), Some(span))));
    let all = kept.iter().collect::<Vec<_>>();
    let report = judge(&all, &map, |entry| match entry.id.as_str() {
        "keeps-its-rule" => reject("OLD-2"),
        _ => Verdict::Accept,
    });
    // The first cites the right rule at another place than the manifest's.
    let failed = report
        .failures
        .iter()
        .map(|line| line.split_whitespace().next().unwrap_or_default())
        .collect::<Vec<_>>();
    assert_eq!(failed, ["keeps-its-rule", "now-accepted"], "{report:?}");
    for unsettled in ["SPLIT-3", "GONE-4", "LOST-9"] {
        let error = unlisted(vec![case("owes-a-line", rejects(unsettled), None)], &[], &map)
            .expect_err("a rule without one destination needs a line");
        assert!(error.starts_with(&format!("owes-a-line: {unsettled}")), "{error}");
    }
}

/// A rule only the draft defines is compared as itself, while an id of
/// neither specification, a draft rule other than the target, and an active
/// id that no row maps reach no target.
#[test]
fn a_draft_only_rule_is_compared_as_itself() {
    let map = with_draft_only_rules(
        rule_map_of(FIXTURE_MAP).expect("the fixture map reads"),
        "[NEW-5] A draft rule.\n[NEW-6] Another.\n[KEEP-1] Kept.\n Rejection: [NEW-5] at the node.\n",
        "[KEEP-1] Kept.\n[STAY-7] Active alone.\n",
    );
    let target = |rule: &str| Expectation::Reject(rule.to_owned());
    assert!(matched(&target("NEW-5"), None, &reject("NEW-5"), &map));
    assert!(!matched(&target("NEW-5"), None, &reject("NEW-6"), &map));
    assert!(!matched(&target("LOST-9"), None, &reject("LOST-9"), &map));
    assert!(!matched(&target("STAY-7"), None, &reject("STAY-7"), &map));
    assert!(matched(&target("KEEP-1"), None, &reject("OLD-2"), &map));
    assert_eq!(
        defined_ids("[NEW-5] A rule.\n[not-a-rule] x\n[NEW-6]: no space\ntext [NEW-7] cited\n"),
        BTreeSet::from(["NEW-5".to_owned()])
    );
}

#[test]
fn named_ledger_entries_are_judged_alone_and_said_by_name() {
    let map = rule_map_of(FIXTURE_MAP).expect("the fixture map reads");
    let entries = entries_of(concat!(
        r#"{"id":"merged","target":{"kind":"reject","rule":"KEEP-1"},"class":"renumbered","why":"w"}"#,
        "\n",
        r#"{"id":"differs","target":{"kind":"accept"},"class":"tightened","why":"w"}"#,
        "\n",
        r#"{"id":"gap","target":{"kind":"accept"},"class":"new-case","why":"w"}"#,
        "\n",
        r#"{"id":"gone","removed":true,"replaced_by":[],"obligations":[{"old":null,"new":null,"why":"w"}],"class":"capability-retired","why":"w"}"#,
        "\n",
        r#"{"id":"untouched","target":{"kind":"accept"},"class":"tightened","why":"w"}"#,
        "\n",
    ))
    .expect("the fixture ledger reads");
    let names = ["gap", "merged", "differs", "no-such-entry", "gone"]
        .map(str::to_owned)
        .to_vec();
    let mut said = Vec::new();
    let report = judge_named(
        &entries,
        &map,
        &names,
        &mut |line| said.push(line),
        &|entry: &Entry| match entry.id.as_str() {
            "merged" => reject("OLD-2"),
            "differs" => reject("KEEP-1"),
            "gap" => Verdict::Unsupported("a capability the draft's front end lacks".to_owned()),
            other => panic!("entry {other} is judged though the caller did not name it"),
        },
    );
    // Each verdict line ends in the seconds its judging took, to the
    // millisecond, except an entry with no target, which did no work.
    let tests = said
        .iter()
        .filter(|line| line.starts_with("test "))
        .map(String::as_str)
        .collect::<Vec<_>>();
    let ends_in_seconds = |line: &str, head: &str| {
        let rest = line
            .strip_prefix(head)
            .unwrap_or_else(|| panic!("{line:?} does not start {head:?}"));
        let digits = rest
            .strip_prefix(" <")
            .and_then(|rest| rest.strip_suffix("s>"))
            .unwrap_or_else(|| panic!("{line:?} does not end in its seconds"));
        let (whole, fraction) = digits.split_once('.').expect("seconds with a fraction");
        assert!(
            !whole.is_empty()
                && whole.bytes().all(|byte| byte.is_ascii_digit())
                && fraction.len() == 3
                && fraction.bytes().all(|byte| byte.is_ascii_digit()),
            "{line:?}"
        );
    };
    assert_eq!(tests.len(), 4, "{said:#?}");
    ends_in_seconds(tests[0], "test ledger/gap ... ignored");
    ends_in_seconds(tests[1], "test ledger/merged ... ok");
    ends_in_seconds(tests[2], "test ledger/differs ... FAILED");
    assert_eq!(tests[3], "test ledger/gone ... ok", "{said:#?}");
    assert_eq!(said[0], "case ledger/gap started", "{said:#?}");
    assert!(
        said.iter().any(|line| line.starts_with("case ledger/gap said unsupported")),
        "{said:#?}"
    );
    assert!(
        said.contains(
            &"case ledger/merged said the draft's own rule has not answered: cites OLD-2 for KEEP-1 (destinations: 1)"
                .to_owned()
        ),
        "{said:#?}"
    );
    assert!(
        said.iter().any(|line| line.starts_with("case ledger/differs said differs want")),
        "{said:#?}"
    );
    assert!(
        said.contains(&"case ledger/no-such-entry: no entry of the ledger has this id".to_owned()),
        "{said:#?}"
    );
    assert!(!said.iter().any(|line| line.contains("untouched")), "{said:#?}");
    assert_eq!(report.judged, 3, "{report:?}");
    assert_eq!(report.failures.len(), 1, "{report:?}");
    assert_eq!(report.unsupported.len(), 1, "{report:?}");
}
