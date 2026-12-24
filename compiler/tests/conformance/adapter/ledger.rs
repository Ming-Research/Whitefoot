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
//! program makes a map with `map_new` is built with the draft's lowering of
//! maps, sequentially and with the `--par` one, and run, and each exit status
//! is compared. Every other `run` target is compared as acceptance: its program
//! holds no map, so the draft's lowering is the active one, which the walk runs.
//! A stop as unsupported under the draft's rules is counted and listed and
//! fails nothing until the switch, which needs the count to be zero.
//!
//! Two more reports are counted, listed and fail nothing. A rejection that
//! meets its target only through the rule map, the compiler citing another id
//! than the target's, does not show that the draft's own rule rejects: the
//! list says which entries' rule is still unanswered. And each ready line of
//! `tests/conformance/next/ready/` is judged too, so that one whose target the
//! draft's rules now reach is listed to move into the ledger; the map gives
//! such a target only where the cited id has that one destination.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::{Path, PathBuf};

use whitefoot::{
    CompilationFailure, CompilerLimits, ModuleEntry, ModuleProgramFailure, OverlapLowering, RuleSet,
    SourceInput, check_module_entry_under, check_module_program_under, check_under,
    compile_with_overlap_under, discover_module_sources, form_module_program_graph,
};

use super::super::corpus::{self, DiagnosticCoordinate, Expectation, Span, Verdict};
use super::super::json::{self, Value};
use super::{execute, failure_verdict};
use crate::support::sanitized;

/// Each active rule id's destinations in the draft: the distinct `new` of its
/// rows that do not retire, a `keep` row's being the id itself
/// (`spec/next/README.md`, "A case's rules").
type RuleMap = BTreeMap<String, BTreeSet<String>>;

/// One ledger line.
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
        Some((Expectation::Run(_), _)) => run_with_maps(&directory, &entry.id),
        _ => Verdict::Accept,
    }
}

/// The exit status of the case `id` in `directory`, built under the draft's
/// rules, where its program makes a map; acceptance for one that makes none.
/// The sequential and the parallel build must reach one status.
fn run_with_maps(directory: &Path, id: &str) -> Verdict {
    let Ok(source) = std::fs::read(directory.join(format!("{id}.wf"))) else {
        return Verdict::Accept;
    };
    if !String::from_utf8_lossy(&source).contains("= map_new::<") {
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
            RuleSet::Draft,
        );
    }
    let graph = match form_module_program_graph(&root.join("modules.wfg"), limits) {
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
    check_module_program_under(&graph, &inputs, limits, RuleSet::Draft)?;
    graph.entries().iter().try_for_each(|named| {
        check_module_entry_under(
            &graph,
            &inputs,
            ModuleEntry::Named(named.name()),
            limits,
            RuleSet::Draft,
        )
    })
}

/// The entries this process judges when a caller names them:
/// `WHITEFOOT_LEDGER_ENTRIES` holds entry ids apart by white space, and only
/// those entries are judged, each as a test named `ledger/<id>`. The fast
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

/// The ledger's targets hold under the draft's rules. The walk's parts run
/// this test beside the walk, each over the entries its shard names
/// (`.github/shard-tests.pl`); where entries are named
/// (`WHITEFOOT_LEDGER_ENTRIES`) it judges only those.
#[test]
fn the_ledger_reaches_its_target_under_the_draft_rules() {
    let entries = lines_of("ledger");
    let map = rule_map();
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
    let report = judge(&selected, &map, reach_under_draft);
    let ready = lines_of("ready");
    let ready = corpus::shard(ready.iter());
    let reached = reached_ready_lines(&ready, &map, reach_under_draft);
    for line in report.failures.iter().chain(&report.unsupported) {
        println!("{line}");
    }
    // Written past libtest's capture, so that a passing run's log holds the two
    // lists and the counts too.
    let mut said = "rejections whose target only the rule map gives, so that the draft's own rule has not answered:\n".to_owned();
    for line in &report.mapped_only {
        said.push_str(&format!("{line}\n"));
    }
    said.push_str("ready lines whose target the draft's rules now reach:\n");
    for id in &reached {
        said.push_str(&format!("  {id}\n"));
    }
    said.push_str(&format!(
        "verdict ledger: {} entries with a target judged, {} failed, {} unsupported under the draft's rules, \
         {} met only through the rule map; {} of {} ready lines reached\n",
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
    assert!(
        report.failures.is_empty(),
        "{} ledger entries miss their target under the draft's rules\n{}",
        report.failures.len(),
        report.failures.join("\n")
    );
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

#[test]
#[ignore = "a probe"]
fn probe1944() {
    let root = repository().join("compiler/tests/conformance/probe1944");
    let map = rule_map();
    let said = |verdict: Result<(), CompilationFailure>| match verdict {
        Ok(()) => "ACCEPT".to_owned(),
        Err(failure) => match failure_verdict(&failure) {
            Verdict::Reject(all) => format!(
                "REJECT {}",
                all.iter()
                    .map(|one| format!(
                        "{}@{}",
                        one.rule.clone().unwrap_or_default(),
                        one.coordinate.as_ref().map_or_else(String::new, |at| format!("{}:{}-{}", at.source_ordinal, at.byte_start, at.byte_end))
                    ))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            Verdict::Unsupported(text) | Verdict::Stopped(text) => {
                format!("UNSUPPORTED {}", text.replace('\n', " | ").chars().take(300).collect::<String>())
            }
            _ => "OTHER".to_owned(),
        },
    };
    for path in files_with_extension(&root.join("cases"), "wf") {
        let source = std::fs::read(&path).expect("a probe source");
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let result = check_under(&[SourceInput::new("probe.wf", &source)], CompilerLimits::default(), rules);
            println!("PROBE {:?} {rules:?} {}", path.file_stem().expect("a name"), said(result));
        }
    }
    let ready = lines_of("ready");
    let entries = lines_of("ledger");
    let named = entries.iter().map(|entry| entry.id.clone()).collect::<BTreeSet<_>>();
    let text = std::fs::read_to_string(corpus::corpus_directory().join("manifest.jsonl")).expect("the manifest");
    let bare = text
        .lines()
        .filter(|line| line.starts_with('{'))
        .map(|line| line[7..].split('"').next().expect("an id").to_owned())
        .filter(|id| !named.contains(id))
        .collect::<Vec<_>>();
    let work = ready
        .iter()
        .map(|entry| ("READY", entry.id.clone(), entry.new_case))
        .chain(bare.into_iter().map(|id| ("BARE", id, false)))
        .collect::<Vec<_>>();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(scope, || {
                    while let Some((kind, id, new_case)) = work.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        let corpus = corpus::corpus_directory();
                        let directory = if *new_case { corpus.join("next").join("cases") } else { corpus.join("cases") };
                        println!("{kind} {id} {}", said(check_under_draft(&directory, id)));
                    }
                })
                .expect("a worker");
        }
    });
    println!("PROBE map {}", map.len());
}
