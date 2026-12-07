//! The named native adapter for the compiler-independent conformance corpus.
//!
//! `tests/conformance/runner.py` owns the corpus: its structure, its declared
//! rule coverage, and the schema of one manifest line. This module owns the
//! other half its docstring names — driving each case through a real
//! toolchain and reducing the outcome to one corpus verdict. It re-derives
//! none of the corpus: it reads the same `manifest.jsonl` bytes and applies
//! the same match rule. There is no readiness axis: `runnable` is the only
//! status a manifest line may carry, so every case must reach its declared
//! verdict and a case that does not is a defect rather than a status.
//!
//! The split is deliberate. Python states what the corpus *is*, which must
//! outlive this compiler; Rust states what *this* toolchain does with it,
//! because reproducing compiler behaviour in Python would create a second,
//! divergent implementation of the language.
//!
//! A source `accept` or `reject` reaches the complete semantic-publication
//! boundary of the ordinary compiler path. A `run` or `unsupported` case
//! continues through ordinary lowering and target compilation, and a `run`
//! then reaches a real invocation: the emitted module is linked with the same
//! host arguments every Whitefoot executable uses, the manifest's `arrange`
//! is realized as actual fixture files, actual argument bytes, an actual
//! standard input, and actual redirection. A process that ends without an exit
//! status is a harness stop, never a language verdict.
//! Nothing about a case's identity, name, or family selects a path here.
//!
//! The corpus-wide run is an ordinary test in the shared source-corpus
//! executable. It obtains every case's verdict and executes each run case.
//! `make conformance-run` selects it for focused use; the full gate reaches
//! it once through the normal corpus tests, with no ignored opt-in. The
//! adapter excludes no case, weakens no expectation, and skips nothing;
//! running it prints the complete tally. Only a caller that asks walks fewer
//! cases: a shard of them (`WHITEFOOT_CONFORMANCE_SHARD`) or the cases it
//! names by id (`WHITEFOOT_CONFORMANCE_CASES`), and the gate sets neither.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use whitefoot::{
    BuildCache, CheckOutcome, CompilationFailure, CompilationFailureKind, CompilerLimits,
    DiagnosticFormat, HOST_LINK_LIBRARIES, HOST_OPTIMIZATION_ARGUMENTS, ModuleEntry,
    ModuleProgramFailure, OverlapLowering, SourceInput, check, check_module_entry,
    check_module_program, check_module_program_with_cache, check_with_cache, compile,
    compile_module_program, compile_with_overlap, discover_module_sources, entry_verdict,
    form_module_program_graph, rejection_kinds,
};

use crate::support::{
    PROGRAM_DEADLINE, ProgramChild, append_runtime_objects, clang_link, require_sanitized, sanitized,
    sanitizer,
};

use super::corpus::{
    self, Arrangement, Case, DiagnosticCoordinate, Expectation, FixtureContent, RejectedDiagnostic,
    Verdict,
};
use super::json;

static NEXT_INVOCATION: AtomicU64 = AtomicU64::new(0);

/// One case's corpus verdict together with the toolchain detail behind it.
///
/// The verdict is what the corpus compares; the note is the compiler's own
/// diagnostic text, kept so a failure report says which stop produced the
/// verdict instead of leaving a reader to guess.
struct Reached {
    verdict: Verdict,
    note: Option<String>,
    /// What the rejection's words show, for a case that stopped as a source
    /// rejection.
    text: RejectionText,
}

/// The words of a source rejection as the compiler printed them: the defects
/// of its text and the kind each diagnostic names.
#[derive(Default)]
struct RejectionText {
    defects: Vec<String>,
    kinds: Vec<String>,
}

impl Reached {
    fn of(verdict: Verdict, note: Option<String>) -> Self {
        Self {
            verdict,
            note,
            text: RejectionText::default(),
        }
    }
}

/// The text defects and the kinds of a source rejection's diagnostics; any
/// other stop prints no kind a writer repairs and is not read.
fn rejection_text(failure: &CompilationFailure) -> RejectionText {
    let mut text = RejectionText::default();
    if failure.kind() != CompilationFailureKind::Source {
        return text;
    }
    for diagnostic in failure.diagnostics() {
        text.defects.extend(diagnostic.text_defects());
        if let Some(kind) = diagnostic.kind_name() {
            text.kinds.push(kind.to_owned());
        }
    }
    text
}

/// Drives a module-form case through the ordinary module program path
/// [MOD-1, MOD-2, MOD-9]: its graph is formed, its modules' records are read
/// from its directory, and a source verdict checks every module and admits
/// every named entry, while an executed case builds the entry named `main`.
fn reach_module_program(
    case: &Case,
    root: &Path,
    overlap: OverlapLowering,
) -> Result<Option<whitefoot::LlvmModule>, CompilationFailure> {
    let graph =
        match form_module_program_graph(&root.join("modules.wfg"), CompilerLimits::default()) {
            Ok(graph) => graph,
            Err(ModuleProgramFailure::Compilation(failure)) => return Err(failure),
            Err(ModuleProgramFailure::Discovery(failure)) => panic!("{}: {failure}", case.id),
        };
    let sources = discover_module_sources(root, &graph)
        .unwrap_or_else(|failure| panic!("{}: {failure}", case.id));
    let inputs: Vec<_> = sources
        .iter()
        .map(|source| {
            SourceInput::new(&source.logical_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect();
    match &case.expect {
        Expectation::Accept | Expectation::Reject(_) | Expectation::RejectDiagnostics(_) => {
            check_module_program(&graph, &inputs, CompilerLimits::default())?;
            for entry in graph.entries() {
                check_module_entry(
                    &graph,
                    &inputs,
                    ModuleEntry::Named(entry.name()),
                    CompilerLimits::default(),
                )?;
            }
            Ok(None)
        }
        Expectation::Run(_) | Expectation::Unsupported => compile_module_program(
            &graph,
            &inputs,
            ModuleEntry::Named("main"),
            CompilerLimits::default(),
            overlap,
        )
        .map(Some),
    }
}

/// Checks the case, or compiles it with `overlap` when it needs the complete
/// toolchain.
fn build(
    case: &Case,
    overlap: OverlapLowering,
) -> Result<Option<whitefoot::LlvmModule>, CompilationFailure> {
    if let Some(root) = case.module_root() {
        return reach_module_program(case, &root, overlap);
    }
    let source = case.source();
    let path = case.logical_path();
    let inputs = [SourceInput::new(&path, &source)];
    match &case.expect {
        Expectation::Accept | Expectation::Reject(_) | Expectation::RejectDiagnostics(_) => {
            check(&inputs, CompilerLimits::default()).map(|()| None)
        }
        Expectation::Run(_) | Expectation::Unsupported => {
            compile_with_overlap(&inputs, CompilerLimits::default(), overlap).map(Some)
        }
    }
}

/// Drives one case to its corpus verdict through the ordinary compiler path.
fn reach(case: &Case) -> Reached {
    // `accept` and `reject` are source-language verdicts. [STOR-6] begins only
    // after their complete semantic boundary, so target qualification cannot
    // change either one. A runtime or unsupported expectation still needs the
    // complete toolchain: the former executes its module, while the latter may
    // name a capability first encountered during lowering.
    let module = match build(case, OverlapLowering::Off) {
        Ok(module) => module,
        Err(failure) => {
            let note = Some(failure.to_string());
            let verdict = failure_verdict(&failure);
            let text = rejection_text(&failure);
            return Reached {
                verdict,
                note,
                text,
            };
        }
    };
    if !case.expect.needs_execution() {
        return Reached::of(Verdict::Accept, None);
    }
    let module = module.expect("a run expectation uses the complete compiler path");
    let verdict = execute(&sanitized(module), case.arrange.as_ref());
    // A sanitized run also builds the case with the `--par` lowering, which
    // hands work the compiler proved independent to worker threads, so the
    // sanitizers see the same program run in parallel; both builds must reach
    // one verdict (compiler/sanitized-builds).
    if sanitizer().is_some() && matches!(verdict, Verdict::Run(_)) {
        let parallel = match build(case, OverlapLowering::OnWithCallGrain) {
            Ok(Some(module)) => execute(&sanitized(module), case.arrange.as_ref()),
            Ok(None) => unreachable!("a run expectation uses the complete compiler path"),
            Err(failure) => Verdict::Stopped(format!("the --par build failed: {failure}")),
        };
        if parallel != verdict {
            return Reached::of(
                Verdict::Stopped(format!(
                    "the --par build reached {parallel:?}, the ordinary build {verdict:?}"
                )),
                None,
            );
        }
    }
    Reached::of(verdict, None)
}

/// Links and runs one emitted module under the case's own arrangement.
fn execute(module: &str, arrange: Option<&Arrangement>) -> Verdict {
    if let Err(failure) = whitefoot::require_executable_runner(module) {
        return Verdict::Stopped(failure);
    }
    let default = Arrangement::default();
    let arrange = arrange.unwrap_or(&default);
    let directory = invocation_directory();
    let executable = link(module, &directory);
    // Fixtures are made in listed order; a link's target need not exist.
    for fixture in &arrange.files {
        let path = directory.join(Path::new(std::ffi::OsStr::from_bytes(&fixture.path)));
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("fixture parent directory");
        }
        match &fixture.content {
            FixtureContent::File(bytes) => {
                std::fs::write(&path, bytes.resolve(&directory)).expect("write fixture file");
            }
            FixtureContent::Directory => {
                std::fs::create_dir_all(&path).expect("create fixture directory");
            }
            FixtureContent::Link(target) => {
                std::os::unix::fs::symlink(std::ffi::OsStr::from_bytes(target), &path)
                    .expect("create fixture link");
            }
        }
    }

    let mut command = Command::new(&executable);
    command.current_dir(&directory);
    // `arrange.argv` is the complete native vector, so position 0 is the
    // invoked name and the rest are the arguments after it. An absent `argv`
    // leaves the invocation's own default vector, which is exactly the one
    // element the link step produced.
    if let Some(argv) = &arrange.argv {
        let argv: Vec<Vec<u8>> = argv.iter().map(|bytes| bytes.resolve(&directory)).collect();
        let (invoked, rest) = argv.split_first().expect("argv is nonempty");
        command.arg0(std::ffi::OsStr::from_bytes(invoked));
        command.args(rest.iter().map(|bytes| std::ffi::OsStr::from_bytes(bytes)));
    }
    // Absent means an empty standard input, not an inherited one: a case
    // never reads the harness's own input.
    match &arrange.stdin {
        Some(_) => command.stdin(Stdio::piped()),
        None => command.stdin(Stdio::null()),
    };
    let mut sinks: BTreeMap<&str, std::fs::File> = BTreeMap::new();
    for (stream, label) in &arrange.redirect {
        let file = match sinks.get(label.as_str()) {
            // Two streams naming one sink are one destination sharing one
            // open file description, which is what makes cross-owner call
            // order observable in the combined bytes. Ordinary EFF-2/PAR-1
            // paths over the shared factory preserve that call order.
            Some(open) => open.try_clone().expect("duplicate the shared sink"),
            None => {
                let file = std::fs::File::create(directory.join(label)).expect("create the sink");
                sinks.insert(
                    label.as_str(),
                    file.try_clone().expect("retain the shared sink"),
                );
                file
            }
        };
        match stream.as_str() {
            "stdout" => command.stdout(Stdio::from(file)),
            "stderr" => command.stderr(Stdio::from(file)),
            other => panic!("unknown redirect stream {other}"),
        };
    }
    // An unredirected stream is its own separate sink. Capturing it keeps two
    // separate destinations without publishing a case's bytes into the gate's
    // own output.
    if !arrange.redirect.contains_key("stdout") {
        command.stdout(Stdio::piped());
    }
    if !arrange.redirect.contains_key("stderr") {
        command.stderr(Stdio::piped());
    }

    // An owned process: its own group, both captured outputs drained, and the
    // test deadline, so a case whose program never finishes fails as a stop
    // rather than holding the corpus walk.
    let mut child = ProgramChild::spawn(&mut command).expect("run conformance case executable");
    if let Some(bytes) = &arrange.stdin {
        child
            .take_stdin()
            .expect("standard input was piped")
            .write_all(bytes)
            .expect("supply the case's standard input");
    }
    let finished = child.wait_with_output();
    std::fs::remove_dir_all(&directory).expect("remove conformance invocation directory");
    let status = match finished {
        Ok(output) => output.status,
        Err(error) if error.kind() == std::io::ErrorKind::TimedOut => {
            return Verdict::Stopped(format!(
                "the program ran past the {PROGRAM_DEADLINE:?} test deadline"
            ));
        }
        Err(error) => panic!("wait for conformance case executable: {error}"),
    };

    status.code().map_or_else(
        || Verdict::Stopped("program terminated without an exit status".to_owned()),
        Verdict::Run,
    )
}

/// The part of the manifest this process walks: every case by default, or
/// with `WHITEFOOT_CONFORMANCE_SHARD=INDEX/COUNT` every COUNT-th case from
/// the INDEX-th, counting from 1, so that COUNT processes together walk each
/// case once. The sanitizer workflow splits its slow walk this way
/// (compiler/sanitized-builds).
fn shard() -> (usize, usize) {
    let Ok(selection) = std::env::var("WHITEFOOT_CONFORMANCE_SHARD") else {
        return (0, 1);
    };
    let parsed = selection
        .split_once('/')
        .and_then(|(index, count)| Some((index.parse().ok()?, count.parse().ok()?)))
        .filter(|&(index, count): &(usize, usize)| (1..=count).contains(&index));
    let (index, count) = parsed.unwrap_or_else(|| {
        panic!("WHITEFOOT_CONFORMANCE_SHARD names INDEX/COUNT with 1 <= INDEX <= COUNT, not {selection:?}")
    });
    (index - 1, count)
}

/// The cases this process walks when a caller names them:
/// `WHITEFOOT_CONFORMANCE_CASES` holds case ids apart by white space, and
/// only the cases with one of them are walked, in manifest order. The fast
/// workflow of the wf-agents engine names one case as `conformance/<id>` this
/// way (.github/workflows/fast.yml). Unset, every case is walked.
fn named_cases() -> Option<Vec<String>> {
    let names = std::env::var("WHITEFOOT_CONFORMANCE_CASES").ok()?;
    Some(names.split_whitespace().map(str::to_owned).collect())
}

fn invocation_directory() -> PathBuf {
    let sequence = NEXT_INVOCATION.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-conformance-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("unique conformance invocation directory");
    directory
}

fn link(module: &str, directory: &Path) -> PathBuf {
    let assembly = directory.join("case.ll");
    let executable = directory.join("case");
    require_sanitized(module);
    std::fs::write(&assembly, module).expect("write the case's emitted module");
    let mut command = clang_link();
    command.arg("-x").arg("ir").arg(&assembly);
    command.arg("-pthread");
    let needs_heap = whitefoot::module_requires_heap_runtime(module);
    let (_sources, objects) =
        append_runtime_objects(&mut command, directory, None, None, needs_heap);
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let linked = command
        .args(HOST_OPTIMIZATION_ARGUMENTS)
        // One link recipe: a case that reaches a libm entry point links here
        // exactly as it links under the shipped driver.
        .args(HOST_LINK_LIBRARIES)
        .arg("-o")
        .arg(&executable)
        .output()
        .expect("invoke host clang");
    assert!(
        linked.status.success(),
        "clang rejected the emitted module:\n{}\n{module}",
        String::from_utf8_lossy(&linked.stderr)
    );
    for object in objects {
        std::fs::remove_file(object).expect("remove materialized native library object");
    }
    std::fs::remove_file(&assembly).expect("remove the case's emitted module");
    executable
}

#[test]
fn executable_case_without_a_runner_stops_before_linking() {
    let source = b"fn main() -> result: u8 pure {\n  return 7_u8;\n}\n";
    let module = compile(
        &[SourceInput::new("entry.wf", source)],
        CompilerLimits::default(),
    )
    .expect("a u8 entry is valid library source");
    let Verdict::Stopped(failure) = execute(&module, None) else {
        panic!("a library has no executable case runner");
    };
    assert_eq!(
        failure,
        whitefoot::require_executable_runner(&module).expect_err("no executable runner")
    );
    assert!(failure.contains("repair: select a function"), "{failure}");
}

#[test]
fn executable_cases_with_unit_and_exit_status_keep_running() {
    for (source, expected) in [
        (&b"fn main() -> result: unit pure {\n  return unit;\n}\n"[..], 0),
        (
            &b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 7_u8);\n}\n"[..],
            7,
        ),
    ] {
        let module = compile(
            &[SourceInput::new("entry.wf", source)],
            CompilerLimits::default(),
        )
        .expect("the executable entry checks");
        assert_eq!(execute(&sanitized(module), None), Verdict::Run(expected));
    }
}

/// One case's outcome, named as `runner.py` names it.
///
/// x1 retires the readiness axis with the manifest statuses that carried it:
/// `Xfail`, `Xpass` and `Skip` are gone because `pending` and `xfail` are no
/// longer manifest values, so a case either reaches its declared verdict or
/// fails.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Outcome {
    Pass,
    Fail,
}

fn outcome(case: &Case, reached: &Verdict) -> Outcome {
    // A case that stops as unsupported without declaring it is a toolchain gap
    // reported in the wrong place: the corpus has no status for a gap, so it
    // is an ordinary failure.
    if matches!(reached, Verdict::Unsupported(_)) && case.expect != Expectation::Unsupported {
        return Outcome::Fail;
    }
    if case.expect.matched_by(reached) && case.matches_span(reached) {
        Outcome::Pass
    } else {
        Outcome::Fail
    }
}

#[test]
fn the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path() {
    let cases = corpus::load();
    assert!(
        !cases.is_empty(),
        "the conformance manifest declared no case"
    );
    let mut tally: BTreeMap<Outcome, usize> = BTreeMap::new();
    let mut reports = Vec::new();
    // The words of every source rejection the corpus reaches, read from the
    // compile that gave the verdict: none holds a `?` for a value or marks
    // as source a stretch the lexer does not read, and each kind a record
    // prints is one the compiler lists.
    let listed = rejection_kinds();
    let mut text_defects = Vec::new();
    let mut unlisted = BTreeSet::new();
    // Where cases are named, each one's verdict is also printed as libtest
    // prints a test's, under the name `conformance/<id>`, after a line that
    // says it started; .github/junit.py reads these lines as one test each.
    let named = named_cases();
    if let Some(named) = &named {
        for id in named {
            if !cases.iter().any(|case| &case.id == id) {
                println!("case conformance/{id}: no case of the manifest has this id");
            }
        }
    }
    let (shard, shards) = shard();
    let walked = cases
        .iter()
        .filter(|case| named.as_ref().is_none_or(|named| named.contains(&case.id)));
    for case in walked.skip(shard).step_by(shards) {
        if named.is_some() {
            println!("case conformance/{} started", case.id);
        }
        let reached = reach(case);
        text_defects.extend(
            reached
                .text
                .defects
                .iter()
                .map(|defect| format!("  {}: {defect}", case.id)),
        );
        unlisted.extend(
            reached
                .text
                .kinds
                .iter()
                .filter(|kind| !listed.contains(&kind.as_str()))
                .cloned(),
        );
        let outcome = outcome(case, &reached.verdict);
        *tally.entry(outcome).or_default() += 1;
        if outcome == Outcome::Fail {
            let note = reached
                .note
                .or_else(|| case.reason.clone())
                .unwrap_or_default();
            let report = format!(
                "  {outcome:?} {} want {:?} reached {:?}  {note}",
                case.id, case.expect, reached.verdict
            );
            if named.is_some() {
                for line in report.lines() {
                    println!("case conformance/{} said {line}", case.id);
                }
            }
            reports.push(report);
        }
        if named.is_some() {
            let word = if outcome == Outcome::Pass {
                "ok"
            } else {
                "FAILED"
            };
            println!("test conformance/{} ... {word}", case.id);
        }
    }
    let summary = tally
        .iter()
        .map(|(outcome, count)| format!("{outcome:?}={count}"))
        .collect::<Vec<_>>()
        .join("  ");
    for report in &reports {
        println!("{report}");
    }
    println!("conformance adapter: {summary}");
    let failed = tally.get(&Outcome::Fail).copied().unwrap_or_default();
    assert_eq!(failed, 0, "conformance adapter: {summary}");
    assert!(
        text_defects.is_empty(),
        "{} rejection texts are unsound:\n{}",
        text_defects.len(),
        text_defects.join("\n")
    );
    assert!(
        unlisted.is_empty(),
        "rejections print kinds the compiler does not list: {unlisted:?}"
    );
}

/// One failure's corpus verdict, as `reach` reduces it: every reported
/// diagnostic with its rule and source coordinate. Module verdicts retained
/// as text cannot supply byte spans; the manifest therefore limits span
/// assertions to single-source cases, including caches.
fn failure_verdict(failure: &CompilationFailure) -> Verdict {
    match failure.kind() {
        CompilationFailureKind::Source => {
            Verdict::Reject(failure.diagnostics().map(rejected_diagnostic).collect())
        }
        CompilationFailureKind::Unsupported => Verdict::Unsupported(failure.to_string()),
        _ => Verdict::Stopped(failure.to_string()),
    }
}

/// Retains the diagnostic's structured coordinate and expected-terminal labels.
/// JSON is the public structured presentation boundary; parsing it checks the
/// payload the writer receives rather than rebuilding grammar expectations.
fn rejected_diagnostic(failure: &CompilationFailure) -> RejectedDiagnostic {
    let rendered = failure.render_diagnostic(DiagnosticFormat::Json);
    let value = json::parse(&rendered).expect("compiler diagnostic is structured JSON");
    let expected = value
        .get("detail")
        .and_then(|detail| detail.get("expected"))
        .and_then(json::Value::array)
        .map(|terminals| {
            terminals
                .iter()
                .map(|terminal| {
                    terminal
                        .string()
                        .expect("expected terminal label")
                        .to_owned()
                })
                .collect()
        });
    let coordinate = failure
        .source_coordinate()
        .map(|coordinate| DiagnosticCoordinate {
            source_ordinal: u64::from(coordinate.source().ordinal()),
            byte_start: coordinate.start().value(),
            byte_end: coordinate.end().value(),
        });
    RejectedDiagnostic {
        rule: failure.rule_id().map(ToOwned::to_owned),
        coordinate,
        expected,
    }
}

/// [MOD-8] one case's source verdict reached with proof receipts from
/// `cache`: a one-record case through the cached check, a module-form case
/// through the cached program check, which admits syntax across every module
/// before judging module verdicts, and then each named entry's composition.
fn reach_with_receipts(case: &Case, cache: &BuildCache) -> Verdict {
    let limits = CompilerLimits::default();
    let Some(root) = case.module_root() else {
        let source = case.source();
        let path = case.logical_path();
        return match check_with_cache(&[SourceInput::new(&path, &source)], limits, cache) {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(&failure),
        };
    };
    let graph = match form_module_program_graph(&root.join("modules.wfg"), limits) {
        Ok(graph) => graph,
        Err(ModuleProgramFailure::Compilation(failure)) => return failure_verdict(&failure),
        Err(ModuleProgramFailure::Discovery(failure)) => panic!("{}: {failure}", case.id),
    };
    let sources = discover_module_sources(&root, &graph)
        .unwrap_or_else(|failure| panic!("{}: {failure}", case.id));
    let inputs: Vec<_> = sources
        .iter()
        .map(|source| {
            SourceInput::new(&source.logical_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect();
    if let Err(failure) = check_module_program_with_cache(&graph, &inputs, limits, cache) {
        return failure_verdict(&failure);
    }
    let mut verdicts = Vec::new();
    for entry in graph.entries() {
        match entry_verdict(
            &graph,
            &inputs,
            ModuleEntry::Named(entry.name()),
            limits,
            Some(cache),
            &[],
        ) {
            Ok(verdict) => verdicts.push(verdict),
            Err(failure) => return failure_verdict(&failure),
        }
    }
    verdicts
        .iter()
        .find_map(|verdict| match verdict.outcome() {
            CheckOutcome::Rejected { diagnostics, .. } => Some(Verdict::Reject(
                diagnostics
                    .iter()
                    .map(|diagnostic| RejectedDiagnostic {
                        rule: Some(diagnostic.rule().to_owned()),
                        coordinate: diagnostic.source_coordinate().map(|coordinate| {
                            DiagnosticCoordinate {
                                source_ordinal: u64::from(coordinate.source().ordinal()),
                                byte_start: coordinate.start().value(),
                                byte_end: coordinate.end().value(),
                            }
                        }),
                        expected: diagnostic.expected().map(<[String]>::to_vec),
                    })
                    .collect(),
            )),
            CheckOutcome::Accepted { .. } => None,
        })
        .unwrap_or(Verdict::Accept)
}

/// [MOD-8] proof receipts change the work a check does and never its
/// verdict. The whole corpus is checked through one receipt cache, in
/// reverse manifest order and then in manifest order, so every case is
/// checked both after and before the receipts its neighbours record: a key
/// that missed an input a case's analysis reads would carry a neighbour's
/// acceptance into it. Every source verdict must be the declared one; a run
/// case must be accepted, since executing it reads no receipt, and an
/// unsupported case, whose capability gap may lie past checking, is left to
/// the ordinary run.
#[test]
fn a_shared_proof_receipt_cache_reaches_every_declared_source_verdict() {
    let cases = corpus::load();
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-conformance-receipts-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    let cache = BuildCache::open(&directory, [0x5a; 32]).expect("the receipt cache opens");
    let mut reports = Vec::new();
    let mut checked = 0_usize;
    for case in cases.iter().rev().chain(cases.iter()) {
        let expected = match &case.expect {
            Expectation::Accept | Expectation::Run(_) => Expectation::Accept,
            Expectation::Reject(rule) => Expectation::Reject(rule.clone()),
            Expectation::RejectDiagnostics(diagnostics) => {
                Expectation::RejectDiagnostics(diagnostics.clone())
            }
            Expectation::Unsupported => continue,
        };
        checked += 1;
        let reached = reach_with_receipts(case, &cache);
        if !expected.matched_by(&reached) || !case.matches_span(&reached) {
            reports.push(format!(
                "  {} want {expected:?} reached {reached:?}",
                case.id
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&directory);
    let (reused, recorded) = cache.receipt_counts();
    for report in &reports {
        println!("{report}");
    }
    println!("proof receipts: {checked} checks, {reused} analyses reused, {recorded} recorded");
    assert!(
        reports.is_empty(),
        "{} of {checked} checks through shared proof receipts missed their declared verdict",
        reports.len()
    );
    assert!(reused > 0 && recorded > 0, "the corpus exercised reuse");
}

/// E1 (`research/investigations/derivation-ceiling`): every case's source
/// verdict through the ordinary check path, with the shadow derivation's
/// counters on. A case whose verdict changes fails the test, so the shadow
/// is shown to change no verdict. `step` takes every step-th case, for a
/// sample. The summary is written to the process's standard error directly,
/// past the test harness's capture, so the job log holds it.
static E1_SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn e1_collect(step: usize, programs: bool) {
    // The counter file and the label are process-wide: E1 tests run one at
    // a time.
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let scratch = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("e1-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("E1 scratch directory");
    let rows = scratch.join("rows.tsv");
    std::fs::write(&rows, format!("{}\n", whitefoot::e1::HEADER)).expect("E1 header");
    whitefoot::e1::open(&rows);
    let started = std::time::Instant::now();
    let cases = corpus::load();
    let mut failures = Vec::new();
    let mut checked = 0;
    for case in cases.iter().step_by(step) {
        whitefoot::e1::label(&case.id);
        let reached = match e1_check(case) {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(&failure),
        };
        let pass = match &case.expect {
            Expectation::Run(_) => reached == Verdict::Accept,
            Expectation::Unsupported => true,
            _ => outcome(case, &reached) == Outcome::Pass,
        };
        if !pass {
            failures.push(format!("{} want {:?} reached {reached:?}", case.id, case.expect));
        }
        checked += 1;
    }
    let corpus_seconds = started.elapsed().as_secs_f64();
    let mut program_report = String::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut probes: Vec<PathBuf> =
        std::fs::read_dir(root.join("research/investigations/derivation-ceiling/probes"))
            .expect("probes")
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .filter(|path| path.extension().is_some_and(|extension| extension == "wf"))
            .collect();
    probes.sort();
    for file in probes {
        let name = file.file_name().unwrap().to_string_lossy().into_owned();
        whitefoot::e1::label(&format!("probe:{name}"));
        let bytes = std::fs::read(&file).expect("probe source");
        let verdict = check(&[SourceInput::new(&name, &bytes)], CompilerLimits::default());
        let shown = match &verdict {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => {
                let text = format!("rejected {failure}").replace('\n', " ");
                text.chars().take(90).collect()
            }
        };
        program_report.push_str(&format!("probe {name} {shown}\n"));
    }
    // Programs are listed only when rejected; the report must stay within
    // the 64 KiB the engine keeps of a failure.
    let mut accepted_programs = 0;
    if programs {
        // Each program as its own tests compile it: a single file, except
        // the raw_deflate drivers, which compile with the three library
        // files (compiler/tests/programs/raw_deflate*.rs).
        let programs_root = root.join("tests/programs");
        let library = ["raw_deflate.wf", "raw_deflate_dynamic.wf", "raw_deflate_dynamic_decode.wf"];
        // Container programs their tests compile with a companion file
        // (compiler/tests/programs/containers.rs).
        let companions = [
            ("containers/slab-program.wf", "containers/slab-membership-program.wf"),
            ("containers/indexed-membership-program.wf", "containers/indexed-store.wf"),
        ];
        let mut files: Vec<String> = Vec::new();
        for directory in ["", "compute", "containers", "parallel", "windows"] {
            let mut found: Vec<String> = std::fs::read_dir(programs_root.join(directory))
                .expect("tests/programs")
                .filter_map(|entry| entry.ok().map(|entry| entry.path()))
                .filter(|path| path.extension().is_some_and(|extension| extension == "wf"))
                .map(|path| {
                    let name = path.file_name().unwrap().to_string_lossy().into_owned();
                    if directory.is_empty() { name } else { format!("{directory}/{name}") }
                })
                .filter(|name| !library.contains(&name.as_str()))
                .filter(|name| !companions.iter().any(|(_, companion)| companion == name))
                .collect();
            found.sort();
            files.extend(found);
        }
        for name in files {
            whitefoot::e1::label(&format!("program:{name}"));
            let mut group: Vec<String> = Vec::new();
            if name.starts_with("raw_deflate_") && !name.contains('/') {
                group.extend(library.iter().map(|&file| file.to_owned()));
            }
            for (driver, companion) in companions {
                if name == driver {
                    group.push(companion.to_owned());
                }
            }
            group.push(name.clone());
            let sources: Vec<(String, Vec<u8>)> = group
                .iter()
                .map(|file| {
                    (file.clone(), std::fs::read(programs_root.join(file)).expect("program source"))
                })
                .collect();
            let inputs: Vec<_> = sources
                .iter()
                .map(|(file, bytes)| SourceInput::new(file, bytes))
                .collect();
            let verdict = check(&inputs, CompilerLimits::default());
            let shown = match &verdict {
                Ok(()) => "accepted".to_owned(),
                Err(failure) => {
                    let text = format!("rejected {failure}").replace('\n', " ");
                    text.chars().take(200).collect()
                }
            };
            if verdict.is_ok() {
                accepted_programs += 1;
            } else {
                program_report.push_str(&format!("program {name} {shown}\n"));
            }
        }
        program_report.push_str(&format!("programs accepted {accepted_programs}\n"));
        program_report.push_str(&format!("app firn {}\n", e1_firn()));
    }
    let total_seconds = started.elapsed().as_secs_f64();
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../research/investigations/derivation-ceiling/e1_analyze.py");
    // The analysis must refuse a file missing one record row.
    let text = std::fs::read_to_string(&rows).expect("E1 rows");
    let mut dropped_one = false;
    let kept: String = text
        .lines()
        .filter(|line| {
            let record = line.split('\t').nth(5).unwrap_or_default();
            if !dropped_one && record.parse::<usize>().is_ok() {
                dropped_one = true;
                return false;
            }
            true
        })
        .map(|line| format!("{line}\n"))
        .collect();
    let dropped = scratch.join("rows-dropped.tsv");
    std::fs::write(&dropped, kept).expect("E1 dropped copy");
    let refusal = Command::new("python3")
        .arg("-B")
        .arg(&script)
        .arg(&dropped)
        .output()
        .expect("run the E1 analysis on the dropped copy");
    let refused = refusal.status.code() == Some(2)
        && String::from_utf8_lossy(&refusal.stdout).contains("record count mismatch");
    let analysis = Command::new("python3")
        .arg("-B")
        .arg(&script)
        .arg(&rows)
        .output()
        .expect("run the E1 analysis");
    let mut report = format!(
        "E1 BEGIN\ndropped-row check refused: {refused} (exit {:?})\ncases {checked} failures {} corpus_seconds {corpus_seconds:.1} total_seconds {total_seconds:.1}\n{}{program_report}{}{}E1 END\n",
        refusal.status.code(),
        failures.len(),
        failures.iter().map(|line| format!("FAIL {line}\n")).collect::<String>(),
        String::from_utf8_lossy(&analysis.stdout),
        String::from_utf8_lossy(&analysis.stderr),
    );
    report.push('\n');
    let mut problems = Vec::new();
    if !failures.is_empty() {
        problems.push(format!("E1 changed {} verdicts", failures.len()));
    }
    if !refused {
        problems.push("the E1 analysis accepted a file missing a record row".to_owned());
    }
    if !analysis.status.success() {
        problems.push("E1 analysis failed".to_owned());
    }
    e1_deliver(&report, &problems);
}

/// E1: hands a report to the engine. The engine reads a run's results from
/// the JUnit file the fast workflow writes, where only a failed test keeps
/// what it printed, and the job log needs a signed-in reader. So a report
/// test always fails, its message the report, and the checks it makes are
/// stated on the message's first line: `problems: none` is a pass.
fn e1_deliver(report: &str, problems: &[String]) -> ! {
    let stated = if problems.is_empty() { "none".to_owned() } else { problems.join("; ") };
    panic!("E1 REPORT problems: {stated}\n{report}");
}

/// E1: `apps/firn` checked as `--graph apps/firn/modules.wfg --entry firn`,
/// under the label `app:firn`; whether it is accepted.
fn e1_firn() -> bool {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let firn = root.join("apps/firn");
    whitefoot::e1::label("app:firn");
    let Ok(graph) =
        form_module_program_graph(&firn.join("modules.wfg"), CompilerLimits::default())
    else {
        panic!("firn's graph must form");
    };
    let sources = discover_module_sources(&firn, &graph)
        .unwrap_or_else(|failure| panic!("firn's records: {failure}"));
    let inputs: Vec<_> = sources
        .iter()
        .map(|source| {
            SourceInput::new(&source.logical_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect();
    check_module_program(&graph, &inputs, CompilerLimits::default())
        .and_then(|()| {
            check_module_entry(&graph, &inputs, ModuleEntry::Named("firn"), CompilerLimits::default())
        })
        .is_ok()
}

/// E1: each record's ordinary answer and route in one configuration's rows,
/// keyed by label, scope, function, record, kind and site, with every
/// occurrence kept (a function judged twice has two).
fn e1_ordinary_answers(
    path: &Path,
    config: &str,
) -> std::collections::BTreeMap<Vec<String>, Vec<(String, String)>> {
    let mut answers: std::collections::BTreeMap<Vec<String>, Vec<(String, String)>> =
        std::collections::BTreeMap::new();
    let text = std::fs::read_to_string(path).expect("E1 rows");
    for line in text.lines().skip(1) {
        let cells: Vec<&str> = line.split('\t').collect();
        if cells.get(1) != Some(&config)
            || matches!(cells.get(7), Some(&"records-total" | &"range-clause"))
        {
            continue;
        }
        let key = [0, 2, 4, 5, 7, 8].iter().map(|&i| cells[i].to_owned()).collect();
        answers.entry(key).or_default().push((cells[9].to_owned(), cells[10].to_owned()));
    }
    for values in answers.values_mut() {
        values.sort();
    }
    answers
}

/// E1: the records whose ordinary answers or routes differ between two runs.
fn e1_answer_differences(
    off: &std::collections::BTreeMap<Vec<String>, Vec<(String, String)>>,
    on: &std::collections::BTreeMap<Vec<String>, Vec<(String, String)>>,
) -> Vec<String> {
    off.keys()
        .chain(on.keys())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .filter(|key| off.get(*key) != on.get(*key))
        .map(|key| format!("{} off={:?} on={:?}", key.join(" "), off.get(key), on.get(key)))
        .collect()
}

/// E1: ordinary entailment's answer and route for every record are the same
/// with the shadow off (today's compiler, rows only) and on (every function
/// walked, S7 intervals captured everywhere), on every 60th conformance case
/// and `apps/firn`.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_onoff() {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let scratch = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("e1-onoff-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("E1 scratch directory");
    let cases = corpus::load();
    let mut runs = Vec::new();
    for (off, name, config) in [(true, "off.tsv", "off"), (false, "on.tsv", "baseline")] {
        let rows = scratch.join(name);
        std::fs::write(&rows, format!("{}\n", whitefoot::e1::HEADER)).expect("E1 header");
        whitefoot::e1::set_off(off);
        whitefoot::e1::open(&rows);
        let mut sampled = 0;
        for case in cases.iter().step_by(60) {
            whitefoot::e1::label(&case.id);
            let _ = e1_check(case);
            sampled += 1;
        }
        let firn = e1_firn();
        runs.push((e1_ordinary_answers(&rows, config), sampled, firn));
    }
    whitefoot::e1::set_off(false);
    let (off, sampled, firn_off) = &runs[0];
    let (on, _, firn_on) = &runs[1];
    // The comparison must see one changed answer.
    let mut changed = off.clone();
    if let Some(values) = changed.values_mut().next() {
        values[0].0 = format!("{}-changed", values[0].0);
    }
    let caught = e1_answer_differences(&changed, off).len();
    let differences = e1_answer_differences(off, on);
    let records: usize = off.values().map(Vec::len).sum();
    let report = format!(
        "E1 ONOFF cases {sampled} firn {firn_off}/{firn_on} records off {records} on {} \
         differences {} changed-copy differences {caught}\n{}",
        on.values().map(Vec::len).sum::<usize>(),
        differences.len(),
        differences.iter().take(20).map(|line| format!("DIFF {line}\n")).collect::<String>(),
    );
    let mut problems = Vec::new();
    if caught != 1 {
        problems.push("the comparison missed a changed answer".to_owned());
    }
    if records == 0 {
        problems.push("the sample wrote no record".to_owned());
    }
    if !(*firn_off && *firn_on) {
        problems.push("firn must be accepted both ways".to_owned());
    }
    if !differences.is_empty() {
        problems.push("the shadow changed ordinary answers".to_owned());
    }
    e1_deliver(&report, &problems);
}

/// The source verdict alone: the check path of `build` for every case.
fn e1_check(case: &Case) -> Result<(), CompilationFailure> {
    if let Some(root) = case.module_root() {
        let graph =
            match form_module_program_graph(&root.join("modules.wfg"), CompilerLimits::default()) {
                Ok(graph) => graph,
                Err(ModuleProgramFailure::Compilation(failure)) => return Err(failure),
                Err(ModuleProgramFailure::Discovery(failure)) => panic!("{}: {failure}", case.id),
            };
        let sources = discover_module_sources(&root, &graph)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.id));
        let inputs: Vec<_> = sources
            .iter()
            .map(|source| {
                SourceInput::new(&source.logical_path, &source.bytes)
                    .in_module(source.module, source.role)
            })
            .collect();
        check_module_program(&graph, &inputs, CompilerLimits::default())?;
        let entries: Vec<String> = match &case.expect {
            Expectation::Run(_) | Expectation::Unsupported => vec!["main".to_owned()],
            _ => graph
                .entries()
                .iter()
                .map(|entry| entry.name().to_owned())
                .collect(),
        };
        for entry in entries {
            check_module_entry(
                &graph,
                &inputs,
                ModuleEntry::Named(&entry),
                CompilerLimits::default(),
            )?;
        }
        return Ok(());
    }
    let source = case.source();
    let path = case.logical_path();
    check(&[SourceInput::new(&path, &source)], CompilerLimits::default())
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_sample() {
    e1_collect(60, true);
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_full() {
    e1_collect(1, true);
}

/// E1: the gate's adapter test itself, every case built and run, with the
/// shadow derivation on in all three configurations. It passing shows the
/// shadow changes no declared verdict.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_adapter() {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let scratch = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("e1-adapter-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("E1 scratch directory");
    let rows = scratch.join("rows.tsv");
    std::fs::write(&rows, format!("{}\n", whitefoot::e1::HEADER)).expect("E1 header");
    whitefoot::e1::open(&rows);
    the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path();
    let written = std::fs::read_to_string(&rows).expect("E1 rows").lines().count();
    let _ = std::io::stderr()
        .write_all(format!("E1 ADAPTER rows written {written}\n").as_bytes());
    assert!(written > 1, "the shadow wrote no row");
}

/// E1 v2: the rows of one counter file as maps from column name to value.
fn e1_rows(path: &Path) -> Vec<BTreeMap<String, String>> {
    let text = std::fs::read_to_string(path).expect("E1 rows");
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().expect("E1 header").split('\t').collect();
    lines
        .map(|line| {
            header
                .iter()
                .zip(line.split('\t'))
                .map(|(name, value)| ((*name).to_owned(), value.to_owned()))
                .collect()
        })
        .collect()
}

/// E1 v2: checks each named source with the shadow on, under its label.
fn e1_check_sources(rows: &Path, sources: &[(String, String)]) -> Vec<(String, String)> {
    whitefoot::e1::open(rows);
    let mut verdicts = Vec::new();
    for (label, text) in sources {
        whitefoot::e1::label(label);
        let file = format!("{}.wf", label.replace(':', "-"));
        let verdict = check(&[SourceInput::new(&file, text.as_bytes())], CompilerLimits::default());
        let shown = match &verdict {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => {
                let text = format!("rejected {failure}").replace('\n', " ");
                text.chars().take(300).collect()
            }
        };
        verdicts.push((label.clone(), shown));
    }
    verdicts
}

fn e1_scratch(name: &str) -> PathBuf {
    let scratch = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("e1-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).expect("E1 scratch directory");
    let rows = scratch.join("rows.tsv");
    std::fs::write(&rows, format!("{}\n", whitefoot::e1::HEADER)).expect("E1 header");
    rows
}

/// E1 v2: every probe of `probes/`, with each record's ordinary, baseline,
/// chosen and reference answers and the chosen rule's work, and each join's
/// bounds, printed to the job log.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_probes() {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let rows = e1_scratch("probes");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files: Vec<PathBuf> =
        std::fs::read_dir(root.join("research/investigations/derivation-ceiling/probes"))
            .expect("probes")
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .filter(|path| path.extension().is_some_and(|extension| extension == "wf"))
            .collect();
    files.sort();
    let sources: Vec<(String, String)> = files
        .iter()
        .map(|file| {
            (
                format!("probe:{}", file.file_stem().unwrap().to_string_lossy()),
                std::fs::read_to_string(file).expect("probe source"),
            )
        })
        .collect();
    let verdicts = e1_check_sources(&rows, &sources);
    let mut report = String::from("E1 PROBES BEGIN\n");
    for (label, verdict) in &verdicts {
        let verdict: String = verdict.chars().take(100).collect();
        report.push_str(&format!("{label} ordinary-check {verdict}\n"));
    }
    // One line per record of the chosen configuration, with the baseline's
    // answer beside it; joins of the chosen walk only.
    let all = e1_rows(&rows);
    let key = |row: &BTreeMap<String, String>| {
        (row["label"].clone(), row["record"].clone(), row["kind"].clone())
    };
    let baseline: BTreeMap<_, _> = all
        .iter()
        .filter(|row| row["config"] == "baseline")
        .map(|row| (key(row), row["shadow"].clone()))
        .collect();
    let mut undecided_conditions = 0;
    report.push_str("label record kind | ordinary baseline chosen reference | probes root/below decided | splits choice/read/excl/diseq | theory_terms open/near joins | judge_us | notes\n");
    for row in &all {
        if row["config"] != "chosen" || row["kind"] == "records-total" {
            continue;
        }
        let label = row["label"].trim_start_matches("probe:");
        if row["kind"] == "join" {
            if row["function"] == "probe" {
                report.push_str(&format!("{label} join {} {}\n", row["record"], row["site"]));
            }
            continue;
        }
        if row["function"] != "probe" {
            continue;
        }
        // A condition no configuration decides says nothing; it is counted.
        if row["kind"] == "condition"
            && row["ordinary"] == "undecided"
            && row["shadow"] == "undecided"
            && row["reference"] == "undecided"
            && baseline.get(&key(row)).is_some_and(|answer| answer == "undecided")
        {
            undecided_conditions += 1;
            continue;
        }
        report.push_str(&format!(
            "{label} {} {} | {} {} {} {} | {}/{} {} | {}/{}/{}/{} | {} {}/{} | {} | {}\n",
            row["record"], row["kind"], row["ordinary"],
            baseline.get(&key(row)).map_or("-", String::as_str), row["shadow"],
            row["reference"], row["probes_root"], row["probes_below"], row["decided"],
            row["split_choice"], row["split_read"], row["split_excl"], row["split_diseq"],
            row["theory_terms"], row["open_joins"], row["near_joins"],
            row["judge_ns"].parse::<u128>().unwrap_or(0) / 1000, row["notes"],
        ));
    }
    report.push_str(&format!("conditions undecided by every configuration: {undecided_conditions}\n"));
    report.push_str("E1 PROBES END\n");
    let problems =
        if verdicts.is_empty() { vec!["no probe was found".to_owned()] } else { Vec::new() };
    e1_deliver(&report, &problems);
}

/// E1 v2: the chain families of criterion (3) at k, as Whitefoot sources.
fn e1_chain(family: &str, k: usize) -> String {
    let mut text = String::from(
        "fn at_most(value: u64, limit: u64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  return unit;\n}\n\n\
         fn at_least(value: u64, limit: u64) -> result: unit pure contract {\n  requires value >= limit;\n} {\n  return unit;\n}\n\n\
         fn below(value: u64, limit: u64) -> result: unit pure contract {\n  requires value < limit;\n} {\n  return unit;\n}\n\n\
         fn coin(seed: u64) -> result: Bool pure {\n  return True();\n}\n\n",
    );
    match family {
        "chainsym" => {
            text.push_str("fn probe(x0: u64, n: u64) -> result: unit pure contract {\n  requires x0 <= n;\n  requires n <= 1000_u64;\n} {\n  let x = x0;\n");
            for i in 1..=k {
                text.push_str(&format!("  if coin(seed: {i}_u64) {{\n    set x = x + 1_u64;\n  }}\n"));
            }
            text.push_str(&format!("  let bound = n + {k}_u64;\n  at_most(value: x, limit: bound);\n"));
        }
        "flagchain" => {
            text.push_str("fn probe(y: u64) -> result: unit pure {\n  let ok1 = if y >= 5_u64 {\n    give 1_u64;\n  } else {\n    give 0_u64;\n  }\n");
            for j in 2..=k {
                text.push_str(&format!(
                    "  let ok{j} = if ok{} >= 1_u64 {{\n    give 1_u64;\n  }} else {{\n    give 0_u64;\n  }}\n",
                    j - 1
                ));
            }
            text.push_str(&format!("  if ok{k} >= 1_u64 {{\n    at_least(value: y, limit: 5_u64);\n  }}\n"));
        }
        "guarded" => {
            text.push_str("fn probe(i0: u64, n: u64) -> result: unit pure contract {\n  requires i0 < n;\n} {\n  let i = i0;\n");
            for j in 1..=k {
                text.push_str(&format!(
                    "  let next{j} = i + 1_u64;\n  if next{j} < n {{\n    set i = next{j};\n  }}\n"
                ));
            }
            text.push_str("  below(value: i, limit: n);\n");
        }
        other => panic!("no chain family {other}"),
    }
    text.push_str("  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n");
    text
}

/// E1 v2 criterion (3): one chain family at k = 8, 16, ... 512, with the
/// chosen rule's probes, theory-step input and time summed over the
/// function's records, its walk time, and the last record's answer. Each size
/// is checked on its own thread: a size with no answer within four minutes,
/// or one that took more than 40 s, ends the family, so that the report
/// reaches the engine within the fast workflow's time.
fn e1_chain_family(family: &'static str, first: usize, deadline_seconds: u64) {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut report = String::from(
        "E1 CHAINS BEGIN\nfamily\tk\tcheck_s\trecords\tchosen_proved\tprobes\ttheory_calls\ttheory_lits\ttheory_terms\tjudge_ns\twalk_ns\tjoin_ns\tbounds\tlast_kind\tlast_chosen\n",
    );
    whitefoot::e1::set_chosen_only(true);
    let mut k = first;
    while k <= 512 {
        let rows = e1_scratch(&format!("chain-{family}-{k}"));
        let label = format!("chain:{family}-k{k}");
        let source = e1_chain(family, k);
        let (sender, receiver) = std::sync::mpsc::channel();
        let (thread_rows, thread_label) = (rows.clone(), label.clone());
        let started = std::time::Instant::now();
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let verdicts = e1_check_sources(&thread_rows, &[(thread_label, source)]);
                let _ = sender.send(verdicts);
            })
            .expect("E1 chain thread");
        let Ok(verdicts) = receiver.recv_timeout(std::time::Duration::from_secs(deadline_seconds))
        else {
            report.push_str(&format!(
                "# {label}: no answer within {deadline_seconds} s; the family stops\n"
            ));
            break;
        };
        let seconds = started.elapsed().as_secs_f64();
        let all = e1_rows(&rows);
        let chosen: Vec<_> = all
            .iter()
            .filter(|row| {
                row["config"] == "chosen"
                    && row["function"] == "probe"
                    && row["kind"] != "records-total"
            })
            .collect();
        let records: Vec<_> = chosen.iter().filter(|row| row["kind"] != "join").collect();
        let sum = |name: &str| -> u128 {
            records.iter().map(|row| row[name].parse::<u128>().unwrap_or(0)).sum()
        };
        let joins: Vec<_> = chosen.iter().filter(|row| row["kind"] == "join").collect();
        let join_field = |row: &BTreeMap<String, String>, name: &str| -> u128 {
            row["site"]
                .split(';')
                .find_map(|pair| pair.strip_prefix(&format!("{name}=")))
                .and_then(|value| value.parse().ok())
                .unwrap_or(0)
        };
        let last = records
            .iter()
            .filter(|row| row["kind"] != "condition")
            .max_by_key(|row| row["record"].parse::<usize>().unwrap_or(0));
        report.push_str(&format!(
            "{family}\t{k}\t{seconds:.2}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            records.len(),
            records
                .iter()
                .filter(|row| matches!(row["shadow"].as_str(), "proved" | "undecided"))
                .count(),
            sum("probes_root") + sum("probes_below"),
            sum("theory_calls"),
            sum("theory_lits"),
            sum("theory_terms"),
            sum("judge_ns"),
            records.first().map_or("0", |row| row["walk_ns"].as_str()),
            joins.iter().map(|row| join_field(row, "ns")).sum::<u128>(),
            joins.iter().map(|row| join_field(row, "bounds")).sum::<u128>(),
            last.map_or("-", |row| row["kind"].as_str()),
            last.map_or("-", |row| row["shadow"].as_str()),
        ));
        let verdict: String = verdicts[0].1.chars().take(100).collect();
        report.push_str(&format!("# {label} {verdict}\n"));
        // A long test measures its one size.
        if first > 8 {
            break;
        }
        if seconds > 40.0 && k < 512 {
            report.push_str(&format!("# {family}: stopped after k = {k}, {seconds:.1} s\n"));
            break;
        }
        k *= 2;
    }
    whitefoot::e1::set_chosen_only(false);
    report.push_str("E1 CHAINS END\n");
    e1_deliver(&report, &[]);
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_chainsym() {
    e1_chain_family("chainsym", 8, 240);
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_flagchain() {
    e1_chain_family("flagchain", 8, 240);
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_guarded() {
    e1_chain_family("guarded", 8, 240);
}

/// The guarded chain at k = 128, whose check takes minutes.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_guarded_long() {
    e1_chain_family("guarded", 128, 660);
}

/// Exploratory: the guarded chain with the rules fired before the probes.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_guarded_rules_first() {
    whitefoot::e1::set_rules_first(true);
    let outcome = std::panic::catch_unwind(|| e1_chain_family("guarded", 8, 240));
    whitefoot::e1::set_rules_first(false);
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}

/// Exploratory: the guarded and flag chains with the newest choice probed
/// first.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_guarded_newest_first() {
    whitefoot::e1::set_newest_first(true);
    let outcome = std::panic::catch_unwind(|| e1_chain_family("guarded", 8, 240));
    whitefoot::e1::set_newest_first(false);
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}

#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_flagchain_newest_first() {
    whitefoot::e1::set_newest_first(true);
    let outcome = std::panic::catch_unwind(|| e1_chain_family("flagchain", 8, 240));
    whitefoot::e1::set_newest_first(false);
    if let Err(panic) = outcome {
        std::panic::resume_unwind(panic);
    }
}

/// The flag chain at k = 512.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_chain_flagchain_long() {
    e1_chain_family("flagchain", 512, 660);
}

/// E1 v2, the instrument's own check: the flag chain at k = 8 is proved by
/// the chosen rule, and unproved when saturation makes one pass or when
/// nearness does not grow with what a probe decides; the chain `x <= n + 8`
/// is proved, and unproved when the obligation reads only what its goal
/// reaches. A report whose first line names a problem shows the check
/// failing.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_probe_switches() {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let source = std::fs::read_to_string(
        root.join("research/investigations/derivation-ceiling/probes/q-flagchain-k8.wf"),
    )
    .expect("flag chain probe");
    let mut report = String::from("E1 SWITCHES BEGIN\n");
    let mut problems = Vec::new();
    whitefoot::e1::set_chosen_only(true);
    for (mode, want) in [("fixed point", "proved"), ("one pass", "unproved"), ("near fixed", "unproved")] {
        whitefoot::e1::set_one_pass(mode == "one pass");
        whitefoot::e1::set_near_fixed(mode == "near fixed");
        let rows = e1_scratch(&format!("switch-{}", mode.replace(' ', "-")));
        e1_check_sources(&rows, &[("probe:q-flagchain-k8".to_owned(), source.clone())]);
        let answer = e1_rows(&rows)
            .into_iter()
            .filter(|row| {
                row["config"] == "chosen"
                    && row["function"] == "probe"
                    && row["kind"] == "call-requirement"
            })
            .map(|row| format!("{}/probes={}+{}", row["shadow"], row["probes_root"], row["probes_below"]))
            .collect::<Vec<_>>();
        report.push_str(&format!("{mode}: {answer:?} (want {want})\n"));
        if answer.len() != 1 || !answer[0].starts_with(&format!("{want}/")) {
            problems.push(format!("{mode} gave {answer:?}, not {want}"));
        }
    }
    whitefoot::e1::set_one_pass(false);
    whitefoot::e1::set_near_fixed(false);
    // `join-reach`: the chain `x <= n + 8` is proved when the obligation
    // reads everything, and unproved when it, too, reads only what its goal
    // reaches; each join's counts show what the joins record.
    let chainsym = std::fs::read_to_string(
        root.join("research/investigations/derivation-ceiling/probes/q-chainsym-k8.wf"),
    )
    .expect("chain probe");
    for (mode, want) in [("obligation reads all", "proved"), ("obligation reads near", "unproved")] {
        whitefoot::e1::set_near_obligation(mode == "obligation reads near");
        let rows = e1_scratch(&format!("switch-{}", mode.replace(' ', "-")));
        e1_check_sources(&rows, &[("probe:q-chainsym-k8".to_owned(), chainsym.clone())]);
        let chosen: Vec<_> = e1_rows(&rows)
            .into_iter()
            .filter(|row| row["config"] == "chosen" && row["function"] == "probe")
            .collect();
        let answer = chosen
            .iter()
            .filter(|row| row["kind"] == "call-requirement")
            .map(|row| {
                format!(
                    "{}/probes={}+{}/theory_lits={}",
                    row["shadow"], row["probes_root"], row["probes_below"], row["theory_lits"]
                )
            })
            .collect::<Vec<_>>();
        report.push_str(&format!("q-chainsym-k8, {mode}: {answer:?} (want {want})\n"));
        for row in chosen.iter().filter(|row| row["kind"] == "join") {
            report.push_str(&format!("  join {} {}\n", row["record"], row["site"]));
        }
        if answer.len() != 1 || !answer[0].starts_with(&format!("{want}/")) {
            problems.push(format!("q-chainsym-k8, {mode} gave {answer:?}, not {want}"));
        }
    }
    whitefoot::e1::set_near_obligation(false);
    whitefoot::e1::set_chosen_only(false);
    report.push_str("E1 SWITCHES END\n");
    e1_deliver(&report, &problems);
}

/// E1 v2 criterion (4): the one-core cold builds of `apps/firn` with this
/// compiler and of Redis 7.0.15, by `e1_time.py`, whose summary and profile
/// are the report. It takes about ten minutes on a runner other jobs share,
/// as the owner chose (`hold-14900k`), and keeps each build's load average.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_time() {
    e1_time_rounds(5, 1);
}

/// E1 v2: the timing script end to end with one warmup round and none
/// measured, before the run that holds the machine.
#[test]
#[ignore = "E1 experiment: run by name"]
fn e1_time_smoke() {
    e1_time_rounds(0, 1);
}

fn e1_time_rounds(rounds: usize, warmup: usize) {
    let _serial = E1_SERIAL.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!("e1-time-{}", std::process::id()));
    let done = Command::new("python3")
        .arg("-B")
        .arg(root.join("research/investigations/derivation-ceiling/e1_time.py"))
        .arg("all")
        .env("E1_OUT", &out)
        .env("E1_COMPILER", env!("CARGO_BIN_EXE_whitefootc"))
        .env("E1_ROUNDS", rounds.to_string())
        .env("E1_WARMUP", warmup.to_string())
        .env_remove("WHITEFOOT_E1")
        .current_dir(&root)
        .output()
        .expect("run the E1 timing");
    let log = String::from_utf8_lossy(&done.stdout);
    let errors = String::from_utf8_lossy(&done.stderr);
    // The summary and the profile, then the tail of the log.
    let mut report = String::new();
    for name in ["summary.txt", "profile.txt"] {
        report.push_str(&std::fs::read_to_string(out.join(name)).unwrap_or_default());
    }
    let tail: String = log.chars().rev().take(12_000).collect::<Vec<_>>().into_iter().rev().collect();
    let errors: String =
        errors.chars().rev().take(4_000).collect::<Vec<_>>().into_iter().rev().collect();
    report.push_str(&format!("LOG TAIL\n{tail}\nSTDERR TAIL\n{errors}\n"));
    let problems = if done.status.success() {
        Vec::new()
    } else {
        vec![format!("e1_time.py ended {:?}", done.status.code())]
    };
    e1_deliver(&report, &problems);
}
