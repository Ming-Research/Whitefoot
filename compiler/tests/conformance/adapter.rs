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
//! boundary of the ordinary compiler path. An `accept` case is also generated,
//! with overlap off and with every permitted call offered, and LLVM's verifier
//! reads each module; what stops there is reported beside the verdict and
//! never changes it. On a target without snapshot export, generating a case
//! that uses it is skipped, and the case is named on standard error. A `run`
//! or `unsupported` case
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
//! adapter prints the complete tally of its selection. The Linux gate
//! partitions the ordinary walk with `WHITEFOOT_CONFORMANCE_SHARD`, which
//! also selects the cases of the receipt path coverage test. A focused
//! caller can name cases by id with `WHITEFOOT_CONFORMANCE_CASES`. The shared
//! proof-receipt test walks its whole selection in one test process.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use whitefoot::{
    BuildCache, CheckOutcome, CompilationFailure, CompilationFailureKind, CompilationStage,
    CompilerLimits, DiagnosticFormat, HOST_LINK_LIBRARIES, HOST_OPTIMIZATION_ARGUMENTS, LlvmModule,
    ModuleEntry, ModuleProgramFailure, OverlapLowering, SourceInput, check,
    check_module_program_with_cache, check_ordered_receipt_batch, check_receipt_batch, compile,
    compile_with_overlap, discover_module_sources, entry_verdict, form_module_program_graph,
    rejection_kinds, verify_llvm,
};

use crate::support::{
    LoadFailure, PROGRAM_DEADLINE, ProgramChild, append_runtime_objects, clang_link,
    load_module_program, require_sanitized, sanitized, sanitizer,
};

use super::corpus::{
    self, Arrangement, Case, DiagnosticCoordinate, Expectation, FixtureContent, RejectedDiagnostic,
    Verdict,
};
use super::json;

mod ledger;
mod uncalled_readers;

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
    /// What generating an `accept` case's program found wrong, each with the
    /// entry and the overlap mode; empty for every other case.
    generation: Vec<String>,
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
            generation: Vec::new(),
        }
    }

    /// The verdict of a compilation that stopped.
    fn stopped(failure: &CompilationFailure) -> Self {
        Self {
            text: rejection_text(failure),
            ..Self::of(failure_verdict(failure), Some(failure.to_string()))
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
    let limits = CompilerLimits::default();
    let program = match load_module_program(root, limits) {
        Ok(program) => program,
        Err(LoadFailure::Source(failure)) => return Err(failure),
        Err(LoadFailure::Input(failure)) => panic!("{}: {failure}", case.id),
    };
    match &case.expect {
        Expectation::Accept | Expectation::Reject(_) | Expectation::RejectDiagnostics(_) => {
            program.check(limits).map(|()| None)
        }
        Expectation::Run(_) | Expectation::Unsupported => {
            program.compile("main", limits, overlap).map(Some)
        }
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

/// The overlap modes an `accept` case is generated in: no overlap, and every
/// permitted call offered. The `--par` default lowers as the second does and
/// then withdraws offers, so it would generate less.
const GENERATED_MODES: [(&str, OverlapLowering); 2] =
    [("off", OverlapLowering::Off), ("on", OverlapLowering::On)];

/// The `accept` cases with no program to build. A module program builds from
/// an entry [MOD-9], and this one has none: its subject is a function that is
/// declared and not implemented yet. The decision
/// `accept-cases-are-generated-in-the-walk` puts such a case outside the
/// generation check.
const NOTHING_TO_BUILD: &[&str] = &["mod8-pos-pending-declaration-checks"];

/// Whether this target exports snapshots: the backend refuses a program that
/// uses the export on any other triple than `x86_64-unknown-linux-gnu`
/// (`emit_module` in `src/backend/emitter.rs`).
const HOST_EXPORTS_SNAPSHOTS: bool = cfg!(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_env = "gnu"
));

/// Whether `failure` is this target's refusal to generate a snapshot export.
fn snapshot_generation_unsupported(failure: &CompilationFailure) -> bool {
    !HOST_EXPORTS_SNAPSHOTS
        && failure.kind() == CompilationFailureKind::Unsupported
        && failure.stage() == CompilationStage::Backend
        && failure
            .detail()
            .contains("snapshot export requires Linux x86-64 with glibc")
}

/// What generating one `accept` case gave.
struct Generation {
    directory: PathBuf,
    built: usize,
    /// The builds this target cannot make, a snapshot export's.
    skipped: usize,
    failures: Vec<String>,
}

impl Generation {
    /// Counts the module `compiled` holds and has LLVM verify it, or records
    /// why there is none.
    fn record(&mut self, what: &str, compiled: Result<LlvmModule, CompilationFailure>) {
        let module = match compiled {
            Ok(module) => module,
            Err(failure) if snapshot_generation_unsupported(&failure) => {
                self.skipped += 1;
                return;
            }
            Err(failure) => {
                self.failures.push(format!("{what}: {failure}"));
                return;
            }
        };
        self.built += 1;
        let output = verify_llvm(&self.directory, "case", &module)
            .unwrap_or_else(|error| panic!("cannot verify {what}: {error}"));
        if !output.status.success() {
            self.failures.push(format!(
                "{what}: LLVM refuses the module: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
    }
}

/// The source verdict of an `accept` case, generating its program on the way.
fn generate(case: &Case, generation: &mut Generation) -> Result<(), CompilationFailure> {
    let limits = CompilerLimits::default();
    if let Some(root) = case.module_root() {
        let program = match load_module_program(&root, limits) {
            Ok(program) => program,
            Err(LoadFailure::Source(failure)) => return Err(failure),
            Err(LoadFailure::Input(failure)) => panic!("{}: {failure}", case.id),
        };
        // An entry's build reads only the modules it composes.
        program.check(limits)?;
        for entry in program.entries() {
            for (mode, overlap) in GENERATED_MODES {
                generation.record(
                    &format!("entry {entry}, overlap {mode}"),
                    program.compile(entry, limits, overlap),
                );
            }
        }
        return Ok(());
    }
    let source = case.source();
    let path = case.logical_path();
    let inputs = [SourceInput::new(&path, &source)];
    for (mode, overlap) in GENERATED_MODES {
        let compiled = compile_with_overlap(&inputs, limits, overlap);
        // A compilation checks the source before it lowers anything, so its
        // source rejection is the verdict. A later stop is none, and then the
        // check alone gives it.
        let stop = compiled.as_ref().err().map(CompilationFailure::kind);
        if stop == Some(CompilationFailureKind::Source) {
            return compiled.map(|_| ());
        }
        if stop.is_some() {
            check(&inputs, limits)?;
        }
        generation.record(&format!("overlap {mode}"), compiled);
    }
    Ok(())
}

/// The stack an `accept` case is compiled on, as large as the compiler
/// driver's own.
const CASE_STACK_BYTES: usize = 8 * 1024 * 1024;

/// Reaches an `accept` case's verdict and generates its program, on a thread
/// named by the case: a compiler panic is that case's failure, and a stack
/// overflow, which ends the process, is reported with the thread's name.
fn reach_generated(case: &Case) -> Reached {
    let directory = invocation_directory();
    let reached = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(case.id.clone())
            .stack_size(CASE_STACK_BYTES)
            .spawn_scoped(scope, || {
                let mut generation = Generation {
                    directory: directory.clone(),
                    built: 0,
                    skipped: 0,
                    failures: Vec::new(),
                };
                if let Err(failure) = generate(case, &mut generation) {
                    return Reached::stopped(&failure);
                }
                if generation.skipped > 0 {
                    // Written past libtest's capture, so that a passing run
                    // shows what it did not generate.
                    writeln!(
                        std::io::stderr(),
                        "conformance: {}: generation skipped: snapshot export requires Linux x86-64 with glibc",
                        case.id
                    )
                    .expect("report the skipped generation");
                }
                let outside = NOTHING_TO_BUILD.contains(&case.id.as_str());
                if generation.built == 0
                    && generation.skipped == 0
                    && generation.failures.is_empty()
                    && !outside
                {
                    generation
                        .failures
                        .push("no module: the program has no entry to build".to_owned());
                } else if generation.built > 0 && outside {
                    generation
                        .failures
                        .push("a module, and the case is listed as having none".to_owned());
                }
                Reached {
                    generation: generation.failures,
                    ..Reached::of(Verdict::Accept, None)
                }
            })
            .expect("start the case's thread")
            .join()
    });
    std::fs::remove_dir_all(&directory).expect("remove conformance invocation directory");
    reached.unwrap_or_else(|panic| {
        let said = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap_or("no message");
        Reached::of(Verdict::Stopped(format!("the compiler panicked: {said}")), None)
    })
}

/// Drives one case to its corpus verdict through the ordinary compiler path.
fn reach(case: &Case) -> Reached {
    // A sanitized walk builds what it runs; the ordinary walk of the same
    // corpus generates the rest.
    if case.expect == Expectation::Accept && sanitizer().is_none() {
        return reach_generated(case);
    }
    // `accept` and `reject` are source-language verdicts. [STOR-6] begins only
    // after their complete semantic boundary, so target qualification cannot
    // change either one. A runtime or unsupported expectation still needs the
    // complete toolchain: the former executes its module, while the latter may
    // name a capability first encountered during lowering.
    let module = match build(case, OverlapLowering::Off) {
        Ok(module) => module,
        Err(failure) => return Reached::stopped(&failure),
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

/// The threads a walk judges its cases on: one per processor. A sanitized
/// case can also use threads inside its `--par` executable, so a sanitized
/// walk takes half as many.
fn case_workers() -> usize {
    let processors = std::thread::available_parallelism().map_or(1, usize::from);
    if sanitizer().is_some() {
        processors.div_ceil(2)
    } else {
        processors
    }
}

/// Workers take the next case when free, with one result slot per case.
fn run_cases<T: Sync, R: Send + Sync>(
    cases: &[T],
    workers: usize,
    run: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let workers = workers.min(cases.len());
    if workers <= 1 {
        return cases.iter().map(run).collect();
    }

    let results: Vec<_> = cases.iter().map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    let check_cases = || {
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            let Some(case) = cases.get(index) else { break };
            assert!(results[index].set(run(case)).is_ok(), "case checked twice");
        }
    };
    std::thread::scope(|scope| {
        for _ in 1..workers {
            scope.spawn(check_cases);
        }
        check_cases();
    });

    results
        .into_iter()
        .map(|result| result.into_inner().expect("every selected case was checked"))
        .collect()
}

#[test]
fn case_workers_overlap_and_return_results_in_selection_order() {
    use std::sync::{Mutex, mpsc};
    use std::time::Duration;

    let (started, third_case) = mpsc::channel();
    let third_case = Mutex::new(third_case);
    let cases = [21, 7, 13];
    let reached = run_cases(&cases, 2, |&case| {
        if case == cases[0] {
            // The other worker has stored the second result before it can
            // take the third case and release this one.
            third_case
                .lock()
                .expect("the case notification lock is available")
                .recv_timeout(Duration::from_secs(2))
                .expect("the third case starts while the first is running");
        } else if case == cases[2] {
            started
                .send(())
                .expect("the first case waits for the third");
        }
        case
    });

    assert_eq!(reached, cases);
}

#[test]
fn the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path() {
    let cases = corpus::load();
    assert!(
        !cases.is_empty(),
        "the conformance manifest declared no case"
    );
    for id in NOTHING_TO_BUILD {
        assert!(
            cases
                .iter()
                .any(|case| case.id == *id && case.expect == Expectation::Accept),
            "{id} is listed as having nothing to build and is no accept case"
        );
    }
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
    // The part of the manifest this process walks (`corpus::shard`).
    let walked: Vec<_> = corpus::shard(
        cases
            .iter()
            .filter(|case| named.as_ref().is_none_or(|named| named.contains(&case.id))),
    );
    // Cases asked for by name are reached one at a time, so that each one's
    // lines and seconds are its own; a walk reaches its cases together first
    // and reports them in manifest order.
    let mut checked = named
        .is_none()
        .then(|| run_cases(&walked, case_workers(), |case| reach(case)).into_iter());
    for case in walked {
        if named.is_some() {
            println!("case conformance/{} started", case.id);
        }
        // The work asked for by name, from its start to its verdict.
        let started = std::time::Instant::now();
        let reached = match &mut checked {
            Some(checked) => checked.next().expect("one result per selected case"),
            None => reach(case),
        };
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
        let outcome = match outcome(case, &reached.verdict) {
            Outcome::Pass if !reached.generation.is_empty() => Outcome::Fail,
            outcome => outcome,
        };
        let took = started.elapsed();
        *tally.entry(outcome).or_default() += 1;
        if outcome == Outcome::Fail {
            let note = reached
                .note
                .or_else(|| case.reason.clone())
                .unwrap_or_default();
            let mut report = format!(
                "  {outcome:?} {} want {:?} reached {:?}  {note}",
                case.id, case.expect, reached.verdict
            );
            for failure in &reached.generation {
                report.push_str("\n    generation: ");
                report.push_str(failure);
            }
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
            println!(
                "{}",
                corpus::result_line(&format!("conformance/{}", case.id), word, Some(took))
            );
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

/// [MOD-8] a module program's source verdict reached with proof receipts.
/// The cached check admits syntax across every module, then judges module
/// verdicts and each named entry's composition.
fn reach_module_with_receipts(case: &Case, root: &Path, cache: &BuildCache) -> Verdict {
    let limits = CompilerLimits::default();
    let graph = match form_module_program_graph(&root.join("modules.wfg"), limits) {
        Ok(graph) => graph,
        Err(ModuleProgramFailure::Compilation(failure)) => return failure_verdict(&failure),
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

fn receipt_verdict(result: Result<(), CompilationFailure>) -> Verdict {
    match result {
        Ok(()) => Verdict::Accept,
        Err(failure) => failure_verdict(&failure),
    }
}

/// Keeps module programs in place, passing each intervening run of
/// single-source cases to the walk's batch check in traversal order.
fn walk_with_receipts<'a>(
    cases: impl Iterator<Item = &'a (Case, Option<PathBuf>)>,
    cache: &BuildCache,
    check_batch: impl Fn(
        &[SourceInput<'_>],
        CompilerLimits,
        &BuildCache,
    ) -> Vec<Result<(), CompilationFailure>>,
    report: &mut impl FnMut(&Case, Verdict),
) {
    let mut cases = cases.peekable();
    while let Some((case, root)) = cases.next() {
        if let Some(root) = root {
            report(case, reach_module_with_receipts(case, root, cache));
            continue;
        }
        let mut batch = vec![case];
        while let Some((case, _)) = cases.next_if(|(_, root)| root.is_none()) {
            batch.push(case);
        }
        let sources: Vec<_> = batch
            .iter()
            .map(|case| (case.logical_path(), case.source()))
            .collect();
        let inputs: Vec<_> = sources
            .iter()
            .map(|(path, bytes)| SourceInput::new(path, bytes))
            .collect();
        let results = check_batch(&inputs, CompilerLimits::default(), cache);
        assert_eq!(batch.len(), results.len(), "one verdict per receipt input");
        for (case, result) in batch.into_iter().zip(results) {
            report(case, receipt_verdict(result));
        }
    }
}

/// [MOD-8] proof receipts change the work a check does and never its
/// verdict. The whole corpus is checked through one receipt cache, in
/// reverse manifest order and then in manifest order. The reverse walk
/// overlaps preparation for single-source cases and orders their receipt
/// access. The forward walk can share a read-only batch when none publishes
/// a receipt. Every case is checked before and after its neighbours: a key
/// that missed an input a case's analysis reads would carry a neighbour's
/// acceptance into it. Every source verdict must be the declared one; a run
/// case must be accepted, since executing it reads no receipt, and an
/// unsupported case, whose capability gap may lie past checking, is left to
/// the ordinary run.
#[test]
fn a_shared_proof_receipt_cache_reaches_every_declared_source_verdict() {
    let cases: Vec<_> = corpus::load()
        .into_iter()
        .filter(|case| !matches!(case.expect, Expectation::Unsupported))
        .map(|case| {
            let root = case.module_root();
            (case, root)
        })
        .collect();
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-conformance-receipts-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    let cache = BuildCache::open(&directory, [0x5a; 32]).expect("the receipt cache opens");
    let mut reports = Vec::new();
    let mut checked = 0_usize;
    let mut report = |case: &Case, reached: Verdict| {
        let expected = if matches!(case.expect, Expectation::Run(_)) {
            &Expectation::Accept
        } else {
            &case.expect
        };
        checked += 1;
        if !expected.matched_by(&reached) || !case.matches_span(&reached) {
            reports.push(format!(
                "  {} want {expected:?} reached {reached:?}",
                case.id
            ));
        }
    };
    walk_with_receipts(
        cases.iter().rev(),
        &cache,
        check_ordered_receipt_batch,
        &mut report,
    );
    walk_with_receipts(cases.iter(), &cache, check_receipt_batch, &mut report);
    let _ = std::fs::remove_dir_all(&directory);
    let (reused, recorded) = cache.receipt_counts();
    for report in &reports {
        println!("{report}");
    }
    println!("proof receipts: {checked} checks, {reused} analyses reused, {recorded} recorded");
    assert_eq!(checked, cases.len() * 2, "both walks check every case");
    assert!(
        reports.is_empty(),
        "{} of {checked} checks through shared proof receipts missed their declared verdict",
        reports.len()
    );
    assert!(reused > 0 && recorded > 0, "the corpus exercised reuse");
}
