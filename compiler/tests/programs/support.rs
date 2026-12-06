#[cfg(unix)]
use std::ffi::OsStr;
use std::ffi::OsString;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(unix)]
use std::time::{Duration, Instant};

use whitefoot::{
    CompilationFailure, CompilerLimits, FragmentGranularity, HOST_OPTIMIZATION_ARGUMENTS,
    OverlapLowering, SourceInput, compile, compile_with_overlap, compile_with_permission_ledger,
    split_module,
};

use crate::support::{
    COMPILE_ARGUMENTS, LINK_LIBRARIES, append_runtime_objects,
    append_runtime_objects_with_guard_counters, clang_link, require_sanitized, sanitized,
};
// Only `build_app`, which exists on Linux alone, selects a sanitizer.
#[cfg(target_os = "linux")]
use crate::support::sanitizer;
pub(super) use crate::support::{ProgramChild, output_within, run_command};

static NEXT_EXECUTION: AtomicU64 = AtomicU64::new(0);

fn select_route(command: &mut Command, native: bool) {
    command.env_remove("WF_REQUIRE_WINDOWS_IOCP");
    if native {
        command.env_remove("WF_IO_NO_NATIVE_RING");
        #[cfg(windows)]
        command.env("WF_REQUIRE_WINDOWS_IOCP", "1");
    } else {
        command.env("WF_IO_NO_NATIVE_RING", "1");
    }
}

/// Preserves the shipped CLI startup and link boundary for host programs whose
/// contract includes it. Other program cases reuse the library construction.
#[cfg(windows)]
pub(super) fn build_cli_program(name: &str, parallel: bool) -> CompiledProgram {
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory =
        std::env::temp_dir().join(format!("whitefoot-cli-{}-{sequence}", std::process::id()));
    std::fs::create_dir(&directory).expect("create CLI program directory");
    let executable = directory.join("program.exe");
    let program = CompiledProgram {
        directory,
        executable,
    };
    let mut command = Command::new(crate::compiler_under_test());
    command
        .arg(corpus_directory().join(name))
        .arg("-o")
        .arg(&program.executable);
    if parallel {
        command.arg("--par");
    }
    let output = crate::support::timed("whitefoot-and-native-cli-build", || {
        run_command(&mut command)
    });
    assert!(
        output.status.success(),
        "driver construction of {name}: {output:?}"
    );
    program
}

#[cfg(unix)]
#[test]
fn owned_children_capture_both_channels_and_enforce_their_deadline() {
    let output =
        run_command(Command::new("/bin/sh").args(["-c", "printf out; printf err >&2; exit 7"]));
    assert_eq!(output.status.code(), Some(7));
    assert_eq!(output.stdout, b"out");
    assert_eq!(output.stderr, b"err");
    let started = Instant::now();
    let error = output_within(
        Command::new("/bin/sh").args(["-c", "exec sleep 30"]),
        Duration::from_millis(50),
    )
    .expect_err("deadline must stop the child");
    assert_eq!(error.kind(), std::io::ErrorKind::TimedOut);
    assert!(started.elapsed() < Duration::from_secs(2));
}

/// One invocation argument, from the bytes a case names to the host's own
/// argument value.
///
/// A case that means a byte sequence no other encoding can carry — the
/// wider-code-unit and byte-named cases — is a POSIX fact and says so through
/// the fixture helpers below. Every other case, the loopback ones included,
/// names ASCII text, and this is what keeps those cases from assuming the
/// host's arguments are bytes: on a family whose arguments are not, the bytes
/// are read as UTF-8 and handed over as text, which is the same argument.
#[cfg(unix)]
fn invocation_argument(bytes: &[u8]) -> OsString {
    OsStr::from_bytes(bytes).to_os_string()
}

#[cfg(not(unix))]
fn invocation_argument(bytes: &[u8]) -> OsString {
    OsString::from(
        std::str::from_utf8(bytes)
            .expect("an invocation argument this host can carry must be text"),
    )
}

/// Links one emitted module with the same ordinary library as the driver.
fn link_module(module: &Path, executable: &Path, llvm: &str, directory: &Path) {
    link_module_with_driver_arguments(&[module], executable, llvm, directory, &[])
        .unwrap_or_else(|failure| panic!("{failure}"));
}

/// Links the emitted module's units, each compiled on its own: the whole
/// module, or the link fragments a modular build splits it into.
fn link_module_with_driver_arguments(
    units: &[&Path],
    executable: &Path,
    llvm: &str,
    directory: &Path,
    driver_arguments: &[&str],
) -> Result<(), String> {
    link_module_with_driver_and_counters(
        units,
        executable,
        llvm,
        directory,
        driver_arguments,
        false,
    )
}

fn link_module_with_driver_and_counters(
    units: &[&Path],
    executable: &Path,
    llvm: &str,
    directory: &Path,
    driver_arguments: &[&str],
    guard_counters: bool,
) -> Result<(), String> {
    let driver = directory.join("driver.c");
    // An explicit host caller can supply a library's arguments and result route.
    if !driver.exists() {
        whitefoot::require_executable_runner(llvm)?;
    }
    let mut command = clang_link();
    for unit in units {
        require_sanitized(&std::fs::read_to_string(unit).expect("read an emitted unit"));
        command.arg("-x").arg("ir").arg(unit);
    }
    command.args(COMPILE_ARGUMENTS);
    if driver.exists() {
        command
            .args(driver_arguments)
            .arg("-x")
            .arg("c")
            .arg(&driver)
            .arg("-x")
            .arg("none");
    }
    // A driver that observes the heap may name the shared empty header even
    // when the module it wraps does not.
    let needs_heap = whitefoot::module_requires_heap_runtime(llvm)
        || std::fs::read_to_string(&driver).is_ok_and(|source| source.contains("wf__empty_window"));
    let (sources, objects) = if guard_counters {
        append_runtime_objects_with_guard_counters(&mut command, directory, needs_heap)
    } else {
        append_runtime_objects(&mut command, directory, None, None, needs_heap)
    };
    let compilation = run_command(
        command
            .args(HOST_OPTIMIZATION_ARGUMENTS)
            .args(LINK_LIBRARIES)
            .arg("-o")
            .arg(executable),
    );
    assert!(
        compilation.status.success(),
        "clang rejected emitted LLVM:\n{}\n{}",
        String::from_utf8_lossy(&compilation.stderr),
        llvm
    );
    for path in objects.into_iter().chain(sources) {
        std::fs::remove_file(path).expect("remove staged native build input");
    }
    for name in ["completion", "sched"] {
        std::fs::remove_dir(directory.join(name)).expect("remove staged native source directory");
    }
    Ok(())
}

#[test]
fn a_checked_library_entry_stops_before_the_program_harness_links() {
    let source = b"fn main() -> result: u8 pure {\n  return 7_u8;\n}\n";
    let llvm = compile(
        &[SourceInput::new("entry.wf", source)],
        CompilerLimits::default(),
    )
    .expect("a u8 entry is valid library source");
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-entry-stop-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("create unused build directory");
    let failure = link_module_with_driver_arguments(
        &[&directory.join("program.ll")],
        &directory.join("program"),
        &llvm,
        &directory,
        &[],
    )
    .expect_err("runner check happens before reading native build inputs");
    assert_eq!(
        failure,
        whitefoot::require_executable_runner(&llvm).expect_err("no executable runner")
    );
    assert!(failure.contains("repair: select a function"), "{failure}");
    assert_eq!(
        std::fs::read_dir(&directory).expect("build directory").count(),
        0
    );
    std::fs::remove_dir(&directory).expect("remove unused build directory");
}

#[test]
fn unit_and_exit_status_repairs_keep_running_in_the_program_harness() {
    for (source, expected) in [
        (&b"fn main() -> result: unit pure {\n  return unit;\n}\n"[..], 0),
        (
            &b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 7_u8);\n}\n"[..],
            7,
        ),
    ] {
        let llvm = compile(
            &[SourceInput::new("entry.wf", source)],
            CompilerLimits::default(),
        )
        .expect("the executable entry checks");
        assert_eq!(
            compile_and_run(&sanitized(llvm)).status.code(),
            Some(expected)
        );
    }
}

#[test]
fn a_host_driver_can_call_a_checked_library_without_the_bundled_runner() {
    let source = b"fn main() -> result: u8 pure {\n  return 7_u8;\n}\n";
    let llvm = sanitized(
        compile(
            &[SourceInput::new("entry.wf", source)],
            CompilerLimits::default(),
        )
        .expect("a u8 entry is valid library source"),
    )
    .into_string();
    // The C host supplies the program body the linked floor runtime calls.
    whitefoot::require_executable_runner(&llvm)
        .expect_err("a library module has no generated runner");
    let driver = r#"#include <stdint.h>
extern uint8_t wf_main(void);
extern int wf__floor_run(int, char **);
int wf__main_body(int argc, char **argv) {
    (void)argc; (void)argv;
    return wf_main();
}
int main(int argc, char **argv) { return wf__floor_run(argc, argv); }
"#;
    let program = build_program_with_driver(&llvm, Some(driver));
    assert_eq!(program.run_with_workers(Some("1")).status.code(), Some(7));
}

/// The LLVM type name the emitter gives the nominal whose stable spelling is
/// `spelling` [MOD-8]: the first sixteen hexadecimal digits of its SHA-256.
pub fn nominal_type(spelling: &str) -> String {
    let digest = whitefoot::content_digest(spelling.as_bytes());
    let hex = digest[..8]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    format!("%wf.t.{hex}")
}

pub fn compile_program(name: &str) -> whitefoot::LlvmModule {
    compile_programs(&[name])
}

/// Builds the named entry of a module program the repository keeps under
/// `apps/` [MOD-1, MOD-2, MOD-9], by one of two routes so that both stay
/// tested. Under CI (the `CI` variable hosted runners set) it compiles the
/// program in-process and links it as every other program case is linked.
/// Elsewhere it builds it the way its developers do, with the compiler
/// executable and an incremental build cache that persists across test
/// runs, so a rerun that changed neither the program nor the compiler
/// reuses the checked module and every native object. The cache lies under
/// `WHITEFOOT_SCRATCH_ROOT`, or the host's temporary directory, and its
/// records are keyed by the compiler's identity and their exact inputs, so
/// a stale record is recomputed rather than reused. Only the Linux-hosted
/// network tests serve one today.
#[cfg(target_os = "linux")]
pub fn build_app(name: &str, entry: &str) -> CompiledProgram {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("apps")
        .join(name);
    if std::env::var_os("CI").is_some() {
        return build_program(&compile_app(&root, name, entry));
    }
    let cache = std::env::var_os("WHITEFOOT_SCRATCH_ROOT")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join("whitefoot-app-cache")
        .join(name);
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory =
        std::env::temp_dir().join(format!("whitefoot-app-{}-{sequence}", std::process::id()));
    std::fs::create_dir(&directory).expect("create unique program directory");
    let executable = directory.join(format!("{entry}{}", std::env::consts::EXE_SUFFIX));
    let mut command = Command::new(crate::compiler_under_test());
    // `--par --par-call-grain off` selects the overlap lowering the program
    // cases build with (`OverlapLowering::On`), which the plain command line
    // leaves off.
    command
        .arg("--par")
        .arg("--par-call-grain")
        .arg("off")
        .arg("--graph")
        .arg(root.join("modules.wfg"))
        .arg("--entry")
        .arg(entry)
        .arg("--cache")
        .arg(&cache)
        .arg("-o")
        .arg(&executable);
    if let Some(selected) = sanitizer() {
        command.arg("--sanitize").arg(selected.name());
    }
    // A cold build compiles the whole program; the ordinary child deadline
    // is sized for running programs, not for building one.
    let output = crate::support::timed("whitefoot-and-native-app-build", || {
        output_within(&mut command, Duration::from_secs(600))
            .unwrap_or_else(|error| panic!("run the compiler for {name}: {error}"))
    });
    assert!(output.status.success(), "{name} must build: {output:?}");
    CompiledProgram {
        directory,
        executable,
    }
}

/// Compiles a module program under `apps/` in-process, reading its graph and
/// every record the graph registers, with the overlap lowering the program
/// cases use.
#[cfg(target_os = "linux")]
fn compile_app(root: &Path, name: &str, entry: &str) -> whitefoot::LlvmModule {
    compile_module_program_at(root, name, entry)
}

/// Compiles the named entry of the module program whose graph lies in the
/// program corpus directory `name` [MOD-1, MOD-2, MOD-9], on every host.
pub fn compile_corpus_module_program(name: &str, entry: &str) -> whitefoot::LlvmModule {
    compile_module_program_at(&corpus_directory().join(name), name, entry)
}

/// Compiles the named entry of the module program rooted at `root`
/// in-process, reading its graph and every record the graph registers, with
/// the overlap lowering the program cases use.
fn compile_module_program_at(root: &Path, name: &str, entry: &str) -> whitefoot::LlvmModule {
    let graph =
        whitefoot::form_module_program_graph(&root.join("modules.wfg"), CompilerLimits::default())
            .unwrap_or_else(|failure| panic!("{name}'s graph must form: {failure:?}"));
    let sources = whitefoot::discover_module_sources(root, &graph)
        .unwrap_or_else(|failure| panic!("{name}'s records must read: {failure}"));
    let inputs = sources
        .iter()
        .map(|source| {
            SourceInput::new(&source.logical_path, &source.bytes)
                .in_module(source.module, source.role)
        })
        .collect::<Vec<_>>();
    sanitized(crate::support::timed("whitefoot-compile", || {
        whitefoot::compile_module_program(
            &graph,
            &inputs,
            whitefoot::ModuleEntry::Named(entry),
            CompilerLimits::default(),
            OverlapLowering::On,
        )
        .unwrap_or_else(|failure| panic!("{name} must compile: {failure}"))
    }))
}

/// Compiles the explicit sequential lowering used by paired corpus controls.
pub fn compile_program_without_overlap(name: &str) -> whitefoot::LlvmModule {
    let source = read_program(name);
    sanitized(
        compile_with_overlap(
            &[SourceInput::new(name, &source)],
            CompilerLimits::default(),
            OverlapLowering::Off,
        )
        .expect("sequential program corpus source must compile"),
    )
}

pub fn compile_programs(names: &[&str]) -> whitefoot::LlvmModule {
    let sources = names
        .iter()
        .map(|name| read_program(name))
        .collect::<Vec<_>>();
    let inputs = names
        .iter()
        .zip(&sources)
        .map(|(name, source)| SourceInput::new(name, source))
        .collect::<Vec<_>>();
    sanitized(crate::support::timed("whitefoot-compile", || {
        compile(&inputs, CompilerLimits::default()).expect("program corpus source must compile")
    }))
}

/// [`compile_programs_with_overlap`] returning a compilation failure to the
/// caller. Multi-file program cases report the compiler failure at their
/// own functional boundary.
pub fn try_compile_programs_with_overlap(
    names: &[&str],
) -> Result<whitefoot::LlvmModule, CompilationFailure> {
    try_compile_programs_with_overlap_mode(names, OverlapLowering::On)
}

fn try_compile_programs_with_overlap_mode(
    names: &[&str],
    overlap: OverlapLowering,
) -> Result<whitefoot::LlvmModule, CompilationFailure> {
    let sources = names
        .iter()
        .map(|name| read_program(name))
        .collect::<Vec<_>>();
    let inputs = names
        .iter()
        .zip(&sources)
        .map(|(name, source)| SourceInput::new(name, source))
        .collect::<Vec<_>>();
    crate::support::timed("whitefoot-compile-par", || {
        compile_with_overlap(&inputs, CompilerLimits::default(), overlap)
    })
    .map(sanitized)
}

/// Compiles one corpus program with the [PAR-1 candidate] overlap lowering
/// switched on with every permitted call offered (`--par-call-grain off`).
///
/// [`compile_program`] is the shipped default and hands nothing out, so a case
/// about actualization has to name this entry. The two differ in the emitted
/// lowering only: the judgment, the accepted program, and the ledger are the
/// same either way.
pub fn compile_program_with_overlap(name: &str) -> whitefoot::LlvmModule {
    compile_programs_with_overlap(&[name])
}

/// [`compile_program_with_overlap`] over a corpus unit of several sources.
///
/// A program the corpus keeps as several files does not compile a file at a
/// time, so a case that asks what the whole corpus compiles to under `--par`
/// needs the same multi-source entry [`compile_programs`] gives the default
/// lowering.
pub fn compile_programs_with_overlap(names: &[&str]) -> whitefoot::LlvmModule {
    try_compile_programs_with_overlap(names).expect("program corpus source must compile")
}

/// Compiles named sources with the ordinary `whitefootc --par` policy.
///
/// The CLI offers a call only when its callee reaches recursion or the work
/// unit, unlike [`compile_programs_with_overlap`], which intentionally
/// actualizes every eligible group for tests of the general lowering path.
pub fn compile_sources_with_cli_parallel_defaults(
    sources: &[(&str, &[u8])],
) -> whitefoot::LlvmModule {
    let inputs = sources
        .iter()
        .map(|(name, source)| SourceInput::new(name, source))
        .collect::<Vec<_>>();
    sanitized(crate::support::timed("whitefoot-compile-par", || {
        compile_with_overlap(
            &inputs,
            CompilerLimits::default(),
            OverlapLowering::OnWithCallGrain,
        )
        .expect("integration sources must compile")
    }))
}

/// Compiles one corpus program and returns its permission ledger lines.
///
/// The ledger is the developer-channel rendering of the permission judgment,
/// so a case that asks what the compiler decided about a corpus program reads
/// exactly the lines a developer would see rather than re-deriving them. The
/// judgment is pure, so these are the default compilation's lines and the
/// `--par` compilation's alike.
pub fn program_permission_ledger(name: &str) -> Vec<String> {
    let source = read_program(name);
    let inputs = [SourceInput::new(name, &source)];
    let (_, ledger) =
        compile_with_permission_ledger(&inputs, CompilerLimits::default(), OverlapLowering::Off)
            .expect("program corpus source must compile");
    ledger
}

pub fn compile_sources(sources: &[(&str, &[u8])]) -> whitefoot::LlvmModule {
    let inputs = sources
        .iter()
        .map(|(name, source)| SourceInput::new(name, source))
        .collect::<Vec<_>>();
    sanitized(crate::support::timed("whitefoot-compile", || {
        compile(&inputs, CompilerLimits::default()).expect("integration sources must compile")
    }))
}

pub fn compile_and_run(llvm: &str) -> Output {
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-integration-test-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("create unique integration-test directory");
    let module = directory.join("program.ll");
    let executable = directory.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&module, llvm).expect("write integration-test module");
    crate::support::timed("native-build", || {
        link_module(&module, &executable, llvm, &directory);
    });
    let output =
        crate::support::timed("native-run", || run_command(&mut Command::new(&executable)));
    std::fs::remove_file(&executable).expect("remove integration-test executable");
    std::fs::remove_file(&module).expect("remove integration-test module");
    std::fs::remove_dir(&directory).expect("remove integration-test directory");
    output
}

/// One built executable that a case invokes repeatedly.
///
/// An ordinary entry receives arguments and a directory through `Inputs`,
/// so a case needs one executable it can invoke many times
/// with different arguments and working directories, rather than the single
/// argument-free run [`compile_and_run`] performs.
pub struct CompiledProgram {
    directory: PathBuf,
    executable: PathBuf,
}

pub fn build_program(llvm: &str) -> CompiledProgram {
    build_program_with_driver(llvm, None)
}

/// The host driver calls exported WF kernels with runtime inputs. Its output
/// is checked by the program case's independent oracle; it shares the ordinary
/// runtime and the same bounded child handling as source-entry programs.
pub fn build_program_with_driver(llvm: &str, driver: Option<&str>) -> CompiledProgram {
    build_program_with_driver_arguments(llvm, driver, &[])
}

/// Builds a program with compiler arguments for its optional host driver.
/// This retains fixture-specific C dialect and warning contracts while
/// sharing the ordinary module and runtime link path.
pub fn build_program_with_driver_arguments(
    llvm: &str,
    driver: Option<&str>,
    driver_arguments: &[&str],
) -> CompiledProgram {
    build_program_with_driver_and_counters(llvm, driver, driver_arguments, false)
}

/// Links the program and its observer with the bridge's existing guard
/// counters enabled; every other native unit retains its ordinary build.
pub fn build_program_with_guard_counters(llvm: &str, driver: &str) -> CompiledProgram {
    build_program_with_driver_and_counters(llvm, Some(driver), &[], true)
}

fn build_program_with_driver_and_counters(
    llvm: &str,
    driver: Option<&str>,
    driver_arguments: &[&str],
    guard_counters: bool,
) -> CompiledProgram {
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-program-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("create unique program directory");
    let module = directory.join("program.ll");
    let executable = directory.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&module, llvm).expect("write program module");
    if let Some(driver) = driver {
        std::fs::write(directory.join("driver.c"), driver).expect("write program host driver");
    }
    crate::support::timed("native-build", || {
        link_module_with_driver_and_counters(
            &[&module],
            &executable,
            llvm,
            &directory,
            driver_arguments,
            guard_counters,
        )
        .unwrap_or_else(|failure| panic!("{failure}"));
    });
    CompiledProgram {
        directory,
        executable,
    }
}

/// Builds the program from the link fragments a modular build splits its
/// emitted module into [MOD-8], each compiled as its own unit without link
/// time optimization, so a case observes exactly what the split's
/// declarations, ownership and linkage make of it.
pub fn build_program_from_fragments(
    llvm: &whitefoot::LlvmModule,
    granularity: FragmentGranularity,
) -> CompiledProgram {
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-fragments-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("create unique program directory");
    let executable = directory.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    let units = split_module(llvm, granularity)
        .expect("the emitted module splits")
        .iter()
        .enumerate()
        .map(|(index, fragment)| {
            let unit = directory.join(format!("fragment-{index}.ll"));
            std::fs::write(&unit, fragment).expect("write one link fragment");
            unit
        })
        .collect::<Vec<_>>();
    crate::support::timed("native-build", || {
        let units = units.iter().map(PathBuf::as_path).collect::<Vec<_>>();
        link_module_with_driver_arguments(&units, &executable, llvm, &directory, &[])
            .unwrap_or_else(|failure| panic!("{failure}"));
    });
    // A program that walks its working directory must not see the build.
    for unit in units {
        std::fs::remove_file(unit).expect("remove one link fragment");
    }
    CompiledProgram {
        directory,
        executable,
    }
}

impl CompiledProgram {
    /// The built program, for a case that starts it with a command of its
    /// own, such as one that stops it at a checkpoint.
    pub(crate) fn executable(&self) -> &Path {
        &self.executable
    }

    /// The directory the program runs in, where a file it names relative to
    /// its working directory lies, so that a case can read what it wrote.
    #[cfg(target_os = "linux")]
    pub(super) fn working_directory(&self) -> &Path {
        &self.directory
    }

    /// Runs the program in `working_directory` with `arguments` as argv[1..].
    ///
    /// Arguments are raw bytes, because the program reads them through the
    /// lossless host-string route and a case must be able to supply an
    /// argument that is not valid UTF-8.
    pub fn run(&self, working_directory: &Path, arguments: &[&[u8]]) -> Output {
        crate::support::timed("native-run", || {
            run_command(
                Command::new(&self.executable)
                    .current_dir(working_directory)
                    .args(arguments.iter().map(|bytes| invocation_argument(bytes))),
            )
        })
    }

    /// Runs the program with the runtime's worker setting named explicitly.
    ///
    /// `workers` is `None` for the shipped default — the variable unset, which
    /// is every other case in this corpus — and `Some(count)` for a run that
    /// names a count. A case that compares the two needs both spellings from
    /// one built executable, because the difference under test is the execution
    /// and not the program.
    ///
    /// In a `--par` build the default is a pool sized to the machine, so
    /// `None` is a parallel execution and `Some("1")` is the sequential one. In
    /// a default build the ordinary runtime is linked, but generated WF code
    /// makes no compute offers.
    pub fn run_with_workers(&self, workers: Option<&str>) -> Output {
        self.run_with_workers_and_arguments(workers, &[])
    }

    /// Runs with an explicit worker setting and raw invocation arguments.
    ///
    /// This is the argument-bearing counterpart to [`Self::run_with_workers`]:
    /// it keeps the runtime environment under test control while allowing a
    /// program to select a larger deterministic workload through `Inputs.args`.
    pub fn run_with_workers_and_arguments(
        &self,
        workers: Option<&str>,
        arguments: &[&[u8]],
    ) -> Output {
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .args(arguments.iter().map(|bytes| invocation_argument(bytes)));
        match workers {
            Some(count) => command.env("WF_WORKERS", count),
            None => command.env_remove("WF_WORKERS"),
        };
        crate::support::timed("native-run", || run_command(&mut command))
    }

    /// Fresh process with explicit scheduler settings; used for the shipped
    /// report and policy integration, never a test observer's synthetic report.
    pub fn run_with_settings(&self, workers: Option<&str>, settings: &[(&str, &str)]) -> Output {
        self.run_with_settings_and_arguments(workers, settings, &[])
    }

    /// Runs one fresh process with explicit scheduler settings and invocation
    /// arguments, retaining the environment handling of [`Self::run_with_settings`].
    pub fn run_with_settings_and_arguments(
        &self,
        workers: Option<&str>,
        settings: &[(&str, &str)],
        arguments: &[&[u8]],
    ) -> Output {
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .args(arguments.iter().map(|bytes| invocation_argument(bytes)))
            .env_remove("WF_SPLIT_WORK")
            .env_remove("WF_SCHED_REPORT");
        match workers {
            Some(count) => command.env("WF_WORKERS", count),
            None => command.env_remove("WF_WORKERS"),
        };
        for (name, value) in settings {
            command.env(name, value);
        }
        crate::support::timed("native-run", || run_command(&mut command))
    }

    /// Starts the program on one runtime route with raw invocation arguments,
    /// and hands back the running child.
    ///
    /// A loopback case has to play the peer while the program runs, so it
    /// needs the child rather than the finished output: the program is a
    /// server the case connects to, or a client the case accepts from, and
    /// either way both sides are alive at once. `native_ring` selects the
    /// route exactly as the standard-input cases do — `true` is the shipped
    /// default, `false` sets `WF_IO_NO_NATIVE_RING` so the same program runs
    /// through the shared file adapter instead of the kernel completion ring.
    pub fn spawn_on_route(&self, native_ring: bool, arguments: &[&[u8]]) -> ProgramChild {
        self.spawn_on_route_with(native_ring, &[], arguments)
    }

    /// Starts the program on one runtime route with the thread counts named.
    ///
    /// A case whose property is about several peers being served at once has
    /// to state the threads it is served by, because the shipped defaults size
    /// them to the machine: a host with many cores serves four peers on four
    /// workers whatever the runtime does with a wait, so the property would be
    /// proved by the runner rather than by the program, and a host with one
    /// core runs every context on one driver. `settings` names `WF_WORKERS`
    /// or `WF_DRIVERS` with the count a case pins; each one it does not name
    /// takes the shipped default, whatever the runner's environment holds.
    pub fn spawn_on_route_with(
        &self,
        native_ring: bool,
        settings: &[(&str, &str)],
        arguments: &[&[u8]],
    ) -> ProgramChild {
        self.spawn_in(&self.directory, native_ring, settings, arguments)
    }

    /// Starts the program as [`Self::spawn_on_route_with`] does, in the working
    /// directory named, for a case whose program reads or writes files there.
    pub fn spawn_in(
        &self,
        working_directory: &Path,
        native_ring: bool,
        settings: &[(&str, &str)],
        arguments: &[&[u8]],
    ) -> ProgramChild {
        let mut command = Command::new(&self.executable);
        command
            .current_dir(working_directory)
            .args(arguments.iter().map(|bytes| invocation_argument(bytes)))
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        select_route(&mut command, native_ring);
        command.env_remove("WF_WORKERS").env_remove("WF_DRIVERS");
        for (name, count) in settings {
            command.env(name, count);
        }
        ProgramChild::spawn(&mut command).expect("spawn compiled program")
    }

    /// Runs the program with standard output on a pipe whose read end this
    /// process closes before consuming anything.
    ///
    /// The program therefore publishes into a destination with no reader,
    /// which is the portable way to observe what a write to a closed pipe
    /// reaches source as. Standard error is captured and returned.
    pub fn run_with_closed_output(
        &self,
        working_directory: &Path,
        arguments: &[&[u8]],
    ) -> (ExitStatus, Vec<u8>) {
        // The destination must have no reader from the program's first write
        // on: closing the read end after `spawn` races the child, and a child
        // that publishes before the close succeeds and exits 0 (observed on a
        // three-core CI runner). So the pipe is made here and its read end is
        // closed before the child exists.
        let (reader, writer) = std::io::pipe().expect("create the closed destination");
        drop(reader);
        let mut command = Command::new(&self.executable);
        command
            .current_dir(working_directory)
            .args(arguments.iter().map(|bytes| invocation_argument(bytes)))
            .stdin(Stdio::null())
            .stdout(Stdio::from(writer))
            .stderr(Stdio::piped());
        let output = ProgramChild::spawn(&mut command)
            .expect("spawn closed-output program")
            .wait_with_output()
            .expect("wait for closed-output program");
        (output.status, output.stderr)
    }

    /// Runs the program with its standard input redirected from a pipe this
    /// process fills with `bytes` and then closes.
    ///
    /// This is one of the two standard-input implementations exercised here: a
    /// stream whose end the writer decides, where a read may return less than
    /// the requested range and the end arrives only when the writer closes.
    /// `native_ring` selects the runtime route — `true` is the shipped
    /// default, `false` sets `WF_IO_NO_NATIVE_RING` so the same program runs
    /// through the shared file adapter instead of the kernel completion ring.
    pub fn run_with_piped_input(&self, bytes: &[u8], native_ring: bool) -> Output {
        let (reader, mut writer) = std::io::pipe().expect("create the input pipe");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(reader))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        select_route(&mut command, native_ring);
        let child = ProgramChild::spawn(&mut command).expect("spawn compiled program");
        let bytes = bytes.to_vec();
        let writer = std::thread::spawn(move || writer.write_all(&bytes));
        let output = child.wait_with_output().expect("wait for compiled program");
        writer
            .join()
            .expect("input writer thread")
            .expect("fill input pipe");
        output
    }

    /// Runs the program with standard input on a pipe its writer holds open
    /// and silent for `delay` before it writes `bytes` and closes, so the
    /// program can wait on a writer that has sent nothing yet, with the
    /// runtime settings named.
    pub fn run_with_late_input_and_settings(
        &self,
        bytes: &[u8],
        delay: std::time::Duration,
        native_ring: bool,
        settings: &[(&str, &str)],
    ) -> Output {
        let (reader, mut writer) = std::io::pipe().expect("create the input pipe");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(reader))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        select_route(&mut command, native_ring);
        for (name, value) in settings {
            command.env(name, value);
        }
        let child = ProgramChild::spawn(&mut command).expect("spawn compiled program");
        let bytes = bytes.to_vec();
        let writer = std::thread::spawn(move || {
            std::thread::sleep(delay);
            writer.write_all(&bytes)
        });
        let output = child.wait_with_output().expect("wait for compiled program");
        writer
            .join()
            .expect("input writer thread")
            .expect("fill input pipe");
        output
    }

    /// Runs the program with `bytes` written to its standard input `delay`
    /// after the program first writes to its standard output, the signal
    /// that it has reached the point the case times from.
    pub fn run_with_input_after_first_output(
        &self,
        bytes: &[u8],
        delay: std::time::Duration,
        native_ring: bool,
        settings: &[(&str, &str)],
    ) -> Output {
        let (reader, mut writer) = std::io::pipe().expect("create the input pipe");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(reader))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        select_route(&mut command, native_ring);
        for (name, value) in settings {
            command.env(name, value);
        }
        let (child, started) = ProgramChild::spawn_signalling_first_output(&mut command)
            .expect("spawn compiled program");
        let bytes = bytes.to_vec();
        let writer = std::thread::spawn(move || {
            if started
                .recv_timeout(crate::support::PROGRAM_DEADLINE)
                .is_ok()
            {
                std::thread::sleep(delay);
                writer.write_all(&bytes)
            } else {
                Ok(())
            }
        });
        let output = child.wait_with_output().expect("wait for compiled program");
        writer
            .join()
            .expect("input writer thread")
            .expect("fill input pipe");
        output
    }

    /// Runs the program with its standard input and its standard output both
    /// one pipe, so what it writes it can read back, under the given runtime
    /// settings. The program is the pipe's only reader and only writer.
    pub fn run_with_own_pipe(&self, settings: &[(&str, &str)]) -> Output {
        let (reader, writer) = std::io::pipe().expect("create the program's pipe");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(reader))
            .stdout(Stdio::from(writer))
            .stderr(Stdio::piped())
            .env_remove("WF_IO_NO_NATIVE_RING")
            .env_remove("WF_DRIVERS");
        for (name, value) in settings {
            command.env(name, value);
        }
        ProgramChild::spawn(&mut command)
            .expect("spawn own-pipe program")
            .wait_with_output()
            .expect("finish own-pipe program")
    }

    /// Runs the program with its standard input a regular file holding
    /// `bytes`, under the given runtime settings.
    pub fn run_with_file_input_and_settings(
        &self,
        bytes: &[u8],
        settings: &[(&str, &str)],
    ) -> Output {
        let path = self.directory.join("standard-input");
        std::fs::write(&path, bytes).expect("write the input fixture");
        let file = std::fs::File::open(&path).expect("open the input fixture");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(file))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env_remove("WF_IO_NO_NATIVE_RING")
            .env_remove("WF_DRIVERS");
        for (name, value) in settings {
            command.env(name, value);
        }
        ProgramChild::spawn(&mut command)
            .expect("spawn file-input program")
            .wait_with_output()
            .expect("finish file-input program")
    }

    /// Runs the program with its standard input redirected from a regular
    /// file holding `bytes`.
    ///
    /// This is the other implementation exercised here, and a different runtime
    /// path on Linux: a regular file's descriptor is one the kernel ring
    /// completes without any readiness wait, while a pipe's is not.
    pub fn run_with_file_input(&self, bytes: &[u8], native_ring: bool) -> Output {
        let path = self.directory.join("standard-input");
        std::fs::write(&path, bytes).expect("write the input fixture");
        let file = std::fs::File::open(&path).expect("open the input fixture");
        let mut command = Command::new(&self.executable);
        command
            .current_dir(&self.directory)
            .stdin(Stdio::from(file))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        select_route(&mut command, native_ring);
        ProgramChild::spawn(&mut command)
            .expect("spawn file-input program")
            .wait_with_output()
            .expect("finish file-input program")
    }
}

impl Drop for CompiledProgram {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}

/// One directory whose complete content a case fixes.
pub struct FixtureDirectory {
    path: PathBuf,
}

pub fn fixture_directory() -> FixtureDirectory {
    let sequence = NEXT_EXECUTION.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "whitefoot-fixtures-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&path).expect("create unique fixture directory");
    FixtureDirectory { path }
}

impl FixtureDirectory {
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Writes one fixture file, whose name may be any byte sequence.
    ///
    /// This one names POSIX on purpose and is not an assumption the harness
    /// makes elsewhere: a name that is any byte sequence is a fact about a
    /// POSIX file system, and it is the subject of the cases that call it.
    /// No loopback case reaches it.
    #[cfg(unix)]
    pub fn write(&self, name: &[u8], bytes: &[u8]) -> PathBuf {
        let path = self.path.join(OsStr::from_bytes(name));
        std::fs::write(&path, bytes).expect("write fixture file");
        path
    }
}

/// The tree shapes only a directory-walking case builds.
impl FixtureDirectory {
    /// Creates one nested fixture directory and returns its path.
    ///
    /// A traversal case needs a real directory tree under the invocation
    /// directory, because the program walks it with the host's own
    /// enumeration facility rather than with anything the harness injects.
    pub fn directory(&self, relative: &str) -> PathBuf {
        let path = self.path.join(relative);
        std::fs::create_dir_all(&path).expect("create nested fixture directory");
        path
    }

    /// Writes one fixture file at a relative path, creating its parents.
    pub fn write_nested(&self, relative: &str, bytes: &[u8]) -> PathBuf {
        let path = self.path.join(relative);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("create nested fixture parent");
        }
        std::fs::write(&path, bytes).expect("write nested fixture file");
        path
    }

    /// Places a real symbolic link at `name` pointing at `target`.
    #[cfg(unix)]
    pub fn symlink(&self, name: &str, target: &Path) {
        std::os::unix::fs::symlink(target, self.path.join(name)).expect("create fixture symlink");
    }
}

impl Drop for FixtureDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Denies every mode bit on `path`, and confirms the denial actually reaches
/// this process before the case relies on it.
///
/// The cases that call this describe a path the walking program cannot open.
/// Mode bits do not deny a process holding `CAP_DAC_OVERRIDE`, which uid 0
/// carries by default, so a container that runs the gate as root cannot
/// construct that scenario at all: the walk reads the path it was told was
/// closed, and the case then fails on its output comparison, which reads like a
/// traversal defect and is not one. Checking the denial where it is established
/// names the cause instead, and covers the opposite risk too — without the
/// check, a case could report success in an environment where the path it
/// describes was never closed.
///
/// This is not a skip. The case still fails here, because the behavior it
/// covers genuinely went unverified.
#[cfg(unix)]
pub fn close_path(path: &Path) {
    set_fixture_mode(path, 0o000);
    let still_reaches = if path.is_dir() {
        std::fs::read_dir(path).is_ok()
    } else {
        std::fs::File::open(path).is_ok()
    };
    assert!(
        !still_reaches,
        "{} is mode 000 and this process still reads it, so the denied-path \
         case cannot be constructed here. A process holding CAP_DAC_OVERRIDE, \
         which uid 0 carries by default, is not denied by mode bits. Re-run \
         this case as an unprivileged user.",
        path.display()
    );
}

/// Restores `mode` on a path closed by `close_path`.
#[cfg(unix)]
pub fn reopen_path(path: &Path, mode: u32) {
    set_fixture_mode(path, mode);
}

#[cfg(unix)]
fn set_fixture_mode(path: &Path, mode: u32) {
    let mut permissions = std::fs::metadata(path)
        .expect("fixture path metadata")
        .permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut permissions, mode);
    std::fs::set_permissions(path, permissions).expect("set fixture path mode");
}

/// Extracts the exact source symbol's definition, independent of its linkage.
/// Ordinary callable definitions use public linkage under the shared ABI;
/// declarations and calls to the same symbol must not count as definitions.
pub fn emitted_function<'module>(module: &'module str, name: &str) -> &'module str {
    let symbol = format!(" @wf_{name}(");
    let function_start = module
        .match_indices(&symbol)
        .find_map(|(symbol_start, _)| {
            let line_start = module[..symbol_start]
                .rfind('\n')
                .map_or(0, |newline| newline + 1);
            module[line_start..symbol_start]
                .starts_with("define ")
                .then_some(line_start)
        })
        .unwrap_or_else(|| panic!("missing emitted function {name}"));
    let function_end = module[function_start..]
        .find("\n}\n\n")
        .map(|offset| function_start + offset + 3)
        .expect("source function definition must close");
    &module[function_start..function_end]
}

/// The definition that carries one source function's emitted body: the
/// function's own definition, or, for a result returned in registers, the
/// internal destination-form body its public entry calls
/// (compiler/src/backend/abi.rs). A check of what the body contains, or does
/// not contain, reads this definition, because the entry holds only the call.
pub fn emitted_body<'module>(module: &'module str, name: &str) -> &'module str {
    let body = format!("{name}.body");
    if module.contains(&format!(" @wf_{body}(")) {
        emitted_function(module, &body)
    } else {
        emitted_function(module, name)
    }
}

#[test]
fn emitted_function_selects_exact_definitions_across_ordinary_linkages() {
    for linkage in ["", "internal "] {
        let definition = format!(
            "define {linkage}i64 @wf_selected(i64 %value) {{\nentry:\n  ret i64 %value\n}}\n"
        );
        let module = format!(
            "declare i64 @wf_selected(i64)\n\ndefine i64 @wf_other() {{\nentry:\n  %result = call i64 @wf_selected(i64 1)\n  ret i64 %result\n}}\n\ndefine i64 @wf_selected_suffix() {{\nentry:\n  ret i64 0\n}}\n\n{definition}\n"
        );
        assert_eq!(emitted_function(&module, "selected"), definition);
    }
}

pub(super) fn read_program(name: &str) -> Vec<u8> {
    let path = corpus_directory().join(name);
    std::fs::read(&path).unwrap_or_else(|error| {
        panic!(
            "cannot read program corpus file {}: {error}",
            path.display()
        )
    })
}

fn corpus_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("compiler package must live directly under the repository root")
        .join("tests")
        .join("programs")
}
