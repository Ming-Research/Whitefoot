#![allow(clippy::panic)]

// Retired with [STOR-4]: the `arenas` module's three tests all had the
// region-tied bump extent as their subject - `arena_new`, the `{ ptr, i8 }`
// arena node's layout qualification and `malloc` size expression, the
// `region 'r { .. }` block, and the `stor4-pos-arena-confined` conformance
// case the last of them read. v0.60 has no regions, no arenas and no [BLK-2]
// reservation, and that conformance case left the corpus with the rule. The
// successor is ordinary `Slots` storage built by the construction functions
// [OP-13] over the one heap [STOR-8]: a `Box` cell's own layout qualification
// and emission belong with the other storage shapes, and a frame-resident
// constant-capacity `Slots` [TYPE-9] needs no reservation of its own.
mod arithmetic_obligations;
mod arrays;
mod base64;
mod checked_division;
mod cleanup_helpers;
mod cleanup_inventory;
mod completion;
mod containers;
/// The §9.1 cost census, every case of which compiles `wfgrep`.
mod cost_shape;
mod counted_ranges;
mod decision_cell;
mod deterministic_target;
mod division_obligations;
mod effect_attributes;
mod enumeration_records;
mod executable_runner;
mod exhaustion;
mod float_conversion;
mod floating;
mod frames;
mod frozen;
mod generics;
mod heap_alignment;
mod heap_programs;
pub(crate) mod indexed_reductions;
mod integer_absolute;
mod integer_conversion;
mod integer_extended;
mod integer_negation;
mod large_value_semantics;
mod large_values;
mod layout_transfers;
mod loop_split;
mod match_dispatch;
mod owned_places;
mod parallel;
/// Union-laid-out payload enums (compiler/payload-enum-layout).
mod payload_enums;
mod phases;
/// Range references over the three storage origins [REF-4, TYPE-12], and the
/// compute kernels that take a range of work.
///
/// This module was `slices`. `Slice<T>` and `MutSlice<T>` are not types in
/// v0.60 - [REF-4]'s `&[T]` is a reference kind admitted only in parameter
/// position - so the name went with them, and four of its tests went with the
/// rules [VIEW-1], [VIEW-4] and [VIEW-6] gave them. Each retirement is
/// recorded beside the tests that replace it inside the module.
mod ranges;
mod read_through;
mod value_equality;
mod wake;
// Retired with [OWN-6] and [OWN-14]: the `reborrows` module's four tests all
// had the reborrow as their subject - a callee taking `&uniq 'r T` and
// returning `&uniq 'r target^`, the child chain through a `box<u64>`
// field, and the test-only reborrow-extension checker entry
// `emit_reborrow_extension` the last of them read. v0.60 has no permission
// markers, no region parameters and no loan extension: [REF-1] makes a
// reference a local name for a path and a step below it another path, so
// there is nothing to reborrow and nothing to emit, and [REF-3] refuses a
// returned reference outright with the restructuring `return an index and let
// the caller form the reference`. The write-back these cases observed is
// [EFF-5]'s substituted `writes` through an ordinary `&T` parameter, covered
// by `owned_places` and by the `references` semantic suite; the `replace`
// exchange they used is [SET-1] with [WIN-3]'s disposition, or [OP-11]'s
// `swap`.
mod paged;
mod reinterpret;
mod requires;
mod resource_enums;
mod result_abi;
mod shared_environment;
mod shared_maps;
mod stack_ledger;
mod storage_alias;
mod system;
mod tail_calls;
mod target_frame;
mod test_clock;
mod unused_references;
/// [TYPE-9]'s storage shapes and the cell as the backend emits them: their
/// construction [OP-13], target qualification [STOR-6, OP-9] and
/// compiler-derived release [STOR-3, WIN-3].
///
/// This module was `buffers`. The `buffer<T>` storage class and its
/// `buffer_new` / `buffer_vacant` heads have no v0.60 spelling, and two of its
/// tests retired with the fallible store take [BLK-2] and the vacant run;
/// each retirement is recorded inside the module.
mod windows;
// Runtime source-claim tests were retired with the source-claim instruction:
// proofs are checked before lowering, so no backend latch or IR-mutation
// path exists for them. Resource-record latch coverage remains in `exhaustion`.

use std::collections::HashMap;
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, LazyLock, Mutex, OnceLock};

use crate::lexer::{LexLimits, LexOutcome, lex};
use crate::{
    COMPLETION_BRIDGE_HEADER, COMPLETION_BRIDGE_SOURCE,
    COMPLETION_CONTRACT_HEADER, COMPLETION_FILE_ADAPTER_HEADER, COMPLETION_FILE_ADAPTER_SOURCE,
    COMPLETION_FILE_POSIX_HEADER, COMPLETION_FILE_POSIX_SOURCE, COMPLETION_LINUX_IO_URING_HEADER,
    COMPLETION_LINUX_IO_URING_SOURCE, COMPLETION_RUNTIME_SOURCE, COMPLETION_SOCKET_ADDRESS_HEADER,
    COMPLETION_WAIT_HOST_SOURCE, COMPLETION_WINDOWS_IOCP_HEADER, CanonicalLimits, CanonicalOutcome,
    FLOOR_RUNTIME_SOURCE, FinalizeLimits, FinalizeOutcome, HOST_LINK_LIBRARIES,
    HOST_OPTIMIZATION_ARGUMENTS, ORDINARY_VALUES_HEADER, ORDINARY_VALUES_LLVM,
    ORDINARY_VALUES_SOURCE, OverlapLowering, ParseLimits, ParseOutcome, ResolutionOutcome,
    SCHED_CORE_HEADER, SCHED_CORE_SOURCE, SCHED_ENTRY_HEADER, SCHED_ENTRY_SOURCE,
    SCHED_PRIM_HEADER, SCHED_PRIM_HOST_SOURCE, SemanticOutcome, SourceBundle, SourceInput,
    SourceLimits, TerminalLimits, TerminalOutcome, WINDOWS_RUNTIME_HEADER, audit_canonical,
    check_semantics_arithmetic_obligations, check_semantics_division_obligations,
    classify_terminals, compile as compile_program, emit_llvm, finalize, lower_checked,
    module_requires_parallel_runtime, parse, resolve,
};

/// Runs a program these tests compiled as `Command::output` does, but as an
/// owned test process (`compiler/tests/support/process.rs`) that is stopped
/// after `PROGRAM_DEADLINE` and then answers `TimedOut`, so a program that
/// never finishes fails its own test instead of holding the suite.
pub(super) trait BoundedOutput {
    fn bounded_output(&mut self) -> std::io::Result<Output>;
}

impl BoundedOutput for Command {
    fn bounded_output(&mut self) -> std::io::Result<Output> {
        crate::native_test_support::output_within(
            self,
            crate::native_test_support::PROGRAM_DEADLINE,
        )
    }
}

const SOURCE_LIMITS: SourceLimits = SourceLimits {
    max_sources: 1_024,
    max_logical_path_bytes: 128,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_binding_bytes: 1_048_576,
};

const LEX_LIMITS: LexLimits = LexLimits {
    max_sources: 1_024,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_token_bytes: 16_384,
    max_tokens: 131_072,
    max_lexemes: 262_144,
};

const PARSE_LIMITS: ParseLimits = ParseLimits {
    max_work: 8_000_000,
    max_tasks: 131_072,
    max_frames: 8_192,
    max_elements: 262_144,
};

const FINALIZE_LIMITS: FinalizeLimits = FinalizeLimits {
    max_work: 8_000_000,
    max_roots: 131_072,
    max_shape_tasks: 131_072,
    max_nodes: 131_072,
    max_child_edges: 131_072,
    max_terminals: 131_072,
    max_sources: 1_024,
};

const CANONICAL_LIMITS: CanonicalLimits = CanonicalLimits {
    max_work: 8_000_000,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_gaps: 131_072,
    max_path_components: 8_192,
};

static NEXT_TEST: AtomicU64 = AtomicU64::new(0);

/// The shipped default compilation, with ordinary overlap actualization off.
///
/// It is also the only *non-outlined* reference on the parallel path. Every
/// comparison that links one emitted module two ways has a defect in the
/// lowering itself on both sides and cannot see it; emitting one source both
/// ways and byte-comparing the two programs is what makes an overlap's
/// "changes nothing observable" claim a statement about the lowering rather
/// than about the linker.
fn emit(source: &[u8]) -> String {
    emit_lowered(source, OverlapLowering::Off)
}

/// [`emit`] with the [PAR-1 candidate] overlap lowering switched on, which is
/// what `whitefootc --par --par-call-grain off` compiles.
fn emit_with_overlap(source: &[u8]) -> String {
    emit_lowered(source, OverlapLowering::On)
}

/// The developer-channel permission ledger of one source, compiled the way
/// `whitefootc --par --par-call-grain off --par-ledger` compiles it.
///
/// It carries the judgment's own lines, which are the same with or without
/// `--par`, and after them the lines this lowering added about what it
/// actualized — which only a compilation that asked for actualization has.
fn compile_permission_ledger(source: &[u8]) -> Vec<String> {
    let inputs = [SourceInput::new("test.wf", source)];
    let (_, ledger) = crate::compile_with_permission_ledger(
        &inputs,
        crate::CompilerLimits::default(),
        OverlapLowering::On,
    )
    .expect("the ledger source must compile");
    ledger
}

/// The shared front half: check `source`, then lower and emit it under one
/// named overlap-lowering choice.
fn emit_lowered(source: &[u8], overlap: OverlapLowering) -> String {
    let inputs = [SourceInput::new("test.wf", source)];
    crate::compile_with_overlap(&inputs, crate::CompilerLimits::default(), overlap)
        .expect("ordinary compiler and executable builder must emit")
        .into_string()
}

/// [`emit`] through the test-only checker entry that forces the
/// arithmetic-mode dissolution switch on [OP-17, DER-1], so the emitted
/// module of the v0.31 candidate judgment can be compared against the
/// default v0.30 emission of the same source.
fn emit_arithmetic_obligations(source: &[u8]) -> String {
    let inputs = [SourceInput::new("test.wf", source)];
    let bundle = SourceBundle::with_prelude(&inputs, SOURCE_LIMITS).expect("valid test bundle");
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("backend test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        crate::ACTIVE_KERNEL_SPEC_HASH,
        TerminalLimits {
            max_tokens: LEX_LIMITS.max_tokens,
        },
    ) else {
        panic!("backend test source must classify");
    };
    let ParseOutcome::Complete(parsed) = parse(classified, PARSE_LIMITS) else {
        panic!("backend test source must parse");
    };
    let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
        panic!("backend test source must finalize");
    };
    let CanonicalOutcome::Complete(canonical) = audit_canonical(*finalized, CANONICAL_LIMITS)
    else {
        panic!("backend test source must be canonical");
    };
    let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
        panic!("backend test source must resolve");
    };
    let SemanticOutcome::Complete(checked) = check_semantics_arithmetic_obligations(&resolved)
    else {
        panic!("backend test source must check under the arithmetic switch");
    };
    assert!(
        checked
            .data
            .functions
            .iter()
            .filter(|function| function.name == "main")
            .all(|function| function.requirements.is_empty()),
        "the test build caller must discharge every selected precondition"
    );
    let ir = lower_checked(*checked, OverlapLowering::Off).expect("checked program must lower");
    let mut llvm = emit_llvm(&ir)
        .expect("lowered program must emit")
        .into_string();
    llvm.push_str(
        &crate::driver::launcher::render(&ir, "main")
            .expect("ordinary test launcher")
            .render(),
    );
    llvm
}

/// [`emit`] through the test-only checker entry that forces the division
/// dissolution switch on [OP-17, DER-1]. The shipped switch is on too, so this
/// entry emits from the same judgment as [`emit`] and records which judgment
/// its callers mean.
fn emit_division_obligations(source: &[u8]) -> String {
    let inputs = [SourceInput::new("test.wf", source)];
    let bundle = SourceBundle::with_prelude(&inputs, SOURCE_LIMITS).expect("valid test bundle");
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("backend test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        crate::ACTIVE_KERNEL_SPEC_HASH,
        TerminalLimits {
            max_tokens: LEX_LIMITS.max_tokens,
        },
    ) else {
        panic!("backend test source must classify");
    };
    let ParseOutcome::Complete(parsed) = parse(classified, PARSE_LIMITS) else {
        panic!("backend test source must parse");
    };
    let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
        panic!("backend test source must finalize");
    };
    let CanonicalOutcome::Complete(canonical) = audit_canonical(*finalized, CANONICAL_LIMITS)
    else {
        panic!("backend test source must be canonical");
    };
    let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
        panic!("backend test source must resolve");
    };
    let SemanticOutcome::Complete(checked) = check_semantics_division_obligations(&resolved) else {
        panic!("backend test source must check under the division switch");
    };
    assert!(
        checked
            .data
            .functions
            .iter()
            .filter(|function| function.name == "main")
            .all(|function| function.requirements.is_empty()),
        "the test build caller must discharge every selected precondition"
    );
    let ir = lower_checked(*checked, OverlapLowering::Off).expect("checked program must lower");
    let mut llvm = emit_llvm(&ir)
        .expect("lowered program must emit")
        .into_string();
    llvm.push_str(
        &crate::driver::launcher::render(&ir, "main")
            .expect("ordinary test launcher")
            .render(),
    );
    llvm
}

fn compile(source: &[u8]) -> String {
    compile_sources(&[("test.wf", source)])
}

/// What `LlvmModule::host_text` promises: the complete text without its
/// developer-ledger lines (`; lock:`, `; dispatch:`) and with every other line
/// as it is. Returns how many ledger lines the complete text has, so that a
/// caller can show its source reaches the ledger at all.
fn assert_host_text_omits_only_ledger_lines(module: &crate::LlvmModule) -> usize {
    let is_ledger = |line: &str| {
        line.starts_with(crate::LOCK_LEDGER_PREFIX)
            || line.starts_with(crate::DISPATCH_LEDGER_PREFIX)
    };
    let complete = module.as_str();
    let expected: String = complete
        .split_inclusive('\n')
        .filter(|line| !is_ledger(line))
        .collect();
    let host = module.host_text();
    assert!(
        host == expected,
        "the host text is the complete text without its ledger lines"
    );
    complete
        .split_inclusive('\n')
        .filter(|line| is_ledger(line))
        .count()
}

// `emit_reborrow_extension` retired with the `reborrows` module above: it was
// the test-only entry for the [OWN-6, OWN-14] reborrow-extension checker, and
// v0.60 has no loan extension for a second checker entry to name. The ordinary
// `emit` is the only judgment left for a reference-carrying source.

/// Compiles a source that must be rejected, returning the failure for rule
/// and detail assertions.
fn compile_rejection(source: &[u8]) -> crate::CompilationFailure {
    let inputs = [SourceInput::new("test.wf", source)];
    compile_program(&inputs, crate::CompilerLimits::default()).expect_err("source must be rejected")
}

fn compile_sources(sources: &[(&str, &[u8])]) -> String {
    let inputs = sources
        .iter()
        .map(|(path, source)| SourceInput::new(path, source))
        .collect::<Vec<_>>();
    crate::native_test_support::timed("whitefoot-compile", || {
        compile_program(&inputs, crate::CompilerLimits::default())
            .expect("normal compiler pipeline must emit")
            .into_string()
    })
}

fn compile_and_run(llvm: &str) -> std::process::Output {
    compile_and_run_with(llvm, &[])
}

/// Creates one fresh directory for a test's own artifacts.
fn test_directory() -> PathBuf {
    let sequence = NEXT_TEST.fetch_add(1, Ordering::Relaxed);
    let directory = std::env::temp_dir().join(format!(
        "whitefoot-backend-test-{}-{sequence}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).expect("unique backend test directory");
    directory
}

/// Links one emitted module into an executable inside `directory`.
fn build_executable(llvm: &str, directory: &Path) -> PathBuf {
    build_linked_executable(llvm, None, &[], directory)
}

type ScriptedObjectKey = (&'static str, Vec<String>);
type ScriptedObjectSlot = Arc<OnceLock<Arc<[u8]>>>;

/// Identical scripted units share object bytes within the test process.
/// The embedded sources and headers, resolved clang and compile options
/// are fixed. A unit with a custom body uses its own fresh build.
#[derive(Default)]
struct ScriptedRuntimeObjects(Mutex<HashMap<ScriptedObjectKey, ScriptedObjectSlot>>);

impl ScriptedRuntimeObjects {
    fn get_or_compile(
        &self,
        name: &'static str,
        defines: &[String],
        compile: impl FnOnce() -> Vec<u8>,
    ) -> Arc<[u8]> {
        let slot = Arc::clone(
            self.0
                .lock()
                .expect("lock scripted objects")
                .entry((name, defines.to_vec()))
                .or_default(),
        );
        Arc::clone(slot.get_or_init(|| compile().into()))
    }
}

#[test]
fn scripted_runtime_objects_share_only_successful_identical_compiles() {
    use std::sync::Barrier;
    use std::sync::atomic::AtomicU8;

    let objects = ScriptedRuntimeObjects::default();
    let defines = ["FIRST=1".to_owned(), "SECOND=2".to_owned()];
    let reversed = [defines[1].clone(), defines[0].clone()];
    let compile_count = AtomicU8::new(0);
    let compile = || vec![compile_count.fetch_add(1, Ordering::Relaxed)];
    let together = Barrier::new(2);
    let (first, second) = std::thread::scope(|scope| {
        let request = || {
            together.wait();
            objects.get_or_compile("sched/core.c", &defines, compile)
        };
        let worker = scope.spawn(request);
        (request(), worker.join().expect("second object request"))
    });
    assert!(
        Arc::ptr_eq(&first, &second),
        "identical requests share the object"
    );
    assert_eq!(compile_count.load(Ordering::Relaxed), 1);
    assert_eq!(
        &*objects.get_or_compile("other/core.c", &defines, compile),
        &[1]
    );
    assert_eq!(
        &*objects.get_or_compile("sched/core.c", &reversed, compile),
        &[2]
    );
    assert!(
        std::panic::catch_unwind(|| {
            objects.get_or_compile("failed.c", &defines, || panic!("failed compile"))
        })
        .is_err()
    );
    assert_eq!(
        &*objects.get_or_compile("failed.c", &defines, compile),
        &[3]
    );
    assert_eq!(compile_count.load(Ordering::Relaxed), 4);
}

#[test]
fn scripted_library_bodies_stay_local_to_each_link() {
    let llvm = r#"
declare i32 @wf_test_scripted_body()
declare i32 @wf__floor_run(i32, ptr)
define i32 @main(i32 %argc, ptr %argv) {
  %status = call i32 @wf__floor_run(i32 %argc, ptr %argv)
  ret i32 %status
}
define i32 @wf__main_body(i32 %argc, ptr %argv) {
  %status = call i32 @wf_test_scripted_body()
  ret i32 %status
}
"#;
    // Empty definitions share the object table with every other scripted test
    // that interposes only the library body, so the units are built once.
    for value in [17, 39] {
        let directory = test_directory();
        let fixture = format!("int wf_test_scripted_body(void) {{ return {value}; }}");
        let executable = build_linked_executable_with_library_fixture(
            llvm,
            None,
            &[],
            &[],
            &fixture,
            &directory,
        );
        let contents: Vec<_> = directory
            .read_dir()
            .expect("list the native test directory")
            .map(|entry| entry.expect("read a native test artifact").path())
            .collect();
        assert_eq!(
            contents.as_slice(),
            std::slice::from_ref(&executable),
            "staged inputs are removed"
        );
        let output = Command::new(executable)
            .bounded_output()
            .expect("run the linked scripted body");
        std::fs::remove_dir_all(directory).expect("remove scripted body test directory");
        assert_eq!(output.status.code(), Some(value), "{output:?}");
    }
}

fn compile_scripted_runtime_object(
    name: &str,
    directory: &Path,
    defines: &[String],
    object: &Path,
) -> Vec<u8> {
    let mut command = clang();
    command.arg("-std=c11");
    for define in defines {
        command.arg(format!("-D{define}"));
    }
    #[allow(
        clippy::disallowed_methods,
        reason = "host toolchain, not a test program"
    )]
    let output = command
        .arg("-pthread")
        .arg("-I")
        .arg(directory)
        .arg("-I")
        .arg(directory.join("completion"))
        .arg("-x")
        .arg(if name.ends_with(".ll") { "ir" } else { "c" })
        .arg(directory.join(name))
        .args(HOST_OPTIMIZATION_ARGUMENTS)
        .arg("-c")
        .arg("-o")
        .arg(object)
        .output()
        .expect("compile scripted runtime unit");
    assert!(
        output.status.success(),
        "clang rejected scripted runtime unit {name}:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    std::fs::read(object).expect("read scripted runtime object")
}

fn append_runtime_units_with_library_defines(
    command: &mut Command,
    directory: &Path,
    defines: &[String],
    library_defines: &[String],
    library_fixture: &str,
    needs_heap: bool,
) -> Vec<PathBuf> {
    static OBJECTS: LazyLock<ScriptedRuntimeObjects> =
        LazyLock::new(ScriptedRuntimeObjects::default);

    let units = [
        ("heap.c", crate::HEAP_SOURCE),
        ("ordinary_values.h", ORDINARY_VALUES_HEADER),
        ("ordinary_values.c", ORDINARY_VALUES_SOURCE),
        ("ordinary_values.ll", ORDINARY_VALUES_LLVM),
        ("sched/core.h", SCHED_CORE_HEADER),
        ("sched/prim.h", SCHED_PRIM_HEADER),
        ("sched/entry.h", SCHED_ENTRY_HEADER),
        ("sched/core.c", SCHED_CORE_SOURCE),
        ("sched/prim_host.c", SCHED_PRIM_HOST_SOURCE),
        ("sched/entry.c", SCHED_ENTRY_SOURCE),
        ("completion/contract.h", COMPLETION_CONTRACT_HEADER),
        ("completion/file_adapter.h", COMPLETION_FILE_ADAPTER_HEADER),
        ("completion/bridge.h", COMPLETION_BRIDGE_HEADER),
        ("completion/file_posix.h", COMPLETION_FILE_POSIX_HEADER),
        (
            "completion/socket_address.h",
            COMPLETION_SOCKET_ADDRESS_HEADER,
        ),
        (
            "completion/linux_io_uring.h",
            COMPLETION_LINUX_IO_URING_HEADER,
        ),
        ("completion/windows_iocp.h", COMPLETION_WINDOWS_IOCP_HEADER),
        ("windows_runtime.h", WINDOWS_RUNTIME_HEADER),
        ("completion/completion_runtime.c", COMPLETION_RUNTIME_SOURCE),
        ("completion/wait_host.c", COMPLETION_WAIT_HOST_SOURCE),
        ("completion/file_adapter.c", COMPLETION_FILE_ADAPTER_SOURCE),
        ("completion/file_posix.c", COMPLETION_FILE_POSIX_SOURCE),
        ("completion/completion_bridge.c", COMPLETION_BRIDGE_SOURCE),
        (
            "completion/stop_signals.c",
            crate::COMPLETION_STOP_SIGNALS_SOURCE,
        ),
        (
            "completion/linux_io_uring.c",
            COMPLETION_LINUX_IO_URING_SOURCE,
        ),
        ("concurrent_map.h", crate::CONCURRENT_MAP_HEADER),
        ("concurrent_map_layout.h", crate::CONCURRENT_MAP_LAYOUT_HEADER),
        ("concurrent_map.c", crate::CONCURRENT_MAP_SOURCE),
        ("keyed_table.c", crate::KEYED_TABLE_SOURCE),
    ];
    std::fs::create_dir_all(directory.join("completion")).expect("stage completion directory");
    std::fs::create_dir_all(directory.join("sched")).expect("stage scheduler directory");
    for (name, source) in units {
        let fixture_source = (name == "ordinary_values.c" && !library_fixture.is_empty())
            .then(|| format!("{source}\n{library_fixture}\n"));
        std::fs::write(directory.join(name), fixture_source.as_deref().unwrap_or(source))
            .expect("write ordinary library unit");
    }
    let custom_library = !library_defines.is_empty() || !library_fixture.is_empty();
    let mut artifacts: Vec<_> = units
        .into_iter()
        .map(|(name, _)| directory.join(name))
        .collect();
    command
        .arg("-I")
        .arg(directory)
        .arg("-I")
        .arg(directory.join("completion"));
    for (name, _) in units {
        // `keyed_table.c` compiles the concurrent map in, as its host.
        if name.ends_with(".h")
            || name == "concurrent_map.c"
            || (name == "heap.c" && !needs_heap)
            || (name == "ordinary_values.c" && custom_library)
        {
            continue;
        }
        let object = directory.join(format!("{name}.o"));
        let bytes = OBJECTS.get_or_compile(name, defines, || {
            compile_scripted_runtime_object(name, directory, defines, &object)
        });
        std::fs::write(&object, &bytes).expect("stage scripted runtime object");
        command.arg("-x").arg("none").arg(&object);
        artifacts.push(object);
    }
    if custom_library {
        // A scripted linked body interposes this library translation unit's
        // private dependencies. The WF module and native engine stay unchanged.
        let mut library = clang();
        library
            .arg("-std=c11")
            .arg("-c")
            .arg("-I")
            .arg(directory)
            .args(HOST_OPTIMIZATION_ARGUMENTS);
        for define in library_defines {
            library.arg(format!("-D{define}"));
        }
        let object = directory.join("ordinary_values.o");
        #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
        let reached = library
            .arg(directory.join("ordinary_values.c"))
            .arg("-o")
            .arg(&object)
            .output()
            .expect("compile scripted library body");
        assert!(
            reached.status.success(),
            "{}",
            String::from_utf8_lossy(&reached.stderr)
        );
        command.arg("-x").arg("none").arg(&object);
        artifacts.push(object);
    }
    artifacts
}

/// Links one emitted module, optionally with one host translation unit, into
/// an executable inside `directory`.
///
/// The same ordinary emitted module links against the host's own facilities,
/// or an explicit test unit supplies scripted native facility results.
///
/// `defines` reaches the compiler-owned C units only, through the same
/// facility-substitution macros `compiler/Makefile` uses for the completion
/// harness. It changes which host call one adapter reaches, never the emitted
/// module and never the adapter's own logic, so a case that scripts a
/// facility still observes the shipped decoder over the bytes that facility
/// left behind.
fn build_linked_executable(
    llvm: &str,
    host: Option<&str>,
    defines: &[String],
    directory: &Path,
) -> PathBuf {
    build_linked_executable_with_library_defines(llvm, host, defines, &[], directory)
}

pub(super) fn build_linked_executable_with_library_defines(
    llvm: &str,
    host: Option<&str>,
    defines: &[String],
    library_defines: &[String],
    directory: &Path,
) -> PathBuf {
    build_linked_executable_with_library_fixture(llvm, host, defines, library_defines, "", directory)
}

/// Appends a test-only fixture to the staged ordinary library translation unit,
/// so its call sites receive exactly the runtime's facility substitutions.
pub(super) fn build_linked_executable_with_library_fixture(
    llvm: &str,
    host: Option<&str>,
    defines: &[String],
    library_defines: &[String],
    library_fixture: &str,
    directory: &Path,
) -> PathBuf {
    crate::native_test_support::timed("native-build", || {
        build_linked_executable_inner(
            llvm,
            host,
            defines,
            library_defines,
            library_fixture,
            directory,
        )
        .unwrap_or_else(|failure| panic!("{failure}"))
    })
}

fn build_linked_executable_inner(
    llvm: &str,
    host: Option<&str>,
    defines: &[String],
    library_defines: &[String],
    library_fixture: &str,
    directory: &Path,
) -> Result<PathBuf, String> {
    // A supplied host caller can run a checked library with another signature.
    if host.is_none() {
        crate::require_executable_runner(llvm)?;
    }
    let module = directory.join("program.ll");
    let executable = directory.join("program");
    let verification = crate::verify_llvm(directory, "program", llvm)
        .map_err(|error| format!("could not run LLVM verification: {error}"))?;
    if !verification.status.success() {
        return Err(format!(
            "LLVM verification failed:\n{}",
            String::from_utf8_lossy(&verification.stderr)
        ));
    }
    std::fs::remove_file(directory.join("program.verified.ll"))
        .expect("remove verifier output before native link");
    let mut command = clang_link();
    // The dialect the driver names, for the same reason: a test link must not
    // compile the compiler-owned C units in a dialect the shipped one does not.
    command.arg("-std=c11");
    for define in defines {
        command.arg(format!("-D{define}"));
    }
    command.arg("-x").arg("ir").arg(&module);
    let host_unit = host.map(|source| {
        let path = directory.join("host.c");
        std::fs::write(&path, source).expect("write deterministic host unit");
        path
    });
    if let Some(path) = host_unit.as_ref() {
        command.arg("-x").arg("c").arg(path);
    }
    // The exhaustion floor joins every link, exactly as the driver links it:
    // every program can run out of stack, so a test program dies the way a
    // shipped one does.
    command.arg("-pthread");
    // Every executable links the ordinary library and its private runtime
    // dependencies, using the same build inputs as the driver. Source
    // classification never selects a second linkage or callable ABI.
    let mut staged_units = Vec::new();
    let needs_heap = crate::module_requires_heap_runtime(llvm)
        || host.into_iter().chain([library_fixture]).any(|source| {
            source.contains("wf__heap_take(")
                || source.contains("wf__heap_give(")
                || source.contains("wf__heap_retake(")
                || source.contains("wf__empty_window")
        });
    if defines.is_empty() && library_defines.is_empty() && library_fixture.is_empty() {
        // These inputs and options are immutable for this test executable.
        // Keep each program and observer fresh, but compile the ordinary
        // library once. Macro-interposed cases use their own object table.
        let (sources, objects) = crate::native_test_support::append_runtime_objects(
            &mut command,
            directory,
            Some("c11"),
            None,
            needs_heap,
        );
        staged_units.extend(sources);
        staged_units.extend(objects);
    } else {
        let floor_unit = directory.join("wf_floor.c");
        std::fs::write(&floor_unit, FLOOR_RUNTIME_SOURCE).expect("write the floor runtime");
        command.arg("-x").arg("c").arg(&floor_unit);
        staged_units.push(floor_unit);
        staged_units.extend(append_runtime_units_with_library_defines(
            &mut command,
            directory,
            defines,
            library_defines,
            library_fixture,
            needs_heap,
        ));
    }
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let compile = command
        .args(HOST_OPTIMIZATION_ARGUMENTS)
        .args(HOST_LINK_LIBRARIES)
        .arg("-o")
        .arg(&executable)
        .output()
        .expect("invoke host clang");
    if !compile.status.success() {
        return Err(format!(
            "clang link failed:\n{}",
            String::from_utf8_lossy(&compile.stderr)
        ));
    }
    std::fs::remove_file(&module).expect("remove backend test module");
    if let Some(path) = host_unit {
        std::fs::remove_file(path).expect("remove deterministic host unit");
    }
    for path in staged_units {
        std::fs::remove_file(path).expect("remove native runtime build input");
    }
    for staged in ["completion", "sched"] {
        std::fs::remove_dir(directory.join(staged)).expect("remove staged runtime directory");
    }
    Ok(executable)
}

#[test]
fn backend_link_rejects_invalid_llvm_before_codegen() {
    const MODULE: &str = "define i32 @wf_test_value(i1 %condition, i32 %input) {
entry:
  br i1 %condition, label %calculate, label %join
calculate:
  %value = add i32 %input, 1
  br label %join
join:
  ret i32 %result
}
";
    const HOST: &str = "#include <stdbool.h>\n\
        extern int wf_test_value(bool, int);\n\
        int wf__main_body(int argc, char **argv) { return wf_test_value(true, 0) != 1; }\n\
        int main(void) { return wf__main_body(0, 0); }";

    let directory = test_directory();
    let valid = MODULE.replace(
        "  ret i32 %result",
        "  %result = phi i32 [ 0, %entry ], [ %value, %calculate ]\n  ret i32 %result",
    );
    build_linked_executable_inner(&valid, Some(HOST), &[], &[], "", &directory)
        .expect("link the valid module");
    let invalid = MODULE.replace("%result", "%value");
    let error = build_linked_executable_inner(&invalid, Some(HOST), &[], &[], "", &directory)
        .expect_err("refuse a value whose definition does not dominate its use");
    std::fs::remove_dir_all(&directory).expect("remove backend test directory");
    assert!(error.contains("LLVM verification failed"), "{error}");
    assert!(error.contains("does not dominate all uses"), "{error}");
}

#[test]
fn backend_link_reports_unresolved_host_symbol() {
    const HOST: &str = "extern int wf_missing_backend_test_symbol(void);\n\
        int wf__main_body(int argc, char **argv) { return wf_missing_backend_test_symbol(); }\n\
        int main(void) { return wf__main_body(0, 0); }";
    const TRAILER: &str = "; trailing LLVM input that would hide the linker diagnostic in CI\n";
    let mut module = String::from("define void @wf_present_backend_test_symbol() { ret void }\n");
    module.push_str(&TRAILER.repeat(2048));

    let directory = test_directory();
    let error = build_linked_executable_inner(&module, Some(HOST), &[], &[], "", &directory)
        .expect_err("the valid host caller references a symbol missing from the link");
    std::fs::remove_dir_all(&directory).expect("remove backend test directory");
    assert!(error.contains("clang link failed"), "{error}");
    assert!(error.contains("wf_missing_backend_test_symbol"), "{error}");
    assert!(error.contains("undefined") || error.contains("unresolved"), "{error}");
    assert!(
        !error.contains(TRAILER.trim()),
        "link failure dumped the LLVM module"
    );
}

/// Runs one emitted module with exact argument bytes.
///
/// The bytes are passed as raw `OsStr`s so a test can hand the program an
/// argument that is not valid text [HOST-1].
pub(crate) fn compile_and_run_with(llvm: &str, arguments: &[&[u8]]) -> std::process::Output {
    compile_link_and_run(llvm, None, arguments)
}

/// Runs one emitted module, optionally linked against one host translation
/// unit.
fn compile_link_and_run(
    llvm: &str,
    host: Option<&str>,
    arguments: &[&[u8]],
) -> std::process::Output {
    let directory = test_directory();
    let executable = build_linked_executable(llvm, host, &[], &directory);
    let output = crate::native_test_support::timed("native-run", || {
        Command::new(&executable)
            .args(
                arguments
                    .iter()
                    .map(|bytes| std::ffi::OsStr::from_bytes(bytes)),
            )
            .bounded_output()
            .expect("run backend test executable")
    });
    std::fs::remove_file(&executable).expect("remove backend test executable");
    std::fs::remove_dir(&directory).expect("remove backend test directory");
    output
}

/// Runs one emitted module linked against one host translation unit and one
/// set of facility-substitution definitions, inside a directory of its own.
///
/// The program's working directory is the test's own directory rather than
/// the test runner's, because a case reaching this helper may end a program
/// at the trusted-computing-base defect arm and a host that writes a core
/// file writes it into the working directory of the process that died. The
/// directory is therefore removed whole rather than file by file.
fn compile_link_and_run_with(
    llvm: &str,
    host: Option<&str>,
    defines: &[String],
    arguments: &[&[u8]],
) -> std::process::Output {
    let directory = test_directory();
    let executable = build_linked_executable(llvm, host, defines, &directory);
    let output = crate::native_test_support::timed("native-run", || {
        Command::new(&executable)
            .current_dir(&directory)
            .args(
                arguments
                    .iter()
                    .map(|bytes| std::ffi::OsStr::from_bytes(bytes)),
            )
            .bounded_output()
            .expect("run backend test executable")
    });
    std::fs::remove_dir_all(&directory).expect("remove backend test directory");
    output
}

/// A clang command for compiling, started as the compiler starts one: through
/// the toolchain resolved for the running test binary, so a test binary placed
/// in an installed package compiles with that package's clang.
fn clang() -> Command {
    crate::resolved_toolchain()
        .expect("resolved toolchain")
        .command()
}

/// A clang command for linking, started as the compiler starts one.
fn clang_link() -> Command {
    crate::resolved_toolchain()
        .expect("resolved toolchain")
        .link_command()
}

/// Returns the module as the host optimizer leaves it at the shipped level.
fn host_optimized_module(llvm: &str) -> String {
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let mut child = clang()
        .arg("-x")
        .arg("ir")
        .arg("-")
        .args(HOST_OPTIMIZATION_ARGUMENTS)
        .arg("-S")
        .arg("-emit-llvm")
        .arg("-o")
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("invoke host clang");
    child
        .stdin
        .take()
        .expect("clang stdin must be available")
        .write_all(llvm.as_bytes())
        .expect("send module to host clang");
    let output = child.wait_with_output().expect("wait for host clang");
    if !output.status.success() {
        panic!(
            "clang rejected emitted LLVM:\n{}\n{llvm}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    String::from_utf8(output.stdout).expect("optimized module is UTF-8")
}

/// Returns the definition of the program's entry inside one optimized module.
///
/// This is `@wf__main_body`, not `@main`. Since the exhaustion floor landed,
/// `@main` keeps the host's entry signature and does one thing — hand the
/// program to the floor runtime, which runs it on a stack the compiler sized.
/// The bootstrap, the inputs, and the call into the program all live in the
/// body, so the body is what every check about the entry's shape reads. The
/// caller's assertions are unchanged by the move; only where they look is.
fn optimized_main(module: &str) -> &str {
    let start = module
        .match_indices(" @wf__main_body(")
        .find_map(|(symbol_start, _)| {
            let line_start = module[..symbol_start]
                .rfind('\n')
                .map_or(0, |newline| newline + 1);
            module[line_start..symbol_start]
                .starts_with("define")
                .then_some(line_start)
        })
        .expect("optimized module must still define the entry body");
    let end = module[start..]
        .find("\n}\n")
        .map(|offset| start + offset + 2)
        .expect("main definition must close");
    &module[start..end]
}

/// The LLVM type name the emitter gives the nominal whose stable spelling is
/// `spelling`: `Name` for a root-module declaration, `a.b.Name` for one of
/// module `pkg::a::b`, then its arguments [MOD-8].
pub(super) fn nominal_type(spelling: &str) -> String {
    format!("%wf.t.{}", link_name(spelling))
}

/// The LLVM global the emitter gives the constant named `spelling` [MOD-8].
pub(super) fn constant_global(spelling: &str) -> String {
    format!("@.wf_const.{}", link_name(spelling))
}

fn link_name(spelling: &str) -> String {
    crate::spec::sha256::digest(spelling.as_bytes())[..8]
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn emitted_function<'module>(module: &'module str, name: &str) -> &'module str {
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
/// (compiler/src/backend/abi.rs), in the internal environment form of a
/// recursive group's member where it has one
/// (compiler/recursive-environment).
fn emitted_body<'module>(module: &'module str, name: &str) -> &'module str {
    for candidate in [
        format!("_env_{name}.body"),
        format!("_env_{name}"),
        format!("{name}.body"),
    ] {
        if module.contains(&format!(" @wf_{candidate}(")) {
            return emitted_function(module, &candidate);
        }
    }
    emitted_function(module, name)
}

/// The first-class aggregate type one emitted definition returns in
/// registers (compiler/src/backend/abi.rs), checked against its expected
/// scalar fields independently of the module's nominal numbering.
fn register_result_type<'function>(
    module: &str,
    function: &'function str,
    fields: &[&str],
) -> &'function str {
    let (result_type, _) = function
        .strip_prefix("define ")
        .and_then(|header| header.split_once(" @"))
        .expect("an emitted definition header");
    assert!(
        result_type.starts_with("%wf.t"),
        "the result returns as its named aggregate: {result_type}"
    );
    assert!(
        module.contains(&format!("{result_type} = type {{ {} }}", fields.join(", "))),
        "the returned aggregate has the expected scalar layout: {result_type}"
    );
    result_type
}

/// These fixtures construct every variant of a result with scalar fields.
/// Check the typed `%wf.result` construction and field writes independently
/// of a preliminary whole-aggregate store or the module's nominal numbering.
/// `function` is the definition that constructs the result, as
/// [`emitted_body`] finds it, and `%wf.result` is its destination.
fn assert_scalar_result_fields(module: &str, function: &str, fields: &[&str]) {
    let mut initialized = vec![false; fields.len()];
    for line in function.lines() {
        let Some((address, operation)) = line.trim().split_once(" = ") else {
            continue;
        };
        let Some(projection) = operation.strip_prefix("getelementptr inbounds ") else {
            continue;
        };
        let Some((result_type, field)) = projection.split_once(", ptr %wf.result, i32 0, i32 ")
        else {
            continue;
        };
        assert!(
            module.contains(&format!("{result_type} = type {{ {} }}", fields.join(", "))),
            "the result destination has the expected scalar layout: {line}"
        );
        let field = field.parse::<usize>().expect("result field ordinal");
        let field_type = fields.get(field).expect("declared result field");
        assert!(
            function.lines().any(|store| {
                store.trim().starts_with(&format!("store {field_type} "))
                    && store.ends_with(&format!(", ptr {address}"))
            }),
            "the selected result field is initialized: {line}"
        );
        initialized[field] = true;
    }
    assert!(
        initialized.iter().all(|field| *field),
        "the fixture writes the tag and every variant's scalar payload: {initialized:?}"
    );
}

/// One monomorphized instance of a compiler-owned [PRE-1] record.
///
/// Those records are emitted as ordinary out-of-line bodies, one per instance
/// (compiler/prelude-records), so the storage a construction row allocates and
/// the descriptor words a window row writes are in the row's own definition
/// rather than at the call.
fn emitted_prelude_row<'module>(module: &'module str, row: &str) -> &'module str {
    let symbol = format!(" @wf_{row}$instance$");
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
        .unwrap_or_else(|| panic!("missing emitted prelude row {row}"));
    let function_end = module[function_start..]
        .find("\n}\n\n")
        .map(|offset| function_start + offset + 3)
        .expect("prelude row definition must close");
    &module[function_start..function_end]
}

fn emitted_drop_ids(function: &str) -> Vec<u32> {
    function
        .lines()
        .filter_map(|line| line.strip_prefix("  ; drop %v"))
        .map(|ordinal| ordinal.parse().expect("drop value must have an ordinal"))
        .collect()
}

#[test]
fn nominal_lowering_keeps_selected_tag_widths_and_initialized_payloads() {
    let source = br#"enum Flag {
  Off();
  On();
}

enum Payload {
  Empty();
  Value(number: i32);
  Wide(first: u64, last: u8);
}

fn empty_payload() -> result: Payload pure {
  return Payload::Empty();
}

fn number_payload() -> result: Payload pure {
  return Payload::Value(number: 42_i32);
}

fn wide_payload() -> result: Payload pure {
  return Payload::Wide(first: 511_u64, last: 127_u8);
}

enum Compact {
  Blank();
  Short(number: i32);
  Long(word: u64);
}

fn short_compact() -> result: Compact pure {
  return Compact::Short(number: 17_i32);
}

fn long_compact() -> result: Compact pure {
  return Compact::Long(word: 1023_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  let flag = Flag::On();
  match flag {
    Off() => {
      return std::process::exit_status(code: 1_u8);
    }
    On() => {
    }
  }
  let payload = number_payload();
  match payload {
    Empty() => {
      return std::process::exit_status(code: 2_u8);
    }
    Value(number: value) => {
      if value != 42_i32 {
        return std::process::exit_status(code: 3_u8);
      }
    }
    Wide(first: first_word, last: last_byte) => {
      return std::process::exit_status(code: 4_u8);
    }
  }
  match empty_payload() {
    Empty() => {
    }
    Value(number: value) => {
      return std::process::exit_status(code: 5_u8);
    }
    Wide(first: first_word, last: last_byte) => {
      return std::process::exit_status(code: 6_u8);
    }
  }
  match wide_payload() {
    Empty() => {
      return std::process::exit_status(code: 7_u8);
    }
    Value(number: value) => {
      return std::process::exit_status(code: 8_u8);
    }
    Wide(first: first_word, last: last_byte) => {
      if first_word != 511_u64 {
        return std::process::exit_status(code: 9_u8);
      }
      if last_byte != 127_u8 {
        return std::process::exit_status(code: 10_u8);
      }
    }
  }
  match short_compact() {
    Blank() => {
      return std::process::exit_status(code: 11_u8);
    }
    Short(number: value) => {
      if value != 17_i32 {
        return std::process::exit_status(code: 12_u8);
      }
    }
    Long(word: value) => {
      return std::process::exit_status(code: 13_u8);
    }
  }
  match long_compact() {
    Blank() => {
      return std::process::exit_status(code: 14_u8);
    }
    Short(number: value) => {
      return std::process::exit_status(code: 15_u8);
    }
    Long(word: value) => {
      if value != 1023_u64 {
        return std::process::exit_status(code: 16_u8);
      }
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let llvm = emit(source);
    assert!(llvm.contains("switch i1"));
    assert!(llvm.contains("switch i8"));
    // compiler/payload-enum-layout: `Payload`'s product, the tag and four
    // payload leaves, does not return in registers, so it is a union of
    // variant views; `Compact`'s tag and two leaves do, so it keeps the
    // product of the tag and every variant's fields.
    let payload = nominal_type("Payload");
    let compact = nominal_type("Compact");
    assert!(
        llvm.lines().any(|line| {
            line.starts_with(&format!("{payload} = type {{ i32, ["))
                && line.contains(" x i8], [0 x ")
        }),
        "{llvm}"
    );
    assert!(
        llvm.contains(&format!("{compact} = type {{ i8, i32, i64 }}")),
        "{llvm}"
    );
    // The address one `getelementptr inbounds` into `ty` at `field` defines.
    let field_address = |body: &'_ str, ty: &str, field: usize| -> Option<String> {
        body.lines().find_map(|line| {
            let (address, operation) = line.trim().split_once(" = ")?;
            (operation.starts_with(&format!("getelementptr inbounds {ty}, ptr "))
                && operation.ends_with(&format!(", i32 0, i32 {field}")))
            .then(|| address.to_owned())
        })
    };
    // Every constructor initializes the complete result, then stores its
    // tag at field 0 and each selected payload field with its own type.
    // Payload's union has three common padding bytes after its byte tag;
    // Compact's register-returned product keeps its byte tag store.
    let initialized = |body: &str, ty: &str, tag: u32, prefix_width: u8, fields: &[(String, &str)]| {
        assert!(
            body.contains(&format!("store {ty} zeroinitializer, ptr %wf.result")),
            "the baseline constructor initializes the complete result: {body}"
        );
        assert!(!body.contains("poison"), "{body}");
        assert!(!body.contains("undef"), "{body}");
        let tag_address = field_address(body, ty, 0).expect("the tag has a destination at field 0");
        assert!(
            body.lines()
                .any(|line| line.trim() == format!("store i{prefix_width} {tag}, ptr {tag_address}")),
            "the tag uses the expected union prefix or product leaf width: {body}"
        );
        for (address, field_type) in fields {
            assert!(
                body.lines().any(|line| {
                    line.trim().starts_with(&format!("store {field_type} "))
                        && line.ends_with(&format!(", ptr {address}"))
                }),
                "each selected payload field is initialized: {body}"
            );
        }
    };
    let union_constructors: [(&str, u32, &[&str]); 3] = [
        ("empty_payload", 0, &[]),
        ("number_payload", 1, &["i32"]),
        ("wide_payload", 2, &["i64", "i8"]),
    ];
    for (name, tag, field_types) in union_constructors {
        let body = emitted_function(&llvm, name);
        // The value type is addressed only at its tag; the selected
        // variant's fields are addressed through that variant's view, and no
        // other variant's view is touched.
        assert!(
            body.lines()
                .filter(|line| line.contains(&format!("getelementptr inbounds {payload}, ptr ")))
                .all(|line| line.ends_with(", i32 0, i32 0")),
            "{body}"
        );
        for other in (0..3).filter(|other| *other != tag) {
            assert!(!body.contains(&format!("{payload}.v{other},")), "{body}");
        }
        let view = format!("{payload}.v{tag}");
        let fields: Vec<(String, &str)> = field_types
            .iter()
            .enumerate()
            .map(|(index, field_type)| {
                let address = field_address(body, &view, index + 1)
                    .expect("each selected payload field has a destination in its view");
                (address, *field_type)
            })
            .collect();
        initialized(body, &payload, tag, 32, &fields);
    }
    // A register-returned product is constructed by its destination-form
    // body, each selected field at its flattened position after the tag and
    // every earlier variant's fields.
    let product_constructors: [(&str, u32, usize, &str); 2] = [
        ("short_compact", 1, 1, "i32"),
        ("long_compact", 2, 2, "i64"),
    ];
    for (name, tag, selected, field_type) in product_constructors {
        let body = emitted_body(&llvm, name);
        for field in (1..3).filter(|field| *field != selected) {
            assert!(
                field_address(body, &compact, field).is_none(),
                "only selected fields receive writes after aggregate initialization: {body}"
            );
        }
        let address = field_address(body, &compact, selected)
            .expect("each selected payload field has a destination");
        initialized(body, &compact, tag, 8, &[(address, field_type)]);
    }
    // compiler/backend-facts: a match's default is unreachable, since every
    // enum value carries a declared tag.
    let defaults: Vec<&str> = llvm
        .lines()
        .zip(llvm.lines().skip(1))
        .filter(|(label, _)| label.starts_with("invalid.tag.b"))
        .map(|(_, body)| body.trim())
        .collect();
    assert!(!defaults.is_empty(), "{llvm}");
    assert!(
        defaults.iter().all(|body| *body == "unreachable"),
        "{defaults:?}"
    );
    assert!(!llvm.contains(&format!("{} = type", nominal_type("Flag"))));
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn checked_affine_cleanup_survives_lowering_and_emission() {
    let source = br#"nocopy struct Cell {
  value: i32;
}

struct Inner {
  selected: Cell;
  sibling: Cell;
}

struct Outer {
  inner: Inner;
  sibling: Cell;
}

enum Holder {
  Held(cell: Cell);
  Empty();
}

fn make() -> result: Cell pure {
  let cell = Cell(value: 1_i32);
  return move cell;
}

fn cleanup() -> result: unit pure {
  make();
  let first = Cell(value: 2_i32);
  let second = Cell(value: 3_i32);
  let selected = Cell(value: 4_i32);
  let inner_sibling = Cell(value: 5_i32);
  let inner = Inner(selected: move selected, sibling: move inner_sibling);
  let outer_sibling = Cell(value: 6_i32);
  let outer = Outer(inner: move inner, sibling: move outer_sibling);
  let taken = move outer.inner.selected;
  return unit;
}

fn cleanup_match(value: Holder, flag: Bool) -> result: i32 pure {
  match move value {
    Held(cell: item) => {
    }
    Empty() => {
    }
  }
  let selected = if flag {
    let temporary = Cell(value: 7_i32);
    give 1_i32;
  } else {
    give 0_i32;
  }
  return selected;
}

fn main() -> status: std::process::ExitStatus pure {
  cleanup();
  let cell = Cell(value: 8_i32);
  let holder = Holder::Held(cell: move cell);
  let flag = True();
  cleanup_match(value: move holder, flag: flag);
  return std::process::exit_status(code: 0_u8);
}
"#;
    let llvm = emit(source);
    // `Cell` returns in registers, so `make`'s moves and drops are in its
    // destination-form body (compiler/src/backend/abi.rs).
    assert!(emitted_drop_ids(emitted_body(&llvm, "make")).is_empty());

    let cleanup = emitted_function(&llvm, "cleanup");
    let cleanup_drops = emitted_drop_ids(cleanup);
    assert_eq!(cleanup_drops.len(), 6);
    assert!(cleanup_drops[3] > cleanup_drops[4]);
    assert!(cleanup_drops[4] > cleanup_drops[5]);
    assert!(cleanup.contains("; ownership-consuming projection"));

    let cleanup_match = emitted_function(&llvm, "cleanup_match");
    assert_eq!(emitted_drop_ids(cleanup_match).len(), 2);

    let output = compile_and_run(&llvm);
    assert!(output.status.success());
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn copy_place_set_executes_for_root_and_nested_struct_fields() {
    let source = br#"struct Inner {
  value: i32;
}

struct Outer {
  inner: Inner;
  other: i32;
}

fn exercise(flag: Bool) -> status: std::process::ExitStatus pure {
  let number = 1_i32;
  let inner = Inner(value: 2_i32);
  let outer = Outer(inner: inner, other: 7_i32);
  if flag {
    set number = 42_i32;
    set outer.inner.value = number;
  } else {
    set number = 9_i32;
    set outer.inner.value = number;
  }
  let observed = outer.inner.value;
  if observed != 42_i32 {
    return std::process::exit_status(code: 1_u8);
  }
  let preserved = outer.other;
  let selected = if flag {
    set number = 43_i32;
    give number;
  } else {
    set number = 10_i32;
    give number;
  }
  if selected != 43_i32 {
    return std::process::exit_status(code: 3_u8);
  }
  let number_gap = number -wrap 43_i32;
  let status_value = preserved +wrap number_gap;
  let status_code = cvt.wrap::<i32, u8>(status_value);
  return std::process::exit_status(code: status_code);
}

fn main() -> status: std::process::ExitStatus pure {
  let chosen = True();
  return exercise(flag: chosen);
}
"#;
    // `exercise` takes the branch selector as its parameter, so both
    // assignment branches and both value-if arms are emitted and joined. Its
    // exit status is the untouched sibling field `outer.other` plus the root
    // local's distance from 43 after the value-if, which the harness
    // compares with the constructed 7, so a wrong joined `number` moves it.
    let llvm = emit(source);
    let exercise = emitted_function(&llvm, "exercise");
    assert!(exercise.contains(" = phi i32 "));
    assert!(exercise.contains(&format!(
        "store {} zeroinitializer, ptr ",
        nominal_type("Outer")
    )));
    assert!(exercise.contains(&format!(
        "store {} zeroinitializer, ptr ",
        nominal_type("Inner")
    )));
    let mut value_addresses = Vec::new();
    for line in exercise.lines() {
        let Some((address, operation)) = line.trim().split_once(" = ") else {
            continue;
        };
        let selects_value = operation.starts_with(&format!(
            "getelementptr inbounds {}, ptr ",
            nominal_type("Inner")
        )) && operation.ends_with(", i32 0, i32 0");
        let aliases_value = operation
            .strip_prefix("getelementptr i8, ptr ")
            .and_then(|tail| tail.strip_suffix(", i64 0"))
            .is_some_and(|base| value_addresses.contains(&base));
        if selects_value || aliases_value {
            value_addresses.push(address);
        }
    }
    let value_stores = exercise
        .lines()
        .filter(|line| {
            line.trim().starts_with("store i32 ")
                && line
                    .split_once(", ptr ")
                    .is_some_and(|(_, address)| value_addresses.contains(&address))
        })
        .count();
    assert_eq!(
        value_stores, 3,
        "the Inner.value constructor and both assignment branches store their scalar field"
    );

    let output = compile_and_run(&llvm);
    assert_eq!(output.status.code(), Some(7), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

/// [OP-17] bare exact arithmetic is rejected when its domain is refuted; there
/// is no implicit runtime fallback.
#[test]
fn bare_infix_overflow_is_a_static_op2_rejection() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let hi = 2147483647_i32;
  let one = 1_i32;
  let overflowed = hi + one;
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = compile_rejection(source);
    assert_eq!(failure.rule_id(), Some("OP-17"));
    assert!(failure.detail().contains("hi +defined one"));
}

#[test]
fn conformance_loop_accumulators_have_ssa_phi_nodes() {
    for source in [
        include_bytes!("../../../tests/conformance/cases/gram6-pos-no-operators.wf").as_slice(),
        include_bytes!("../../../tests/conformance/cases/own1-pos-tagonly-copy.wf").as_slice(),
        include_bytes!("../../../tests/conformance/cases/type2-pos-twostate-enum-i1.wf").as_slice(),
    ] {
        let llvm = compile(source);
        let main = emitted_function(&llvm, "main");
        assert!(main.contains(" = phi "));
    }
}

#[test]
fn result_values_checked_arithmetic_and_propagation_execute_through_host_llvm() {
    let source = br#"enum StepError {
  Failed();
}

struct Pair {
  left: i32;
  right: i32;
}

struct Envelope {
  result: Result<i32, StepError>;
  residue: Pair;
}

fn step(value: i32) -> result: Result<i32, StepError> pure {
  if value < 0_i32 {
    let error = StepError::Failed();
    return Err<i32, StepError>(error: error);
  } else {
    return Ok<i32, StepError>(value: value);
  }
}

fn forward(value: i32) -> result: Result<i64, StepError> pure {
  let result = step(value: value);
  let accepted = propagate result;
  return Ok<i64, StepError>(value: 42_i64);
}

fn forward_field(value: i32) -> result: Result<i64, StepError> pure {
  let result = step(value: value);
  let residue = Pair(left: 1_i32, right: 2_i32);
  let envelope = Envelope(result: result, residue: residue);
  let accepted = propagate envelope.result;
  return Ok<i64, StepError>(value: 42_i64);
}

fn make_pair() -> result: Result<Pair, StepError> pure {
  let pair = Pair(left: 20_i32, right: 22_i32);
  return Ok<Pair, StepError>(value: pair);
}

fn main() -> status: std::process::ExitStatus pure {
  let arithmetic_result = 2147483647_i32 +checked 1_i32;
  match arithmetic_result {
    Ok(value: sum) => {
      return std::process::exit_status(code: 1_u8);
    }
    Err(error: overflow) => {
    }
  }
  let subtract_result = 0_u8 -checked 1_u8;
  match subtract_result {
    Ok(value: difference) => {
      return std::process::exit_status(code: 2_u8);
    }
    Err(error: underflow) => {
    }
  }
  let success = forward(value: 7_i32);
  match success {
    Ok(value: answer) => {
      if answer != 42_i64 {
        return std::process::exit_status(code: 5_u8);
      }
    }
    Err(error: failure_error) => {
      return std::process::exit_status(code: 6_u8);
    }
  }
  let failure = forward(value: -1_i32);
  match failure {
    Ok(value: unexpected) => {
      return std::process::exit_status(code: 7_u8);
    }
    Err(error: forwarded_error) => {
    }
  }
  let field_success = forward_field(value: 7_i32);
  match field_success {
    Ok(value: field_answer) => {
      if field_answer != 42_i64 {
        return std::process::exit_status(code: 8_u8);
      }
    }
    Err(error: field_failure) => {
      return std::process::exit_status(code: 9_u8);
    }
  }
  let field_failure = forward_field(value: -1_i32);
  match field_failure {
    Ok(value: field_unexpected) => {
      return std::process::exit_status(code: 10_u8);
    }
    Err(error: field_forwarded_error) => {
    }
  }
  let pair_result = make_pair();
  match pair_result {
    Ok(value: pair) => {
      let total = pair.left +wrap pair.right;
      if total != 42_i32 {
        return std::process::exit_status(code: 11_u8);
      }
    }
    Err(error: pair_error) => {
      return std::process::exit_status(code: 12_u8);
    }
  }
  let multiply_result = 6_i16 *checked 7_i16;
  match multiply_result {
    Ok(value: product) => {
      let product_code = cvt::<i16, u8>(product);
      return std::process::exit_status(code: product_code);
    }
    Err(error: product_error) => {
      return std::process::exit_status(code: 4_u8);
    }
  }
}
"#;
    let llvm = compile(source);
    assert!(llvm.contains("@llvm.sadd.with.overflow.i32"));
    assert!(llvm.contains("@llvm.usub.with.overflow.i8"));
    assert!(llvm.contains("@llvm.smul.with.overflow.i16"));
    let output = compile_and_run(&llvm);
    // The last step returns the checked product `6 * 7` as the exit status;
    // every earlier failure returns a code from 1 to 12.
    assert_eq!(output.status.code(), Some(42), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn integer_overflow_has_no_op2_runtime_record_path() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let hi = 127_i8;
  let one = 1_i8;
  let overflow = hi + one;
  return std::process::exit_status(code: 0_u8);
}
"#;
    let failure = compile_rejection(source);
    assert_eq!(failure.rule_id(), Some("OP-17"));
    assert!(failure.detail().contains("hi +defined one"));
}
