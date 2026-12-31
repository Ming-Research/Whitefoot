//! Native runtime source assets used by the build driver.
//! These files are linked implementations, with no source-checking metadata.

/// Host-compiler optimization arguments for every Whitefoot executable.
///
/// One definition serves the driver executable and every test that links an
/// emitted module, so no path can silently link an unoptimized binary while
/// another links an optimized one. There is no writer-facing switch: the
/// optimization level cannot change which programs are accepted, discharge a
/// static source obligation, or insert a runtime proof fallback,
/// so no writer decision exists and the default shape is the only shape. The
/// level is provisional and may move once a measurement asks for it.
///
/// `-falign-functions=64` starts every function of the compiler-owned C
/// runtime on a 64-byte boundary, as the emitter's own definitions do, so a
/// change elsewhere in the image cannot move the runtime's code within those
/// lines (design/decisions/compiler/lowering/code-alignment.md). Clang ignores it for the emitted
/// module, which is LLVM input and carries its alignment in its own text.
pub const HOST_OPTIMIZATION_ARGUMENTS: &[&str] = &["-O2", "-falign-functions=64"];

/// The host libraries a link of an emitted module names, for the same
/// one-definition reason.
///
/// A Whitefoot module reaches libm without asking for it: the backend lowers a
/// rounding to `roundevenf` and a fused multiply-add to `fma`, and the host
/// optimizer is free to turn ordinary float arithmetic into another of that
/// library's entry points. Darwin serves those from the same library as
/// `write` and needs nothing said; an ELF host keeps them in `libm` and the
/// link fails with an undefined symbol. Naming the library on both hosts is
/// one link path instead of a per-target one, and on Darwin it resolves to a
/// stub that is already linked.
///
/// Every link that builds an executable from an emitted module belongs on this
/// constant rather than on its own library list — the shipped driver's, the
/// backend's linked-executable helper, the program-corpus harness, and the
/// conformance adapter all take it from here. A link that builds only
/// compiler-owned C units, such as the exhaustion floor fixture, reaches no
/// entry point the emitter chose and does not need it. A link that should have
/// named it and did not fails loudly with an undefined symbol on an ELF host;
/// it never changes a verdict or an outcome, which is why the shipped path is
/// the one this constant has to reach.
///
/// Found by running the program corpus on an x86-64 Linux runner in batch
/// 0090: `grayscale_pixels` and `feedback_controller` compile there and did
/// not link, in the shipped driver's own link path.
#[cfg(not(target_os = "windows"))]
pub const HOST_LINK_LIBRARIES: &[&str] = &["-lm"];

/// The Windows runtime uses Winsock and the shell's Unicode argument splitter.
#[cfg(target_os = "windows")]
pub const HOST_LINK_LIBRARIES: &[&str] = &["-lws2_32", "-lshell32"];

/// One embedded file, with the path quoted includes use from the staging root.
#[derive(Clone, Copy)]
pub struct RuntimeUnit {
    /// Location relative to the private staging directory.
    pub relative_path: &'static str,
    /// Embedded contents of the file.
    pub source: &'static str,
}

/// Common host arguments for native C and LLVM compilation.
#[cfg(not(target_os = "windows"))]
pub const RUNTIME_COMPILE_ARGUMENTS: &[&str] = &["-pthread"];
/// Common host arguments for native C and LLVM compilation.
#[cfg(target_os = "windows")]
pub const RUNTIME_COMPILE_ARGUMENTS: &[&str] = &[];

/// Include roots shared by runtime C translation units and their native callers.
pub fn runtime_include_arguments(command: &mut std::process::Command, root: &std::path::Path) {
    command
        .arg("-I")
        .arg(root)
        .arg("-I")
        .arg(root.join("completion"));
}

/// The arguments every compiler-owned runtime unit compiles with, for the
/// driver and for the tests that build the runtime: the C11 dialect the
/// repository checks, the host arguments, the sanitizer's, the stack probing
/// that [`crate::runtime_stack_probe_arguments`] names for this host (design
/// decision `runtime-c-units-carry-the-generated-probe-method`) and the
/// include roots under `root`. The optimization level is
/// [`HOST_OPTIMIZATION_ARGUMENTS`], which the module compiles with too.
pub fn runtime_unit_arguments(
    command: &mut std::process::Command,
    root: &std::path::Path,
    sanitizer: Option<crate::Sanitizer>,
    probe: &[&str],
) {
    // Clang's default is a GNU dialect, which predefines object-like macros
    // such as `linux` that a C11 source may use as an identifier.
    command
        .arg("-std=c11")
        .args(RUNTIME_COMPILE_ARGUMENTS)
        .args(sanitizer.map_or(&[][..], crate::Sanitizer::clang_arguments))
        .args(probe);
    runtime_include_arguments(command, root);
}

/// Clang's explicit input language for a runtime translation unit.
pub fn runtime_unit_language(name: &str) -> &'static str {
    if name.ends_with(".ll") { "ir" } else { "c" }
}

#[derive(Clone, Copy)]
enum RuntimeRole {
    Compile,
    Heap,
    Stage,
}

include!(concat!(env!("OUT_DIR"), "/runtime_units.rs"));

/// Files to stage and the ordered translation units for the host link.
pub fn runtime_build_files(needs_heap: bool) -> (Vec<RuntimeUnit>, Vec<&'static str>) {
    let mut staged = Vec::new();
    let mut compiled = Vec::new();
    for &(unit, posix, windows, role) in RUNTIME_FILES {
        if if cfg!(target_os = "windows") {
            windows
        } else {
            posix
        } {
            staged.push(unit);
            if matches!(role, RuntimeRole::Compile)
                || needs_heap && matches!(role, RuntimeRole::Heap)
            {
                compiled.push(unit.relative_path);
            }
        }
    }
    (staged, compiled)
}

/// The C representation of the ordinary prelude library and launcher values.
pub const ORDINARY_VALUES_HEADER: &str = include_str!("ordinary_values.h");
/// Ordinary native function definitions linked through the regular call ABI.
pub const ORDINARY_VALUES_SOURCE: &str = include_str!("ordinary_values.c");
/// Ordinary linked view definitions using the shared Whitefoot callable ABI.
pub const ORDINARY_VALUES_LLVM: &str = include_str!("ordinary_values.ll");
/// Counted libc allocation wrappers, linked only for emitted heap references.
pub const HEAP_SOURCE: &str = include_str!("heap.c");

/// True when this emitted module references the heap unit: an allocation
/// wrapper or the shared empty window header [TYPE-12] that it defines.
pub fn module_requires_heap_runtime(module: &str) -> bool {
    module.contains("@wf__heap_take(")
        || module.contains("@wf__heap_give(")
        || module.contains("@wf__heap_retake(")
        || module.contains("@wf__empty_window")
}

/// The finite completion core contract embedded in the compiler.
pub const COMPLETION_CONTRACT_HEADER: &str = include_str!("completion/contract.h");
/// The typed file-adapter contract embedded in the compiler.
pub const COMPLETION_FILE_ADAPTER_HEADER: &str = include_str!("completion/file_adapter.h");
/// The compiler-owned file-completion bridge contract embedded in the compiler.
pub const COMPLETION_BRIDGE_HEADER: &str = include_str!("completion/bridge.h");
/// The target-guarded Linux io_uring adapter contract embedded in the compiler.
pub const COMPLETION_LINUX_IO_URING_HEADER: &str = include_str!("completion/linux_io_uring.h");
/// The Windows IOCP ring's contract embedded in the compiler.
pub const COMPLETION_WINDOWS_IOCP_HEADER: &str = include_str!("completion/windows_iocp.h");
/// The typed file-adapter's POSIX leaf contract embedded in the compiler.
pub const COMPLETION_FILE_POSIX_HEADER: &str = include_str!("completion/file_posix.h");
/// The address vocabulary every socket engine shares, on every platform.
pub const COMPLETION_SOCKET_ADDRESS_HEADER: &str = include_str!("completion/socket_address.h");
/// The finite completion core implementation embedded in the compiler.
pub const COMPLETION_RUNTIME_SOURCE: &str = include_str!("completion/runtime.c");
/// The host's one wait set, which `runtime.c` and the file adapter sleep on.
pub const COMPLETION_WAIT_HOST_SOURCE: &str = include_str!("completion/wait_host.c");
/// Windows's one wait set, the twin of the above.
pub const COMPLETION_WAIT_WINDOWS_SOURCE: &str = include_str!("completion/wait_windows.c");
/// The typed file-adapter implementation embedded in the compiler.
pub const COMPLETION_FILE_ADAPTER_SOURCE: &str = include_str!("completion/file_adapter.c");
/// The file adapter's POSIX host leaf: one host call per request kind.
pub const COMPLETION_FILE_POSIX_SOURCE: &str = include_str!("completion/file_posix.c");
/// The file adapter's Windows host leaf, the twin of the above.
pub const COMPLETION_FILE_WINDOWS_SOURCE: &str = include_str!("completion/file_windows.c");
/// The invocation stop listener and host observers.
pub const COMPLETION_STOP_SIGNALS_SOURCE: &str = include_str!("completion/stop_signals.c");
/// The compiler-owned file-completion bridge embedded in the compiler.
pub const COMPLETION_BRIDGE_SOURCE: &str = include_str!("completion/bridge.c");
/// The target-guarded Linux io_uring adapter embedded in the compiler.
pub const COMPLETION_LINUX_IO_URING_SOURCE: &str = include_str!("completion/linux_io_uring.c");
/// The target-guarded Windows IOCP ring embedded in the compiler.
pub const COMPLETION_WINDOWS_IOCP_SOURCE: &str = include_str!("completion/windows_iocp.c");

/// The scheduler core's contract embedded in the compiler.
///
/// The ordinary linked library and worker thunks share the native runtime's
/// scheduler entry points; the current-stack core carries no managed stacks.
pub const SCHED_CORE_HEADER: &str = include_str!("sched/core.h");
/// The scheduler core embedded in the compiler.
pub const SCHED_CORE_SOURCE: &str = include_str!("sched/core.c");
/// The seven primitives the core reaches shared state through.
pub const SCHED_PRIM_HEADER: &str = include_str!("sched/prim.h");
/// The host's implementation of those primitives.
pub const SCHED_PRIM_HOST_SOURCE: &str = include_str!("sched/prim_host.c");
/// Windows's implementation of the same set, the twin of the above.
pub const SCHED_PRIM_WINDOWS_SOURCE: &str = include_str!("sched/prim_windows.c");
/// The platform layer over the core: its one instance, the startup policy and
/// the emitted module's `wf__par_*` ABI (design §7's platform layer).
pub const SCHED_ENTRY_HEADER: &str = include_str!("sched/entry.h");
/// That layer's implementation, which replaces `par_runtime.c`.
pub const SCHED_ENTRY_SOURCE: &str = include_str!("sched/entry.c");

/// The runtime's concurrent map: its interface, its implementation, and the
/// unit that compiles it in as keyed tables and key sets over the completion
/// runtime [SHARE-1].
pub const CONCURRENT_MAP_HEADER: &str = include_str!("concurrent_map.h");
/// The map's private layout, shared with the restricted image walker.
pub const CONCURRENT_MAP_LAYOUT_HEADER: &str = include_str!("concurrent_map_layout.h");
/// The concurrent map's implementation, which `keyed_table.c` includes.
pub const CONCURRENT_MAP_SOURCE: &str = include_str!("concurrent_map.c");
/// `keyed_table.c`, the emitted module's `wf__keyed_table_*`, `wf__table_*`,
/// `wf__key_set_*` and `wf__watch_table` ABI (`completion/bridge.h`).
pub const KEYED_TABLE_SOURCE: &str = include_str!("keyed_table.c");

/// Windows host primitives used by ordinary linked function definitions.
pub const WINDOWS_RUNTIME_HEADER: &str = include_str!("windows_runtime.h");
/// Windows implementations of those private host primitives.
pub const WINDOWS_RUNTIME_SOURCE: &str = include_str!("windows_runtime.c");

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether `source` calls or declares `name`: the identifier, not part of
    /// a longer one, followed by an opening parenthesis. Comments that use
    /// the word in prose are not calls.
    fn calls(source: &str, name: &str) -> bool {
        source.match_indices(name).any(|(start, _)| {
            let before = source[..start].chars().next_back();
            !before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                && source[start + name.len()..].trim_start().starts_with('(')
        })
    }

    fn without_heap_entry_points(source: &str) -> String {
        let mut remaining = source.to_owned();
        for (signature, allocator) in [
            ("void *wf__heap_take(uint64_t bytes) {", "malloc"),
            (
                "void *wf__heap_retake(void *block, uint64_t old_bytes, uint64_t new_bytes) {",
                "realloc",
            ),
            ("void wf__heap_give(void *block, uint64_t bytes) {", "free"),
        ] {
            let start = remaining.find(signature).expect("counted heap entry point");
            let end = start + remaining[start..].find("\n}\n").expect("function end") + 3;
            let body = &remaining[start..end];
            assert_eq!(body.matches(&format!("{allocator}(")).count(), 1);
            for forbidden in [
                "malloc",
                "calloc",
                "realloc",
                "free",
                "aligned_alloc",
                "posix_memalign",
            ] {
                if forbidden != allocator {
                    assert!(!calls(body, forbidden), "{signature} calls {forbidden}");
                }
            }
            remaining.replace_range(start..end, "");
        }
        remaining
    }

    /// Every unconditional unit must remain allocator-free [STOR-8, MOD-9].
    /// Only the optional heap unit may call libc's allocator; Windows keeps
    /// its descriptor registry's separate host-heap API.
    #[test]
    fn runtime_allocator_calls_are_confined_to_counted_entry_points() {
        for &(
            RuntimeUnit {
                relative_path: name,
                source,
            },
            _,
            _,
            _,
        ) in RUNTIME_FILES
        {
            let remaining;
            let source = if name == "heap.c" {
                remaining = without_heap_entry_points(source);
                remaining.as_str()
            } else {
                source
            };
            for allocator in [
                "malloc",
                "calloc",
                "realloc",
                "free",
                "aligned_alloc",
                "posix_memalign",
            ] {
                assert!(!calls(source, allocator), "{name} calls {allocator}");
            }
            let host_heap = ["HeapAlloc", "HeapReAlloc", "HeapFree"]
                .into_iter()
                .filter(|host| calls(source, host))
                .count();
            if name == "windows_runtime.c" {
                assert_eq!(
                    source.matches("HeapAlloc(").count() + source.matches("HeapReAlloc(").count(),
                    2,
                    "the descriptor registry is the one growing host-heap table"
                );
            } else {
                assert_eq!(host_heap, 0, "{name} uses the host heap");
            }
        }
        // A forbidden call beside either allowed body remains visible.
        let injected = format!("{HEAP_SOURCE}\nvoid bad(void) {{ free(0); }}");
        assert!(calls(&without_heap_entry_points(&injected), "free"));
        assert!(calls("  p = malloc (n);", "malloc"));
        assert!(calls("call void @free(ptr %p)", "free"));
        assert!(!calls("a lock-free queue", "free"));
    }
}
