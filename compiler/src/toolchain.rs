//! Host LLVM forms, discovered when the compiler runs rather than when it is built.
//!
//! A released compiler can run on a host whose clang accepts different forms
//! from the build host's clang. Probe the same executable the driver uses,
//! once on the first request for emission facts in each process.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

mod resolution;
pub use resolution::{Toolchain, resolved_toolchain};

/// The source-build default retained by native test helpers.
/// Production commands use [`resolved_toolchain`] instead.
pub const fn clang_executable() -> &'static str {
    if cfg!(target_os = "windows") {
        "clang"
    } else {
        "/usr/bin/clang"
    }
}

/// LLVM forms accepted by the clang on the running compiler's host.
#[derive(Clone, Copy)]
pub(crate) struct ToolchainFacts {
    pub(crate) preserve_none: bool,
    /// The host's x86-64 backend honors `"no_callee_saved_registers"` on both
    /// a definition and the calls into it, so that a private
    /// `preserve_nonecc` function using RBP as a scratch register saves
    /// nothing while the entry function around the chain still preserves it
    /// (decision `dispatch-parts-save-no-rbp-where-the-host-honors-it`). Always
    /// false off x86-64.
    pub(crate) no_callee_saved_registers: bool,
    pub(crate) no_capture_attribute: &'static str,
    pub(crate) coro_end_result: &'static str,
    pub(crate) darwin_stack_probe_helper: bool,
}

impl ToolchainFacts {
    /// The call prefix matching the result type probed on this host at run time.
    pub(crate) fn coro_end_call(&self) -> &'static str {
        if self.coro_end_result == "void" {
            "call void"
        } else {
            "%wf.coro.end = call i1"
        }
    }

    fn probe(toolchain: &Toolchain) -> Result<Self, String> {
        if toolchain.packaged {
            // A failed loader/version launch is not evidence that a newer
            // optional LLVM spelling is unsupported.
            toolchain.cache_identity()?;
        }
        let conservative = Self {
            preserve_none: false,
            no_callee_saved_registers: false,
            no_capture_attribute: "nocapture",
            coro_end_result: "i1",
            darwin_stack_probe_helper: false,
        };
        let directory = match ProbeDirectory::new() {
            Ok(directory) => directory,
            Err(error) if toolchain.packaged => {
                return Err(format!(
                    "cannot create the bundled clang capability-probe directory: {error}"
                ));
            }
            Err(_) => return Ok(conservative),
        };
        let required = |result: io::Result<bool>, name: &str| match result {
            Ok(accepted) => Ok(accepted),
            Err(error) if toolchain.packaged => Err(format!(
                "cannot run bundled clang capability probe {name} with {}: {error}",
                toolchain.clang().display()
            )),
            Err(_) => Ok(false),
        };
        let preserve_none = required(
            preserve_none_supported(toolchain, &directory.0),
            "preserve_nonecc",
        )?;
        Ok(Self {
            preserve_none,
            // Only an x86-64 backend reads the attribute, and only a
            // convention that keeps RBP callee-saved needs it.
            no_callee_saved_registers: cfg!(target_arch = "x86_64")
                && preserve_none
                && required(
                    no_callee_saved_registers_supported(toolchain, &directory.0),
                    "no_callee_saved_registers",
                )?,
            no_capture_attribute: if required(
                no_capture_supported(toolchain, &directory.0),
                "captures(none)",
            )? {
                "captures(none)"
            } else {
                "nocapture"
            },
            coro_end_result: if required(
                coro_end_void_supported(toolchain, &directory.0),
                "llvm.coro.end",
            )? {
                "void"
            } else {
                "i1"
            },
            // Other hosts keep their existing attribute and run no additional
            // command. Unknown support on Darwin retains inline page probing.
            darwin_stack_probe_helper: {
                #[cfg(target_os = "macos")]
                {
                    required(
                        darwin_stack_probe_helper_supported(toolchain, &directory.0),
                        "__chkstk_darwin",
                    )?
                }
                #[cfg(not(target_os = "macos"))]
                {
                    false
                }
            },
        })
    }
}

fn probed_facts() -> Result<&'static ToolchainFacts, String> {
    static FACTS: OnceLock<Result<ToolchainFacts, String>> = OnceLock::new();
    FACTS
        .get_or_init(|| ToolchainFacts::probe(resolved_toolchain()?))
        .as_ref()
        .map_err(Clone::clone)
}

/// Settle resolution and probes before any emission reads the infallible facts.
/// Source builds retain their conservative probe-launch fallback; packaged
/// resolution, scratch and launch errors stop with a toolchain diagnostic.
#[doc(hidden)]
pub fn prepare_toolchain() -> Result<(), String> {
    probed_facts().map(|_| ())
}

/// The clang arguments that give every definition of the runtime's own C
/// units the stack-probing method the emitted definitions carry: the target's
/// record and, on Darwin, the helper capability this host's clang was probed
/// for (`TargetLayout::runtime_stack_probe_arguments`). Reading the probed
/// facts prepares the toolchain, so a packaged-mode failure is returned.
#[doc(hidden)]
pub fn runtime_stack_probe_arguments() -> Result<&'static [&'static str], String> {
    let facts = probed_facts()?;
    let target = crate::target::TargetLayout::host()
        .map_err(|failure| format!("the host target has no stack probe record: {failure:?}"))?;
    Ok(target.runtime_stack_probe_arguments(facts.darwin_stack_probe_helper))
}

/// Internal invariant: every production path prepares before reading facts.
///
/// `backend::emitter::emit_module` prepares before its stack attributes and
/// the private `FunctionEmitter` read reference/environment attributes or
/// coroutine forms. `frames::frame_runtime_declarations` is visible only to
/// that emitter module and is called only from `emit_module`.
/// `handler_words::prepare_dispatch_layout` prepares before its private
/// `census` constructs a `FunctionEmitter` and calls `plan_dispatch`, which
/// reaches the private `dispatch::convention`. `FunctionEmitter::new` is
/// private to the emitter and has no other production construction path.
///
/// `driver::build_module_entry_for_emission` prepares before reading facts for
/// the entry-module cache key. The driver's `compile_selected` reaches the
/// two prepared backend entries above; target-neutral lowering reads no facts.
/// Each preparation propagates failure before these reads, and the shared
/// `OnceLock` retains that result, so packaged failures never reach the expect.
pub(crate) fn facts() -> &'static ToolchainFacts {
    probed_facts().expect("emission must check prepare_toolchain before accessing LLVM facts")
}

/// Owns only a freshly created directory. The process ID separates concurrent
/// compiler processes; the sequence also avoids stale directories after PID
/// reuse and separates the tests' scratch modules from the runtime probes.
struct ProbeDirectory(PathBuf);

impl ProbeDirectory {
    fn new() -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let sequence = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "whitefoot-toolchain-{}-{sequence}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
    }
}

impl Drop for ProbeDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The result type of `llvm.coro.end` in the host toolchain, probed at run
/// time (compiler/backend-facts): `i1` until LLVM changed it to `void`. A
/// module that calls the newer form is verified by the clang `whitefootc`
/// runs, without generating code: the verifier checks the
/// intrinsic's type at a call, while some versions accept a bare declaration
/// of either form (Apple clang 21), and a call outside a coroutine can crash
/// code generation. Verification is requested explicitly, since release
/// builds of clang 18 to 20 skip it on IR input by default.
fn coro_end_void_supported(toolchain: &Toolchain, directory: &Path) -> io::Result<bool> {
    let probe = directory.join("coro_end_probe.ll");
    fs::write(
        &probe,
        "declare void @llvm.coro.end(ptr, i1, token)\n\n\
         define void @probe() {\n  \
         call void @llvm.coro.end(ptr null, i1 false, token none)\n  ret void\n}\n",
    )?;
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let accepted = toolchain
        .command()
        .args([
            "-x",
            "ir",
            "-S",
            "-emit-llvm",
            "-fverify-intermediate-code",
            "-o",
        ])
        .arg(directory.join("coro_end_probe.verified.ll"))
        .arg(&probe)
        .output()?;
    probe_status(toolchain, accepted.status)
}

/// Whether the host toolchain probed at run time accepts a
/// guaranteed tail call between functions of the calling convention without
/// callee-saved registers (compiler/match-dispatch-lowering).
///
/// LLVM 19 added the convention, and no version is pinned, so it is probed:
/// a two-function module with the convention and a `musttail` call between
/// them is handed to the assembler `whitefootc` runs. Where it is refused,
/// or no assembler can be run, the lowering uses the C convention.
fn preserve_none_supported(toolchain: &Toolchain, directory: &Path) -> io::Result<bool> {
    let probe = directory.join("preserve_none_probe.ll");
    fs::write(
        &probe,
        "define internal preserve_nonecc i64 @q(i64 %a) {\n  ret i64 %a\n}\n\n\
         define preserve_nonecc i64 @p(i64 %a) {\n  \
         %r = musttail call preserve_nonecc i64 @q(i64 %a)\n  ret i64 %r\n}\n",
    )?;
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let accepted = toolchain
        .command()
        .args(["-x", "ir", "-c", "-o"])
        .arg(directory.join("preserve_none_probe.o"))
        .arg(&probe)
        .output()?;
    probe_status(toolchain, accepted.status)
}

/// The private dispatch ABI of the parts, which the probe below models: an
/// always-inlined dispatcher whose indirect `musttail` call becomes an
/// ordinary call in the entry function, handlers that clobber RBP, the entry
/// function, which has the parts' convention without the attribute and so
/// holds the one save of RBP, and the C-convention function that calls it.
/// `definition_attribute` and `call_attribute` are the attribute text on every
/// part's definition and every call into or between the parts, or empty.
///
/// Both globals take a handler's address: an internal function nothing
/// refers to is deleted by `-O2`, and a probe whose handler is missing from
/// the assembly could never be told from one that saves nothing. The entry
/// function is never inlined, and never turns its call into a jump, which
/// would hand the clobbered RBP to its caller.
fn no_callee_saved_registers_module(definition_attribute: &str, call_attribute: &str) -> String {
    format!(
        "@probe_targets = global ptr @probe_direct\n\
         @probe_indirect_targets = global ptr @probe_indirect\n\
         define internal preserve_nonecc i64 @probe_handler(ptr %targets, i64 %value) noinline{definition_attribute} {{\n  \
         call void asm sideeffect \"\", \"~{{rbp}}\"()\n  ret i64 %value\n}}\n\
         define internal preserve_nonecc i64 @probe_direct(ptr %targets, i64 %value) noinline{definition_attribute} {{\n  \
         call void asm sideeffect \"\", \"~{{rbp}}\"()\n  \
         %result = musttail call preserve_nonecc i64 @probe_handler(ptr %targets, i64 %value){call_attribute}\n  \
         ret i64 %result\n}}\n\
         define internal preserve_nonecc i64 @probe_indirect(ptr %targets, i64 %value) noinline{definition_attribute} {{\n  \
         call void asm sideeffect \"\", \"~{{rbp}}\"()\n  \
         %target = load ptr, ptr %targets\n  \
         %result = musttail call preserve_nonecc i64 %target(ptr %targets, i64 %value){call_attribute}\n  \
         ret i64 %result\n}}\n\
         define internal preserve_nonecc i64 @probe_dispatch(ptr %targets, i64 %value) alwaysinline{definition_attribute} {{\n  \
         %target = load ptr, ptr %targets\n  \
         %result = musttail call preserve_nonecc i64 %target(ptr %targets, i64 %value){call_attribute}\n  \
         ret i64 %result\n}}\n\
         define internal preserve_nonecc i64 @probe_enter(ptr %targets, i64 %value) noinline \"disable-tail-calls\"=\"true\" {{\n  \
         %result = call preserve_nonecc i64 @probe_dispatch(ptr %targets, i64 %value){call_attribute}\n  \
         ret i64 %result\n}}\n\
         define i64 @probe_entry(ptr %targets, i64 %value) {{\n  \
         %result = call preserve_nonecc i64 @probe_enter(ptr %targets, i64 %value)\n  \
         ret i64 %result\n}}\n"
    )
}

/// The assembly the host produces for the probe module, or `None` where it
/// refuses the module.
fn no_callee_saved_registers_assembly(
    toolchain: &Toolchain,
    directory: &Path,
    name: &str,
    definition_attribute: &str,
    call_attribute: &str,
) -> io::Result<Option<String>> {
    let input = directory.join(format!("{name}.ll"));
    let output = directory.join(format!("{name}.s"));
    fs::write(
        &input,
        no_callee_saved_registers_module(definition_attribute, call_attribute),
    )?;
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let compiled = toolchain
        .command()
        .args([
            "-x",
            "ir",
            "-S",
            "-O2",
            "-fomit-frame-pointer",
            "-fverify-intermediate-code",
            "-o",
        ])
        .arg(&output)
        .arg(&input)
        .output()?;
    if !probe_status(toolchain, compiled.status)? {
        return Ok(None);
    }
    fs::read_to_string(output).map(Some)
}

/// The text of one probe function, from its label to the next probe label or
/// function end.
fn probe_function_assembly<'a>(assembly: &'a str, name: &str) -> Option<&'a str> {
    let mut start = None;
    let mut offset = 0;
    for line in assembly.split_inclusive('\n') {
        let label = line.split('#').next()?.trim();
        if label == format!("{name}:") || label == format!("_{name}:") {
            start = Some(offset + line.len());
        } else if let Some(start) = start
            && label.ends_with(':')
            && (label.starts_with("probe_")
                || label.starts_with("_probe_")
                || label.starts_with(".Lfunc_end")
                || label.starts_with("Lfunc_end"))
        {
            return Some(&assembly[start..offset]);
        }
        offset += line.len();
    }
    start.map(|start| &assembly[start..])
}

/// The pushes and pops of `%rbp` in one function's assembly.
fn rbp_preservation(assembly: &str) -> (usize, usize) {
    let mut pushes = 0;
    let mut pops = 0;
    for line in assembly.lines() {
        let mut words = line.split_whitespace();
        let instruction = words.next();
        if words.next() == Some("%rbp") {
            match instruction {
                Some("pushq" | "push") => pushes += 1,
                Some("popq" | "pop") => pops += 1,
                _ => {}
            }
        }
    }
    (pushes, pops)
}

/// What the probe module's assembly must show for the attribute to be
/// honored: the handlers and the direct and indirect transfers mention
/// `%rbp` nowhere, not as a push or as a memory save either, and the entry
/// function that the always-inlined dispatcher joined preserves it exactly
/// once, with the C-convention function that calls it present.
fn no_callee_saved_registers_contract(assembly: &str) -> bool {
    ["probe_handler", "probe_direct", "probe_indirect"]
        .into_iter()
        .all(|name| {
            probe_function_assembly(assembly, name).is_some_and(|body| {
                // The empty inline asm only clobbers RBP, so no emitted
                // instruction of a function that saves nothing names it.
                !body.lines().any(|line| {
                    line.split('#')
                        .next()
                        .is_some_and(|instruction| instruction.contains("%rbp"))
                })
            })
        })
        && probe_function_assembly(assembly, "probe_enter")
            .is_some_and(|body| rbp_preservation(body) == (1, 1))
        && probe_function_assembly(assembly, "probe_entry").is_some()
}

/// String attributes are ignored by a backend that does not know them, so a
/// module that assembles proves nothing: the host must generate the code
/// whose shape the contract describes.
fn no_callee_saved_registers_supported(toolchain: &Toolchain, directory: &Path) -> io::Result<bool> {
    const ATTRIBUTE: &str = " \"no_callee_saved_registers\"";
    Ok(no_callee_saved_registers_assembly(
        toolchain,
        directory,
        "callee_saved_probe",
        ATTRIBUTE,
        ATTRIBUTE,
    )?
    .is_some_and(|assembly| no_callee_saved_registers_contract(&assembly)))
}

/// Which spelling of the no-capture parameter attribute the host toolchain
/// accepts at run time (compiler/backend-facts).
///
/// LLVM 21 renamed `nocapture` to `captures(none)`. No version is pinned, so
/// the spelling is probed rather than assumed: a one-function module carrying
/// the new spelling is handed to the assembler, and the old spelling is used
/// when it is refused. The old spelling is also the fallback where no
/// assembler can be run at all, because every LLVM that has the new one still
/// auto-upgrades the old.
fn no_capture_supported(toolchain: &Toolchain, directory: &Path) -> io::Result<bool> {
    const NEW: &str = "captures(none)";
    let probe = directory.join("captures_probe.ll");
    fs::write(
        &probe,
        format!("define void @p(ptr {NEW} %v) {{\n  ret void\n}}\n"),
    )?;
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let accepted = toolchain
        .command()
        .args(["-x", "ir", "-c", "-o"])
        .arg(directory.join("captures_probe.o"))
        .arg(&probe)
        .output()?;
    probe_status(toolchain, accepted.status)
}

/// Some Darwin LLVM consumers accept the helper spelling in IR but reject it
/// during native prologue lowering. Generate an actual large, live frame:
/// passing its address to an unknown callee prevents optimization from
/// deleting or shrinking the allocation. No link or execution is needed.
#[cfg(target_os = "macos")]
fn darwin_stack_probe_helper_supported(toolchain: &Toolchain, directory: &Path) -> io::Result<bool> {
    let probe = directory.join("darwin_stack_probe.ll");
    fs::write(
        &probe,
        "declare void @consume(ptr)\n\n\
         define void @probe() #0 {\n  \
         %frame = alloca [65536 x i8], align 16\n  \
         call void @consume(ptr %frame)\n  ret void\n}\n\n\
         attributes #0 = { \"probe-stack\"=\"__chkstk_darwin\" }\n",
    )?;
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let accepted = toolchain
        .command()
        .args(["-x", "ir", "-O2", "-c", "-o"])
        .arg(directory.join("darwin_stack_probe.o"))
        .arg(&probe)
        .output()?;
    probe_status(toolchain, accepted.status)
}

fn probe_status(toolchain: &Toolchain, status: std::process::ExitStatus) -> io::Result<bool> {
    if toolchain.packaged && !matches!(status.code(), Some(0 | 1)) {
        return Err(io::Error::other(format!(
            "capability probe terminated with {status}"
        )));
    }
    Ok(status.success())
}

/// Runs `module` through the host clang's LLVM verifier without optimizing it
/// (`-fverify-intermediate-code`). Whether compiling a module runs the
/// verifier depends on how the host clang was built, so this asks for it. The
/// module is written into `directory` as `<name>.ll`.
#[cfg(test)]
#[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
pub(crate) fn verify_llvm(
    directory: &Path,
    name: &str,
    module: &str,
) -> io::Result<std::process::Output> {
    let input = directory.join(format!("{name}.ll"));
    fs::write(&input, module).expect("write verification module");
    Command::new(clang_executable())
        .args([
            "-x",
            "ir",
            "-S",
            "-emit-llvm",
            "-fverify-intermediate-code",
            "-o",
        ])
        .arg(directory.join(format!("{name}.verified.ll")))
        .arg(input)
        .output()
}

#[cfg(test)]
mod tests {
    use super::*;

    // Calls, not just declarations: some clang versions accept a declaration
    // with the wrong intrinsic type. Never generate code for this module,
    // since a coro.end call outside a coroutine can crash code generation.
    fn coroutine_module(result: &str, no_capture: &str) -> String {
        format!(
            "declare {result} @llvm.coro.end(ptr, i1, token)\n\
             define void @check(ptr {no_capture} %argument) {{\n  \
             call {result} @llvm.coro.end(ptr null, i1 false, token none)\n  \
             ret void\n}}\n"
        )
    }

    #[test]
    fn runtime_facts_match_host_clang() {
        prepare_toolchain().expect("prepare host toolchain before reading emission facts");
        let facts = facts();
        #[cfg(target_os = "macos")]
        {
            let toolchain = resolved_toolchain().expect("prepared source-build toolchain");
            assert!(!toolchain.packaged, "native tests use the source-build default");
            assert_eq!(toolchain.clang(), Path::new("/usr/bin/clang"));
            // Apple clang's native large-frame lowering supports its helper.
            // This also rejects an always-false capability probe: matching
            // emitter text to the same false fact would not expose that bug.
            assert!(
                facts.darwin_stack_probe_helper,
                "the macOS source-build default /usr/bin/clang must lower __chkstk_darwin"
            );
        }
        let directory = ProbeDirectory::new().expect("create verification directory");
        let chosen = coroutine_module(facts.coro_end_result, facts.no_capture_attribute);
        // The probes' own fallback stands where clang cannot run; this test
        // needs clang as its oracle, as every native test does.
        let accepted = verify_llvm(&directory.0, "chosen", &chosen).unwrap_or_else(|error| {
            panic!(
                "cannot run {} to check the probed forms: {error}",
                clang_executable()
            )
        });
        assert!(
            accepted.status.success(),
            "runtime-selected forms must verify: {chosen}\n{}",
            String::from_utf8_lossy(&accepted.stderr)
        );

        let other_result = match facts.coro_end_result {
            "i1" => "void",
            "void" => "i1",
            other => panic!("unexpected coro.end result: {other}"),
        };
        let rejected = verify_llvm(
            &directory.0,
            "other",
            &coroutine_module(other_result, facts.no_capture_attribute),
        )
        .expect("run clang after the chosen form verified");
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            !rejected.status.success() && diagnostic.contains("llvm.coro.end"),
            "the other coro.end result must be rejected at the intrinsic: {diagnostic}"
        );

        // Exercise the convention independently of the emitter's expected
        // text, including its conservative C-convention choice on older clang.
        let input = directory.0.join("tail.ll");
        fs::write(
            &input,
            "define internal preserve_nonecc i64 @callee(i64 %value) {\n  \
             ret i64 %value\n}\n\
             define preserve_nonecc i64 @caller(i64 %value) {\n  \
             %result = musttail call preserve_nonecc i64 @callee(i64 %value)\n  \
             ret i64 %result\n}\n",
        )
        .expect("write tail-call verification module");
        #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
        let tail = Command::new(clang_executable())
            .args(["-x", "ir", "-c", "-o"])
            .arg(directory.0.join("tail.o"))
            .arg(input)
            .output()
            .expect("run clang after the chosen form verified");
        assert_eq!(
            facts.preserve_none,
            tail.status.success(),
            "runtime convention fact must agree with host code generation: {}",
            String::from_utf8_lossy(&tail.stderr)
        );
    }
    const ATTRIBUTE: &str = " \"no_callee_saved_registers\"";
    const PROBE_FUNCTIONS: [&str; 5] = [
        "probe_handler",
        "probe_direct",
        "probe_indirect",
        "probe_enter",
        "probe_entry",
    ];

    /// The probed fact must be what the host's code generation shows for the
    /// probe module, judged independently of the fact itself, and the
    /// contract must reject the legacy ABI, whose handlers save RBP.
    #[test]
    fn no_callee_saved_registers_fact_matches_host_code_generation() {
        prepare_toolchain().expect("prepare host toolchain before reading emission facts");
        let facts = facts();
        let toolchain = resolved_toolchain().expect("prepared source-build toolchain");
        let directory = ProbeDirectory::new().expect("create assembly directory");
        let assemble = |name: &str, definition: &str, call: &str| {
            no_callee_saved_registers_assembly(toolchain, &directory.0, name, definition, call)
                .unwrap_or_else(|error| {
                    panic!("cannot run {} for the register probe: {error}", clang_executable())
                })
        };
        if !(cfg!(target_arch = "x86_64") && facts.preserve_none) {
            assert!(!facts.no_callee_saved_registers);
            return;
        }
        // A string attribute never makes a backend refuse the module, and
        // every probe function must survive `-O2`: a function the optimizer
        // dropped would fail the contract without any register being saved.
        let attributed = assemble("register_contract", ATTRIBUTE, ATTRIBUTE)
            .expect("an unknown string attribute is ignored, not refused");
        let legacy = assemble("register_legacy", "", "")
            .expect("preserve_nonecc already generated code");
        for (kind, assembly) in [("attributed", &attributed), ("legacy", &legacy)] {
            for name in PROBE_FUNCTIONS {
                assert!(
                    probe_function_assembly(assembly, name).is_some(),
                    "{name} is missing from the {kind} assembly: {assembly}"
                );
            }
        }
        assert_eq!(
            facts.no_callee_saved_registers,
            no_callee_saved_registers_contract(&attributed),
            "the runtime ABI fact must match definition and call-side preservation: {attributed}"
        );
        // A backend that ignored the string would behave like the legacy
        // module: a handler saves RBP, and the contract must say so for that
        // reason.
        assert!(
            ["probe_handler", "probe_direct", "probe_indirect"]
                .into_iter()
                .any(|name| probe_function_assembly(&legacy, name)
                    .is_some_and(|body| rbp_preservation(body).0 > 0)),
            "a legacy handler must save RBP: {legacy}"
        );
        assert!(
            !no_callee_saved_registers_contract(&legacy),
            "the contract must reject the legacy ABI: {legacy}"
        );
        // Judging the fact only against itself would pass a probe that is
        // always false. The Linux x86-64 hosts of this repository run LLVM
        // 22, whose backend honors the attribute.
        if cfg!(target_os = "linux") {
            assert!(
                facts.no_callee_saved_registers,
                "the pinned LLVM must honor no_callee_saved_registers: {attributed}"
            );
        }
        if facts.no_callee_saved_registers {
            // A definition-side attribute alone leaves the entry function's
            // call promising RBP survives, which would be wrong code.
            let missing_call = assemble("register_missing_call", ATTRIBUTE, "")
                .expect("the module with definition attributes only assembles");
            for name in PROBE_FUNCTIONS {
                assert!(
                    probe_function_assembly(&missing_call, name).is_some(),
                    "{name} is missing from the missing-call assembly: {missing_call}"
                );
            }
            assert!(
                !no_callee_saved_registers_contract(&missing_call),
                "the contract must detect a missing call-site attribute: {missing_call}"
            );
        }
    }

    /// `-O2` deletes an internal function nothing refers to, and the
    /// contract then fails for a function that is missing, not for a saved
    /// register.
    #[test]
    fn the_register_probe_module_refers_to_every_part_it_defines() {
        let module = no_callee_saved_registers_module(ATTRIBUTE, ATTRIBUTE);
        for name in [
            "probe_handler",
            "probe_direct",
            "probe_indirect",
            "probe_enter",
        ] {
            assert!(
                module.contains(&format!("define internal preserve_nonecc i64 @{name}(")),
                "{name} is an internal part of the probe: {module}"
            );
            let symbol = format!("@{name}");
            assert!(
                module.lines().any(|line| !line.starts_with("define ")
                    && (line.ends_with(&symbol) || line.contains(&format!("{symbol}(")))),
                "{name} is referenced outside its definition: {module}"
            );
        }
    }

    #[test]
    fn the_register_contract_needs_clean_parts_and_one_boundary_save_pair() {
        let accepted = "probe_handler:\n\tretq\n.Lfunc_end0:\n\
                        probe_direct:\n\tjmp probe_handler\n.Lfunc_end1:\n\
                        probe_indirect:\n\tjmpq *%rax\n.Lfunc_end2:\n\
                        probe_enter:\n\tpushq %rbp\n\tcallq *%rax\n\tpopq %rbp\n\tretq\n.Lfunc_end3:\n\
                        probe_entry:\n\tpushq %rax\n\tcallq probe_enter\n\tpopq %rcx\n\tretq\n.Lfunc_end4:\n";
        assert!(no_callee_saved_registers_contract(accepted));
        for rejected in [
            accepted.replace("probe_handler:\n", "probe_handler:\n\tpushq %rbp\n"),
            accepted.replace("probe_direct:\n", "probe_direct:\n\tpopq %rbp\n"),
            accepted.replace("probe_indirect:\n", "probe_indirect:\n\tpushq %rbp\n"),
            accepted.replace("probe_handler:\n", "probe_handler:\n\tmovq %rbp, (%rsp)\n"),
            accepted.replace("\tpushq %rbp\n", ""),
            accepted.replace("\tpopq %rbp\n", ""),
            accepted.replace("probe_enter:\n", "probe_enter:\n\tpushq %rbp\n\tpopq %rbp\n"),
            // The call turned into a jump leaves RBP clobbered for the caller.
            accepted.replace(
                "probe_enter:\n\tpushq %rbp\n\tcallq *%rax\n\tpopq %rbp\n\tretq\n",
                "probe_enter:\n\tjmpq *%rax\n",
            ),
            accepted.replace("probe_handler:", "missing_handler:"),
            accepted.replace("probe_direct:", "missing_direct:"),
            accepted.replace("probe_indirect:", "missing_indirect:"),
            accepted.replace("probe_enter:", "missing_enter:"),
            accepted.replace("probe_entry:", "missing_entry:"),
        ] {
            assert!(!no_callee_saved_registers_contract(&rejected), "{rejected}");
        }
    }

    /// The program of the entry function's reason: a C-convention function
    /// whose over-aligned local gives it a frame pointer in RBP calls a chain
    /// whose handler clobbers RBP, and returns through that frame pointer.
    /// Calling the handler directly under the attribute leaves the frame
    /// pointer clobbered; calling it through an entry function that has the
    /// convention without the attribute, and saves RBP around the one call,
    /// does not.
    fn frame_pointer_holder_program(through_entry: bool) -> String {
        let call = if through_entry {
            "call preserve_nonecc i64 @enter(i64 %value)"
        } else {
            "call preserve_nonecc i64 @handler(i64 %value) \"no_callee_saved_registers\""
        };
        format!(
            "define internal preserve_nonecc i64 @handler(i64 %value) noinline \"no_callee_saved_registers\" {{\n  \
             call void asm sideeffect \"xorl %ebp, %ebp\", \"~{{rbp}}\"()\n  ret i64 %value\n}}\n\
             define internal preserve_nonecc i64 @enter(i64 %value) noinline \"disable-tail-calls\"=\"true\" {{\n  \
             %result = call preserve_nonecc i64 @handler(i64 %value) \"no_callee_saved_registers\"\n  \
             ret i64 %result\n}}\n\
             define i64 @holder(i64 %value) noinline {{\n  \
             %slot = alloca [64 x i8], align 64\n  \
             call void asm sideeffect \"\", \"r,~{{memory}}\"(ptr %slot)\n  \
             %result = {call}\n  \
             call void asm sideeffect \"\", \"r,~{{memory}}\"(ptr %slot)\n  \
             ret i64 %result\n}}\n\
             define i32 @main() {{\n  \
             %result = call i64 @holder(i64 41)\n  \
             %same = icmp eq i64 %result, 41\n  \
             %code = select i1 %same, i32 0, i32 1\n  \
             ret i32 %code\n}}\n"
        )
    }

    /// Whether the program ran and returned success, or `None` where the
    /// host refused to build it.
    fn run_probe_program(
        toolchain: &Toolchain,
        directory: &Path,
        name: &str,
        module: &str,
    ) -> Option<bool> {
        let input = directory.join(format!("{name}.ll"));
        let executable = directory.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
        fs::write(&input, module).expect("write the probe program");
        #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
        let built = toolchain
            .command()
            .args(["-x", "ir", "-O2", "-o"])
            .arg(&executable)
            .arg(&input)
            .output()
            .expect("run the host compiler");
        if !built.status.success() {
            return None;
        }
        #[allow(clippy::disallowed_methods, reason = "the probe program, not a test program")]
        let ran = std::process::Command::new(&executable)
            .output()
            .expect("run the probe program");
        Some(ran.status.success())
    }

    /// The reason a function that calls the chain must not call a part
    /// directly where a frame pointer may be in RBP, as a function the
    /// sanitizer pads and aligns is: the host does not preserve the frame
    /// pointer across a call whose attribute says every register is
    /// clobbered. The control shows the program can fail; the entry
    /// function, which has the convention that keeps RBP, is what lets it
    /// pass.
    #[test]
    fn a_frame_pointer_holder_survives_the_chain_through_the_entry_function() {
        prepare_toolchain().expect("prepare host toolchain before reading emission facts");
        if !(cfg!(target_arch = "x86_64")
            && facts().preserve_none
            && facts().no_callee_saved_registers)
        {
            return;
        }
        let toolchain = resolved_toolchain().expect("prepared source-build toolchain");
        let directory = ProbeDirectory::new().expect("create probe directory");
        let through_entry = run_probe_program(
            toolchain,
            &directory.0,
            "holder_entry",
            &frame_pointer_holder_program(true),
        );
        assert_eq!(
            through_entry,
            Some(true),
            "a frame pointer survives the chain through the entry function"
        );
        let direct = run_probe_program(
            toolchain,
            &directory.0,
            "holder_direct",
            &frame_pointer_holder_program(false),
        );
        assert_eq!(
            direct,
            Some(false),
            "the control: a frame pointer does not survive a direct call of the chain"
        );
    }
}
