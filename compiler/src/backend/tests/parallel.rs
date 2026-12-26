//! Parallel compiler internals: frame/clone/ABI emission, native object
//! observations and controlled runtime boundaries. Complete tree/spine/window
//! results live in programs; native construction is explicit in these helpers.
//!
//! # Kernel spec v0.60
//!
//! [PAR-1] survives the amendment and was rewritten around it: two adjacent
//! statements of one block may overlap exactly when their write paths are
//! disjoint from each other's read and write paths, judged by the same
//! path-overlap and index/range-disjointness relation as [EFF-5] and [OWN-7].
//! Loans and arenas contribute no footprint any more, and [STOR-8] gives
//! allocation and release no effect entry at all, so neither can deny an
//! overlap. The lowering cases below therefore keep their subject; their `.wf`
//! fixtures were retargeted: `region { .. }` wrappers deleted with regions
//! [OWN-3, OWN-4, OWN-10, FORM-8], `array<T, N>` spelled `Array<T, n>` and
//! built by [OP-13]'s `array_filled`, `buffer_new(count, value)` replaced by
//! [OP-13]'s `box_array_filled` over the one heap [STOR-8] whose content is
//! the field `inner` [TYPE-9], `slice_of` replaced by
//! [REF-4]'s range reference `&x[lo..hi]` at the parameter kind `&[T]`,
//! `len_of(p)` replaced by [OP-15]'s member read `p.len`, `&uniq` replaced by
//! the one reference spelling `&`, and an effect row on a by-value parameter
//! dropped entirely, because [EFF-1] roots every entry at a reference
//! parameter and a row rooted at an `own` parameter is a rejection.
//!
//! One test retired:
//!
//! - `heap_box_loop_keeps_provider_order_and_updates_borrowed_owners` retired
//!   with [PROV-1] and [BLK-0] through [BLK-4]: its whole subject was a
//!   store-provider program - a `Heap<'heap>` parameter, an `allocates(heap)`
//!   effect entry, region-parameterized `Box<'s, u64>` cells - whose
//!   observation was a per-allocation refusal schedule, refusing each of eight
//!   `heap_box` calls in turn and reading the `Err` arm the writer had to
//!   spell. [STOR-8] makes allocation total over one heap: no construction
//!   returns a `Result`, exhaustion terminates from the trusted base outside
//!   the language, and allocation carries no effect entry, so there is no
//!   refusal arm to schedule and nothing left of the ordering this case
//!   observed. The successors are [STOR-8] for the one heap and the absent
//!   effect category, [OP-9] for an allocation size the target cannot serve,
//!   [OP-11] `swap(first: &a, second: &b)` for the two-place
//!   exchange the helper spelled `set (a, b) = move b, move a;` [SET-2], and
//!   [WIN-3] for the release of a displaced affine owner. Per-element release
//!   ordering of a boxed affine run is kept by `heap_programs` and
//!   `resource_enums`; the lane-side owner accounting this case shared with
//!   `owned_pair_results_survive_ordinary_join_and_forced_refusal` stays in
//!   [`run_owned_lane_cases`], which that case still drives.

use super::BoundedOutput;
use std::path::Path;
use std::process::Command;

use crate::backend::emitter::emit_llvm_with_layout;
use crate::target::{
    PARALLEL_LANE_FRAME_ALIGNMENT, TargetLayout, TargetLayoutFailure, TargetObject,
    parallel_lane_frame_layout,
};

use super::system::{with_ir, with_parallel_ir};
use super::{
    build_executable, build_linked_executable, compile_and_run, emit, emit_with_overlap,
    emitted_function, module_requires_parallel_runtime, test_directory,
};

/// A pure recursive fold over a heap tree, the smallest shape that has
/// every eligible form at once: a self-recursive sibling pair inside `fold`,
/// sibling constructor pairs inside `pair`, `quad`, and `oct`, and a run of
/// four sibling calls in `main`. Its whole result is written to standard
/// output, so a difference anywhere in the tree is a difference in the bytes.
const OVERLAPPING_FOLD: &[u8] = include_bytes!("../../../../tests/programs/parallel/tree.wf");

const CONDITIONAL_CALL_PAIR: &str = r#"fn fill(v: &[u64]) -> result: unit writes(v) {
  let n = v^.len;
  if n > 0_u64 {
    set v^[0_u64] = 7_u64;
  }
  return unit;
}

fn both(a: &[u64], b: &[u64], go: Bool) -> result: unit writes(a), writes(b) {
  if go {
    fill(v: a);
  }
  fill(v: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u64, 2>(value: 0_u64);
  let a = &cells[0_u64..1_u64];
  let b = &cells[1_u64..2_u64];
  let go = True();
  both(a: a, b: b, go: go);
  let cell_probe = opaque_u64(value: cells[0_u64]);
  if cell_probe == 7_u64 {
    if cells[1_u64] == 7_u64 {
      return std::process::exit_status(code: 0_u8);
    }
  }
  return std::process::exit_status(code: 1_u8);
}

fn opaque_u64(value: u64) -> result: u64 pure {
  return value;
}
"#;

#[test]
fn conditional_call_is_published_and_preserves_both_outcomes() {
    for go in [true, false] {
        let source = if go {
            CONDITIONAL_CALL_PAIR.to_owned()
        } else {
            CONDITIONAL_CALL_PAIR
                .replace("let go = True()", "let go = False()")
                .replace("cell_probe == 7_u64", "cell_probe == 0_u64")
        };
        let module = emit_with_overlap(source.as_bytes());
        let both = function_body(&module, "@wf_both");
        assert!(both.contains("call void @wf__par_publish("), "{both}");
        let guard = function_body(&module, "@wf__par_cond_both.0");
        assert!(guard.contains("call i8 @wf_fill("), "{guard}");
        assert!(
            guard.contains("br i1") || guard.contains("switch i1"),
            "{guard}"
        );
        let reference = compile_and_run(&emit(source.as_bytes()));
        assert_eq!(reference.status.code(), Some(0));
        let directory = test_directory();
        let counted = CountedProgram::link(&module, &directory);
        for workers in ["4", "1"] {
            let (grants, output) = counted.run(Some(workers));
            assert_eq!(
                output.status.code(),
                reference.status.code(),
                "go={go}, workers={workers}"
            );
            assert_eq!(output.stdout, reference.stdout);
            if go && workers == "4" {
                assert!(
                    grants > 0,
                    "the conditional member must actually be offered"
                );
            }
        }
        std::fs::remove_dir_all(directory).expect("remove conditional-call executable");
    }
}

#[test]
fn conditional_call_without_an_adjacent_call_keeps_ordinary_lowering() {
    let source = br#"fn fill(v: &u64) -> result: unit writes(v) {
  set v^ = 7_u64;
  return unit;
}

fn both(a: &u64, go: Bool, n: u64) -> result: u64 writes(a) {
  let after = n +wrap 1_u64;
  if go {
    fill(v: a);
  }
  return after;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let ordinary = emit(source);
    let parallel = emit_with_overlap(source);
    assert!(!parallel.contains("_par_cond_"));
    assert_eq!(parallel, ordinary);
}

#[test]
fn conditional_call_inside_atomic_keeps_ordinary_lowering() {
    let source = br#"fn fill(v: &u64) -> result: unit writes(v) {
  set v^ = 7_u64;
  return unit;
}

fn both(observed_state: Shared<u64>, out: &u64, go: Bool) -> result: unit writes(out) waits {
  atomic state = &observed_state {
    if go {
      fill(v: state);
    }
    fill(v: out);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let ledger = super::compile_permission_ledger(source);
    assert!(
        ledger.iter().any(|line| line.starts_with("PAR permitted")
            && line.contains("pair(a conditional call, fill)")),
        "the pair inside the atomic body is permitted, so only the atomic exclusion keeps the branch: {ledger:?}"
    );
    let ordinary = emit(source);
    let parallel = emit_with_overlap(source);
    assert!(!parallel.contains("_par_cond_"));
    let both = function_body(&parallel, "@wf_both");
    assert!(
        both.contains("br i1") || both.contains("switch i1"),
        "{both}"
    );
    assert!(both.contains("call i8 @wf_fill("), "{both}");
    assert_eq!(parallel, ordinary);
}

#[test]
fn conditional_call_grain_omits_a_tiny_guard() {
    let (module, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new(
            "test.wf",
            CONDITIONAL_CALL_PAIR.as_bytes(),
        )],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::OnWithCallGrain,
    )
    .expect("conditional calls compile with call grain");
    let module = module.into_string();
    assert!(!function_body(&module, "@wf_both").contains("@wf__par_publish("));
    assert!(
        ledger
            .iter()
            .any(|line| line.contains("omitted offer of _par_cond_both.0")),
        "{ledger:?}"
    );
}

#[test]
fn conditional_call_false_arm_transports_copy_and_reference_arguments() {
    let source = br#"const seed: u64 = 3_u64;

struct Record {
  value: u64;
}

fn record(out: &u64, field: u64, deref: u64, reference: &u64, literal: u64, named: u64, snapshot: Record) -> result: u64 reads(reference), writes(out) {
  let first = field +wrap deref;
  let second = reference^ +wrap literal;
  let third = named +wrap snapshot.value;
  let partial = first +wrap second;
  set out^ = partial +wrap third;
  return 1_u64;
}

fn touch(out: &u64) -> result: unit writes(out) {
  set out^ = 9_u64;
  return unit;
}

fn both(a: &u64, b: &u64, input: &Record, snapshot: Record, go: Bool) -> result: unit reads(input), writes(a), writes(b) {
  let reference = &input^.value;
  if go {
  } else {
    record(out: a, field: snapshot.value, deref: reference^, reference: &input^.value, literal: 2_u64, named: seed, snapshot: snapshot);
  }
  touch(out: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = 0_u64;
  let b = 0_u64;
  let input = Record(value: 4_u64);
  let snapshot = Record(value: 5_u64);
  let go = False();
  both(a: &a, b: &b, input: &input, snapshot: snapshot, go: go);
  if a == 23_u64 {
    if b == 9_u64 {
      return std::process::exit_status(code: 0_u8);
    }
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let module = emit_with_overlap(source);
    assert!(function_body(&module, "@wf_both").contains("call void @wf__par_publish("));
    let guard = function_body(&module, "@wf__par_cond_both.0");
    assert!(guard.contains("i1 0, label %bb1"), "{guard}");
    assert!(guard.contains("call i64 @wf_record("), "{guard}");
    let directory = test_directory();
    let counted = CountedProgram::link(&module, &directory);
    for workers in ["4", "1"] {
        let (_, output) = counted.run(Some(workers));
        assert_eq!(output.status.code(), Some(0), "{output:?}");
    }
    std::fs::remove_dir_all(directory).expect("remove copy-argument executable");
}

#[test]
fn conditional_call_refusals_keep_the_branch_and_name_the_reason() {
    let cases = [
        (
            "indexed argument",
            "fn sink(x: u64) -> result: unit pure {\n  return unit;\n}\n\n",
            "  let n = a^.len;\n  if n > 0_u64 {\n    sink(x: a^[0_u64]);\n  }",
            Some("a match statement"),
        ),
        (
            "two statements",
            "",
            "  if go {\n    fill(v: a);\n    fill(v: a);\n  }",
            None,
        ),
        (
            "both arms act",
            "",
            "  if go {\n    fill(v: a);\n  } else {\n    fill(v: a);\n  }",
            None,
        ),
        (
            "else if",
            "",
            "  let n = a^.len;\n  if go {\n    fill(v: a);\n  } else if n > 0_u64 {\n    fill(v: a);\n  }",
            None,
        ),
        (
            "condition conflict",
            "",
            "  let n = b^.len;\n  if n > 0_u64 {\n    if b^[0_u64] == 0_u64 {\n      fill(v: a);\n    }\n    fill(v: b);\n  }",
            Some("a conditional call"),
        ),
        (
            "discard requires release",
            "fn fresh() -> result: Box<u64> pure {\n  let cell = box_new::<u64>(value: 1_u64);\n  return move cell;\n}\n\n",
            "  if go {\n    fresh();\n  }",
            Some("a match statement"),
        ),
    ];
    for (name, prelude, replacement, label) in cases {
        let source = format!(
            "{prelude}{}",
            CONDITIONAL_CALL_PAIR.replace("  if go {\n    fill(v: a);\n  }", replacement)
        );
        let source = match name {
            "indexed argument" => source.replace("writes(a), writes(b)", "reads(a), writes(b)"),
            "discard requires release" => source.replace("writes(a), writes(b)", "writes(b)"),
            _ => source,
        };
        let (module, ledger) = crate::compile_with_permission_ledger(
            &[crate::SourceInput::new("test.wf", source.as_bytes())],
            crate::CompilerLimits::default(),
            crate::OverlapLowering::On,
        )
        .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        assert!(!module.into_string().contains("_par_cond_"), "{name}");
        if let Some(label) = label {
            let denial = ledger
                .iter()
                .find(|line| {
                    line.starts_with("PAR denied") && line.contains(&format!("pair({label}, fill)"))
                })
                .unwrap_or_else(|| panic!("{name}: {ledger:?}"));
            if name == "condition conflict" {
                assert!(
                    denial.contains("condition 1: the operand read of s1 overlaps the write of s2"),
                    "{denial}"
                );
            }
        } else {
            assert!(
                !ledger
                    .iter()
                    .any(|line| line.contains("pair(a match statement, fill)")),
                "{name}: {ledger:?}"
            );
        }
    }
}

#[test]
fn conditional_call_recursion_keeps_its_offer_and_budget_family() {
    let source = br#"fn walk(t: &[u64], go: Bool) -> result: unit writes(t) {
  let n = t^.len;
  if n > 1_u64 {
    let m = n / 2_u64;
    let left = &t^[0_u64..m];
    let right = &t^[m..n];
    if go {
      walk(t: left, go: go);
    }
    walk(t: right, go: go);
    return unit;
  }
  if n == 1_u64 {
    set t^[0_u64] = 9_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u64, 4>(value: 0_u64);
  let whole = &cells[0_u64..4_u64];
  let go = True();
  walk(t: whole, go: go);
  let first = cells[0_u64] +wrap cells[1_u64];
  let second = cells[2_u64] +wrap cells[3_u64];
  let total = first +wrap second;
  if total == 36_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let module = super::emit_lowered(source, crate::OverlapLowering::OnWithCallGrain);
    assert!(
        module.contains("@wf__par_budget_walk("),
        "{:?}",
        super::compile_permission_ledger(source)
    );
    assert!(module.contains("@wf__par_budget__par_cond_walk.0("));
    assert!(function_body(&module, "@wf__par_budget_walk").contains("call void @wf__par_publish("));
    assert!(module.contains("@wf__par_seq__par_cond_walk.0("));
    let directory = test_directory();
    let counted = CountedProgram::link(&module, &directory);
    for workers in ["4", "1"] {
        let (grants, output) = counted.run(Some(workers));
        assert_eq!(
            output.status.code(),
            Some(0),
            "workers={workers}: {output:?}"
        );
        if workers == "4" {
            assert!(grants > 0);
        }
    }
    std::fs::remove_dir_all(directory).expect("remove guarded recursion executable");
}

fn fold_module(parallel: bool) -> String {
    use std::sync::OnceLock;
    static PLAIN: OnceLock<String> = OnceLock::new();
    static PARALLEL: OnceLock<String> = OnceLock::new();
    let cell = if parallel { &PARALLEL } else { &PLAIN };
    let module = cell
        .get_or_init(|| {
            if parallel {
                emit_with_overlap(OVERLAPPING_FOLD)
            } else {
                emit(OVERLAPPING_FOLD)
            }
        })
        .clone();
    super::exhaustion::assert_stack_probes(&module);
    module
}

/// Every function the emitter defines — source functions, their outlined
/// chunks and thunks, and the module's weak runtime fallbacks — and every
/// definition of the linked ordinary-values IR starts on a 64-byte boundary,
/// so a change elsewhere in an image cannot move their code within those lines
/// (design/compiler/code-alignment.md). Clang applies no such alignment to
/// LLVM input on its own, so a definition without it here is unaligned in
/// every executable.
#[test]
fn every_emitted_and_linked_llvm_definition_starts_on_a_64_byte_boundary() {
    for (name, module) in [
        ("the parallel fold module", fold_module(true)),
        ("ordinary_values.ll", crate::ORDINARY_VALUES_LLVM.to_owned()),
    ] {
        let definitions: Vec<&str> = module
            .lines()
            .filter(|line| line.starts_with("define "))
            .collect();
        assert!(
            definitions.len() > 10,
            "{name} must define enough functions to be a witness:\n{module}"
        );
        for definition in definitions {
            assert!(
                definition.ends_with(" align 64 {"),
                "{name} defines a function without 64-byte alignment: {definition}"
            );
        }
    }
}

/// The compiler-owned C runtime compiles with the host arguments every link
/// takes, which start each of its functions on a 64-byte boundary as the
/// emitted module's are, and the regression instrument's `runtime.mk`, which
/// compiles the same runtime outside the driver, names the same arguments.
#[test]
fn the_c_runtime_compiles_with_64_byte_function_alignment() {
    let makefile = include_str!("../../../runtime.mk");
    let instrument: Vec<&str> = makefile
        .lines()
        .find_map(|line| line.strip_prefix("NATIVE_OPTIMIZATION_FLAGS := "))
        .expect("runtime.mk must name NATIVE_OPTIMIZATION_FLAGS")
        .split_whitespace()
        .collect();
    assert_eq!(
        instrument,
        crate::HOST_OPTIMIZATION_ARGUMENTS,
        "runtime.mk must compile the runtime with the driver's host arguments"
    );
    #[allow(clippy::disallowed_methods, reason = "host toolchain, not a test program")]
    let mut child = super::clang()
        .args(["-x", "c", "-", "-S", "-o", "-"])
        .args(crate::HOST_OPTIMIZATION_ARGUMENTS)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("invoke host clang");
    std::io::Write::write_all(
        child.stdin.as_mut().expect("clang stdin"),
        b"int wf_alignment_probe(int x) { return x + 1; }\n",
    )
    .expect("send the probe to clang");
    let output = child.wait_with_output().expect("wait for host clang");
    assert!(output.status.success(), "clang rejected the probe");
    let assembly = String::from_utf8_lossy(&output.stdout);
    assert!(
        assembly.contains(".p2align\t6"),
        "a runtime function compiled with the host arguments must start on a 64-byte boundary:\n{assembly}"
    );
}

const LANE_FRAME_LAYOUT_FUNCTIONS: &[u8] =
    br#"fn exact_frame(values: Array<u8, 255>) -> result: u8 pure {
  return values[0_u64];
}

fn over_frame(values: Array<u8, 256>) -> result: u8 pure {
  return values[0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

fn lane_frame_program(length: u64) -> Vec<u8> {
    format!(
        "fn first(values: Array<u8, {length}>) -> result: u8 pure {{\n  \
         return values[0_u64];\n}}\n\n\
         fn main() -> status: std::process::ExitStatus pure {{\n  \
         let left_values = array_filled::<u8, {length}>(value: 7_u8);\n  \
         let right_values = array_filled::<u8, {length}>(value: 9_u8);\n  \
         let left = first(values: left_values);\n  \
         let right = first(values: right_values);\n  \
         if left != 7_u8 {{\n    return std::process::exit_status(code: 1_u8);\n  }}\n  \
         if right != 9_u8 {{\n    return std::process::exit_status(code: 2_u8);\n  }}\n  \
         return std::process::exit_status(code: 0_u8);\n}}\n"
    )
    .into_bytes()
}

/// A pure call handed out while a second pure call, written as an `if`
/// condition, runs on this thread.
///
/// A writer may not spell a `Bool` match — [GRAM-6] demands `if` — but the
/// checker turns the `if` into one, so a call in condition position is a call
/// in scrutinee position and reaches the judgment exactly as a `let`
/// right-hand side does. That makes it an ordinary [PAR-1] candidate for
/// *compute* overlap, with no target operation anywhere in the pair — the
/// reach of a change whose motivation was completion I/O.
///
/// Both halves of the result are observable: the low byte of the handed-out
/// call's value, so a lost or unjoined hand-out shows, and a marker the
/// selected arm writes, so a condition decided wrongly shows too.
const IF_CONDITION_SIBLING: &[u8] = br#"fn mixdown(a: u64, b: u64) -> result: u64 pure {
  let spun = irotl(a, 13_u32);
  let scattered = imulhi(b, 2654435761_u64);
  let blended = ixor(spun, b);
  return ixor(blended, scattered);
}

fn odd(v: u64) -> result: Bool pure {
  let low = iand(v, 1_u64);
  return low == 1_u64;
}

fn last_byte(v: u64) -> result: u8 pure {
  let low = iand(v, 255_u64);
  match cvt.checked::<u64, u8>(low) {
    Ok(value: byte) => {
      return byte;
    }
    Err(error: problem) => {
      return 0_u8;
    }
  }
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  doc "A pure call handed out while a pure call written as an if condition runs.";
  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: unused_cwd_directory, stdout: out, stderr: unused_stderr, handles: entry_factory, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: unused_cwd, write: unused_cwd_write) = move unused_cwd_directory;
  std::fs::close_directory_write(factory: &entry_factory, directory: move unused_cwd_write);
  std::fs::close_directory(factory: &entry_factory, directory: move unused_cwd);
  let report = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let value = mixdown(a: 11_u64, b: 22_u64);
  if odd(v: 33_u64) {
    set report.inner[1_u64] = 89_u8;
  }
  let byte = last_byte(v: value);
  set report.inner[0_u64] = byte;
  let ordinary_source_2 = &report.inner[0_u64..2_u64];
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_1 = std::time::cancel_never();
  let wait_outcome_1 = std::io::write_once(factory: &entry_factory, output: &out, source: ordinary_source_2, start: 0_u64, end: 2_u64, deadline: no_deadline, cancel: &wait_cancel_1);
  std::time::close_cancel_watch(watch: move wait_cancel_1);
  match wait_outcome_1 {
    Ok(value: accepted) => {
      return std::process::exit_status(code: 0_u8);
    }
    Err(error: problem) => {
      return std::process::exit_status(code: 1_u8);
    }
  }
}
"#;

/// Two sibling calls the judgment refuses: the second reads the first's
/// binding, so condition 1 denies the pair and nothing may be handed out.
const DEPENDENT_SIBLINGS: &[u8] = br#"fn twice(v: u64) -> result: u64 pure {
  return imax(v, v);
}

fn main() -> status: std::process::ExitStatus pure {
  let first = twice(v: 3_u64);
  let second = twice(v: first);
  let total = imax(first, second);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A program whose own functions are spelled like the runtime's entry points.
///
/// It overlaps, so the module carries the runtime symbols too, and both sets
/// have to coexist. `par_acquire_lane`, `par_publish`, `par_join`, and `par_release`
/// are ordinary IDENTs [FORM-3], so nothing may stop a writer from declaring
/// them.
const RUNTIME_SHAPED_NAMES: &[u8] = br#"fn par_acquire_lane(x: u64) -> result: u64 pure {
  return imax(x, x);
}

fn par_publish(x: u64) -> result: u64 pure {
  return imax(x, x);
}

fn par_join(x: u64) -> result: u64 pure {
  return imax(x, x);
}

fn par_release(x: u64) -> result: u64 pure {
  return imax(x, x);
}

fn par_thunk_0(x: u64) -> result: u64 pure {
  return imax(x, x);
}

fn main() -> status: std::process::ExitStatus pure {
  let a = par_acquire_lane(x: 1_u64);
  let b = par_publish(x: 2_u64);
  let c = par_thunk_0(x: 3_u64);
  let d = par_join(x: 4_u64);
  let e = par_release(x: 5_u64);
  let ab = imax(a, b);
  let cd = imax(c, d);
  let abcd = imax(ab, cd);
  let total = imax(abcd, e);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The backend's own symbols never collide with a source function's.
///
/// A source function is emitted as `wf_` plus its IDENT, and [FORM-3] spells
/// IDENT `[a-z][a-z0-9_]*`, so the `wf__par_` prefix the runtime uses is
/// unreachable from source. Without that reservation this program is accepted
/// by the checker and then rejected by the host toolchain with a raw
/// `invalid redefinition of function` — an accepted program failing to build,
/// which no source-level diagnostic explains.
#[test]
fn a_program_named_like_the_runtime_still_compiles_and_links() {
    let module = emit_with_overlap(RUNTIME_SHAPED_NAMES);
    assert!(
        module_requires_parallel_runtime(&module),
        "the fixture must actually hand work out:\n{module}"
    );
    assert!(
        module.contains("define i64 @wf_par_acquire_lane(i64 "),
        "the source function keeps its own symbol:\n{module}"
    );
    assert!(
        module.contains("define weak ptr @wf__par_acquire_lane(i64 %bytes) #0 align 64 {"),
        "the runtime keeps its reserved symbol:\n{module}"
    );
    let output = compile_and_run(&module);
    assert_eq!(output.status.code(), Some(0));
}

/// The selected target lays out the exact aggregate the worker thunk reads:
/// every parameter in declaration order followed by the result. A 255-byte
/// array plus a byte result reaches the 256-byte runtime boundary exactly;
/// adding one parameter byte remains a valid source function but makes this
/// optional schedule ineligible. Reducing the target address domain below the
/// exact aggregate is a target-layout failure rather than a capacity decline.
#[test]
fn selected_target_proves_the_complete_ordinary_lane_frame() {
    with_ir(LANE_FRAME_LAYOUT_FUNCTIONS, |program| {
        let host = TargetLayout::host().expect("the backend test runs on a supported host layout");
        let exact = program
            .functions()
            .iter()
            .find(|function| function.name() == "exact_frame")
            .expect("the exact-boundary function must lower");
        let over = program
            .functions()
            .iter()
            .find(|function| function.name() == "over_frame")
            .expect("the over-boundary function must lower");
        let layout = |target, function: &crate::IrFunction, carries_budget| {
            parallel_lane_frame_layout(
                target,
                program.nominals(),
                program.elements(),
                function.parameters().iter().map(|(_, ty)| *ty),
                function.result(),
                carries_budget,
            )
        };

        // KEPT AS WRITTEN for the lowering port: 255 element bytes plus the
        // one-byte result reach the slot exactly only while a constant-capacity
        // `Array<u8, 255>` [TYPE-9] is laid out as its 255 elements and nothing
        // else. If [STOR-6] gives the shape a measure word or padding, the two
        // fixture lengths (255 and 256) must be re-derived from the new layout;
        // the property this case is about is that the exact boundary fits and
        // one byte past it does not.
        let exact_layout = layout(host, exact, false)
            .expect("the exact frame is target-representable")
            .expect("the exact frame fits the lane slot");
        assert_eq!(exact_layout.size(), crate::target::LANE_FRAME_BYTES);
        assert_eq!(exact_layout.align(), 1);
        assert!(exact_layout.align() <= PARALLEL_LANE_FRAME_ALIGNMENT);
        assert_eq!(
            layout(host, over, false),
            Ok(None),
            "a target-representable frame beyond the lane capacity must decline overlap"
        );
        // A callback into a budget-carrying variant takes the budget across in
        // the frame, so a frame that already fills the slot exactly declines
        // the offer rather than overrunning it. The refusal is the existing
        // one: the group's calls run in place.
        assert_eq!(
            layout(host, exact, true),
            Ok(None),
            "a frame that exactly fills the slot cannot also carry a budget"
        );

        let short_domain =
            host.with_address_index_max_for_test(crate::target::LANE_FRAME_BYTES - 1);
        assert_eq!(
            layout(short_domain, exact, false),
            Err(TargetLayoutFailure::Unrepresentable(
                TargetObject::ParallelLaneFrame
            )),
            "the aggregate itself must fit the selected target's address domain"
        );
    });
}

/// The two constants checked by selected-target lane layout are the scheduler
/// core slot's actual byte capacity and base alignment.
///
/// The slot moved from `par_runtime.c` to `sched/core.h` when the core became
/// the runtime (design §7), and so did the two numbers; nothing else about
/// this case changes, because the lowering's question is the same one.
#[test]
fn ordinary_lane_frame_limits_match_the_runtime_slot() {
    let core = crate::SCHED_CORE_HEADER;
    let declared = core
        .lines()
        .find_map(|line| line.strip_prefix("#define WF_SCHED_FRAME_BYTES "))
        .expect("the core must state its frame capacity");
    assert_eq!(
        declared
            .trim()
            .trim_end_matches('u')
            .parse::<u64>()
            .expect("a decimal capacity"),
        crate::target::LANE_FRAME_BYTES
    );
    assert!(
        crate::SCHED_CORE_SOURCE.contains(&format!(
            "_Alignas({PARALLEL_LANE_FRAME_ALIGNMENT}) unsigned char frame[WF_PAR_FRAME_BYTES];"
        )),
        "the core slot must provide the alignment target layout relies on"
    );
}

/// A frame at the runtime boundary is handed out with the selected-target
/// size as a constant. The same valid source shape one byte wider stays on the
/// ordinary sequential call path: no thunk, lane acquisition, or address-size
/// expression is emitted for it. Both modules pass the host LLVM toolchain and
/// preserve the source result.
#[test]
fn ordinary_overlap_uses_only_target_proved_lane_frames() {
    // KEPT AS WRITTEN for the lowering port: 255 and 256 are the exact and
    // one-past-exact element counts of a constant-capacity `Array<u8, n>`
    // under the current [STOR-6] layout. Re-derive both if that layout moves.
    let exact = emit_with_overlap(&lane_frame_program(255));
    assert!(module_requires_parallel_runtime(&exact));
    assert!(exact.contains(&format!(
        "call ptr @wf__par_acquire_lane(i64 {})",
        crate::target::LANE_FRAME_BYTES
    )));
    assert!(
        !exact.contains("@wf__par_acquire_lane(i64 ptrtoint"),
        "lane size must come from selected-target layout, not emitted address arithmetic"
    );

    let over = emit_with_overlap(&lane_frame_program(256));
    assert!(
        !module_requires_parallel_runtime(&over),
        "a frame beyond the runtime slot must keep the optional overlap sequential"
    );
    assert!(!over.contains("@wf__par_thunk_"));

    let exact_output = compile_and_run(&exact);
    assert_eq!(exact_output.status.code(), Some(0));
    let over_output = compile_and_run(&over);
    assert_eq!(over_output.status.code(), Some(0));
}

/// One handed-out call emits its outlined thunk, a lane acquisition, the frame
/// stores and publication inside the granted edge, and a join whose refusal
/// edge makes the same call this thread would have made anyway.
#[test]
fn a_permitted_pair_is_outlined_offered_and_joined() {
    let module = fold_module(true);

    // The thunk is the outlined call: it loads the arguments out of the frame,
    // calls the same monomorphized function the inline edge calls, and stores
    // the result back into the frame. Its number is the module's, so the
    // assertion is on the shape rather than on which group came first.
    //
    // `fold` is recursive, so under the default recursion budget the function
    // both edges call is the component's budget-carrying variant. The
    // published callback reads the budget out of the frame the offer wrote it
    // into; the inline edge carries the same value in a register.
    assert!(
        module.contains("(ptr %frame) #0 align 64 {\nentry:\n  %p0 = getelementptr inbounds "),
        "no outlined thunk over a frame:\n{module}"
    );
    assert!(
        module.contains("%result = call i64 @wf__par_budget_fold(ptr %a0, i64 %ab)"),
        "the thunk must call the same function the inline edge calls, with the \
         budget the offer published:\n{module}"
    );
    assert!(
        function_body(&module, "@wf__par_budget_fold")
            .contains("= call i64 @wf__par_budget_fold(ptr "),
        "the inline edge must name the function the thunk calls:\n{module}"
    );
    assert!(
        module.contains("  store i64 %result, ptr %slot\n  ret void\n"),
        "the thunk must leave its result in the frame:\n{module}"
    );
    // Every runtime entry point is the module's own weak definition, so a
    // module that hands work out is still a complete program.
    for weak in [
        "define weak ptr @wf__par_acquire_lane(i64 %bytes) #0 align 64 {",
        "define weak void @wf__par_publish(ptr %frame, ptr %fn) #0 align 64 {",
        "define weak void @wf__par_join(ptr %frame) #0 align 64 {",
        "define weak void @wf__par_release(ptr %frame) #0 align 64 {",
    ] {
        assert!(module.contains(weak), "no weak `{weak}`:\n{module}");
    }

    // `fold`'s own recursive pair: a lane is acquired and the first call is
    // published to it, the second runs inline on this thread, and only then is
    // the published one joined. The ordering is what makes the overlap window
    // exactly the second call. The body is the component's budget-carrying
    // variant, because that is where a recursive member's body is emitted
    // under the default budget; both recursive calls therefore name the
    // variant and carry the level the caller has left.
    let body = function_body(&module, "@wf__par_budget_fold");
    let acquisition = body
        .find("= call ptr @wf__par_acquire_lane(i64 ")
        .expect("fold must acquire a lane for its first recursive call");
    let publish = body
        .find("call void @wf__par_publish(ptr")
        .expect("fold must publish the acquired lane its outlined call");
    let inline = body
        .find("par.offered.")
        .and_then(|start| {
            body[start..]
                .find("call i64 @wf__par_budget_fold(")
                .map(|at| start + at)
        })
        .expect("fold must run its second recursive call inline");
    let join = body
        .find("call void @wf__par_join(ptr")
        .expect("fold must join what it offered");
    assert!(
        acquisition < publish,
        "lane acquisition must precede the publish:\n{body}"
    );
    assert!(
        publish < inline,
        "the offer must precede the inline call:\n{body}"
    );
    assert!(
        inline < join,
        "the join must follow the inline call:\n{body}"
    );
    // The stores and the publish live inside the granted edge, so a refused
    // hand-out writes nothing and builds nothing.
    let offer_block = body
        .split("\npar.offer.")
        .nth(1)
        .expect("the granted edge must have its own block");
    let offer_block = offer_block
        .split_once("\npar.offered.")
        .expect("the granted edge must rejoin")
        .0;
    assert!(
        offer_block.contains("  store ") && offer_block.contains("@wf__par_publish"),
        "the frame stores and the publish must be inside the granted edge:\n{body}"
    );
    // The refused edge makes the same call the inline edge makes, so the two
    // edges are one lowering of one source call reached two ways.
    let refused = body
        .find("\npar.inline.")
        .and_then(|start| {
            body[start..]
                .find("call i64 @wf__par_budget_fold(")
                .map(|at| start + at)
        })
        .expect("the refused edge must make the call on this thread");
    assert!(
        inline < refused,
        "the refusal edge belongs to the join, not the offer:\n{body}"
    );
    // Nothing between the offer and the join reads the offered value: the
    // value is defined by the phi in the block both edges branch to.
    let read = body
        .find("\npar.done.")
        .expect("the joined value must be read in the join's own block");
    assert!(
        join < read,
        "the value must be read after the join:\n{body}"
    );
    assert!(
        body[read..].contains(" = phi i64 [ "),
        "the joined value must be the phi of the two edges:\n{body}"
    );
}

/// A call written as an `if` condition is a compute-overlap join site, and the
/// program it joins publishes the same bytes at every worker count.
///
/// This is the compute half of the same change that let a `match` scrutinee be
/// judged: an `if` checks into a `Bool` match, so the call in its condition is
/// reached by exactly the machinery a `let` right-hand side is reached by, with
/// no rule of its own. Nothing in the program performs a target operation, so
/// the group here is the ordinary [PAR-1] compute lowering — acquire, publish,
/// the condition call inline on this thread, join, phi — and it is worth
/// pinning because the batch that opened this position was about I/O and would
/// not otherwise have covered it.
///
/// `WF_WORKERS` is the knob that matters: it decides whether a lane is granted,
/// which is what separates the published edge of the join from the refused one.
/// `0` and `1` are both the opt-out — fewer than two lanes of execution is the
/// sequential world either way — and `4` starts a pool that grants, so the loop
/// runs both edges.
#[test]
fn a_call_written_as_an_if_condition_joins_a_compute_overlap_group() {
    // KEPT AS WRITTEN for the lowering port: the fixture's statement order is
    // the v0.59 one, so the run the judgment permits still leads with the
    // allocation of `report`. Under v0.60's [PAR-1] every adjacent pair is
    // judged, including a pair whose first member is a construction rather
    // than a call, so whether this group's leading member is the hand-out the
    // ordering below names is a lowering decision. If the group's first
    // published member turns out not to be `mixdown`, re-derive the ordering
    // here rather than moving the fixture's statements.
    let module = emit_with_overlap(IF_CONDITION_SIBLING);
    let body = function_body(&module, "@wf_main");
    let acquisition = body
        .find("= call ptr @wf__par_acquire_lane(i64 ")
        .expect("the first call must acquire a lane");
    let publish = body
        .find("call void @wf__par_publish(ptr")
        .expect("the acquired lane must be given the outlined call");
    let condition = body
        .find("call i1 @wf_odd(")
        .expect("the condition call must run on this thread");
    let join = body
        .find("call void @wf__par_join(ptr")
        .expect("the handed-out call must be joined");
    assert!(
        acquisition < publish && publish < condition && condition < join,
        "the condition call is the overlap window and the join follows it:\n{body}"
    );
    let done = body
        .find("\npar.done.")
        .expect("the joined value must be defined in the join's own block");
    assert!(
        join < done && body[done..].contains(" = phi i64 [ "),
        "the joined value must be the phi of the two edges:\n{body}"
    );

    let directory = test_directory();
    let executable = build_executable(&module, &directory);
    let mut runs = Vec::new();
    for workers in ["0", "1", "4"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", workers)
            .bounded_output()
            .expect("run the if-condition overlap probe");
        assert_eq!(output.status.code(), Some(0), "WF_WORKERS={workers}");
        // The handed-out value's low byte and the marker the selected arm
        // writes, in that order.
        assert_eq!(
            output.stdout, b"\x16Y",
            "WF_WORKERS={workers} published the wrong bytes"
        );
        runs.push((format!("WF_WORKERS={workers}"), output.stdout));
    }
    identical(&runs).expect("an if-condition join must not move one byte of the result");

    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// A group of three sibling calls whose values a loop carries: two members are
/// handed out, the third runs on this thread, and the loop header's phis name
/// the label the group's joins actually end at.
/// An independent scalar statement starts the permission run but cannot be
/// handed out; it must not hide the three-call subrun that follows it.
///
/// The loop is what makes the exit label observable. `main`'s entry block
/// reaches the header, so every carried value's phi has to name the label the
/// entry block ends at, and that label is decided before the joins are
/// written.
const THREE_MEMBER_GROUP_BEFORE_A_LOOP: &[u8] = br#"fn choose(value: u64) -> result: u64 pure {
  return imax(value, value);
}

fn main() -> status: std::process::ExitStatus pure {
  let prefix = 0_u64;
  let a = choose(value: 1_u64);
  let b = choose(value: 2_u64);
  let c = choose(value: 3_u64);
  let ab = imax(a, b);
  let acc = imax(ab, c);
  let i = 0_u64;
  loop @spin {
    let done = i >= 4_u64;
    if done {
      break @spin;
    }
    set acc = acc +wrap 1_u64;
    set i = i +wrap 1_u64;
  }
  match cvt.checked::<u64, u8>(acc) {
    Ok(value: code) => {
      return std::process::exit_status(code: code);
    }
    Err(error: problem) => {
      return std::process::exit_status(code: 255_u8);
    }
  }
}
"#;

/// A group's compute members are joined newest first, and the block continues
/// at the *first* published member's `par.done`.
///
/// This is design §4's order: the compute deque is Chase-Lev, so the owner can
/// only pop the newest end, and joining the newest hand-out first is what keeps
/// every join's target either at that end or already stolen. The order lives in
/// `compute_join_order`, and this pins what the emitter does with it — both the
/// sequence of joins and the label the two sites that predict it agree on. The
/// prediction is not cosmetic: a phi naming a block its predecessor does not
/// end at is a module `clang` rejects, so linking is part of the assertion.
///
#[test]
fn a_group_joins_its_compute_members_newest_first_and_continues_at_the_oldest() {
    // The group's hand-outs in publish order, read from the IR the emitter is
    // about to be handed, so the labels below are named rather than guessed.
    let handed_out = with_parallel_ir(THREE_MEMBER_GROUP_BEFORE_A_LOOP, |program| {
        program
            .functions()
            .iter()
            .flat_map(crate::IrFunction::overlaps)
            .map(|overlap| {
                overlap
                    .handed_out()
                    .iter()
                    .map(|member| member.ordinal())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    });
    let [group] = handed_out.as_slice() else {
        panic!("the source must lower to exactly one overlap group: {handed_out:?}");
    };
    let [first, second] = group.as_slice() else {
        panic!("the group must hand two of its three members out: {group:?}");
    };

    let module = emit_with_overlap(THREE_MEMBER_GROUP_BEFORE_A_LOOP);
    let body = emitted_function(&module, "main");
    let at = |needle: &str| {
        body.find(needle)
            .unwrap_or_else(|| panic!("missing `{needle}`:\n{body}"))
    };

    // Publish order is source order: the first member is offered a lane first.
    assert!(
        at(&format!("par.offer.v{first}:")) < at(&format!("par.offer.v{second}:")),
        "the members must be published in source order:\n{body}"
    );
    // Join order is the reverse: design §4's order, newest hand-out first.
    assert!(
        at(&format!("par.wait.v{second}:")) < at(&format!("par.wait.v{first}:")),
        "the newest hand-out must be joined first:\n{body}"
    );
    assert!(
        at(&format!("par.done.v{second}:")) < at(&format!("par.done.v{first}:")),
        "the newest hand-out's value must exist before the oldest is joined:\n{body}"
    );

    // The block therefore continues at the oldest hand-out's `par.done`, and
    // the loop header's phis are where that prediction is spent.
    let carried = body
        .lines()
        .filter(|line| line.contains(" = phi i64 [ ") && line.contains(", %par.done."))
        .collect::<Vec<_>>();
    assert!(
        !carried.is_empty(),
        "the loop must carry values out of the group's block:\n{body}"
    );
    for phi in carried {
        assert!(
            phi.contains(&format!(", %par.done.v{first} ]")),
            "the group's block ends at the first published member's join: {phi}"
        );
    }

    // Join order is not observable [PAR-1]: the program's value is the
    // source-order one whether a lane was granted or refused.
    let directory = test_directory();
    let executable = build_executable(&module, &directory);
    for workers in ["0", "1", "4"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", workers)
            .bounded_output()
            .expect("run the three-member group");
        assert_eq!(
            output.status.code(),
            Some(7),
            "WF_WORKERS={workers}: the loop must report the source-order result"
        );
    }
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// Two unit helpers called as [GRAM-4] expression statements over disjoint
/// fields. A discarded result has no use, so the first call is handed out
/// exactly as a let-bound one is, and the fields both calls wrote are read only
/// after the join.
const EXPRESSION_STATEMENT_PAIR: &[u8] = br#"struct Pair {
  left: u64;
  right: u64;
}

fn fill_left(pair: &Pair, seed: u64) -> result: unit writes(pair.left) {
  let value = seed *wrap 3_u64;
  set pair^.left = value;
  return unit;
}

fn fill_right(pair: &Pair, seed: u64) -> result: unit writes(pair.right) {
  let value = seed *wrap 5_u64;
  set pair^.right = value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let pair = Pair(left: 0_u64, right: 0_u64);
  fill_left(pair: &pair, seed: 2_u64);
  fill_right(pair: &pair, seed: 4_u64);
  let total = pair.left +wrap pair.right;
  match cvt.checked::<u64, u8>(total) {
    Ok(value: code) => {
      return std::process::exit_status(code: code);
    }
    Err(error: problem) => {
      return std::process::exit_status(code: 255_u8);
    }
  }
}
"#;

#[test]
fn an_expression_statement_pair_is_handed_out_and_joined() {
    let handed_out = with_parallel_ir(EXPRESSION_STATEMENT_PAIR, |program| {
        program
            .functions()
            .iter()
            .flat_map(crate::IrFunction::overlaps)
            .map(|overlap| overlap.handed_out().len())
            .collect::<Vec<_>>()
    });
    assert_eq!(
        handed_out,
        vec![1],
        "the two expression statements must lower to one group handing out the first"
    );

    let module = emit_with_overlap(EXPRESSION_STATEMENT_PAIR);
    let body = emitted_function(&module, "main");
    let at = |needle: &str| {
        body.find(needle)
            .unwrap_or_else(|| panic!("missing `{needle}`:\n{body}"))
    };
    assert!(
        at("call void @wf__par_publish(ptr") < at("call void @wf__par_join(ptr"),
        "the first call must be published before it is joined:\n{body}"
    );

    // 2*3 + 4*5 = 26 in every execution: the schedule is not an observation.
    let directory = test_directory();
    let executable = build_executable(&module, &directory);
    for workers in ["0", "1", "4"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", workers)
            .bounded_output()
            .expect("run the expression-statement pair");
        assert_eq!(
            output.status.code(),
            Some(26),
            "WF_WORKERS={workers}: the pair must report the source-order result"
        );
    }
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// Runs one linked mixed fixture at three worker counts and demands the
/// source-order exit status from each.
///
/// [PAR-1] fixes every value to the source-order result and states that the
/// schedule is not an observation, so no worker count may move the status.
/// `WF_WORKERS=0` is the refused-lane edge, where every hand-out runs at its
/// own fallback call, and 4 is where a thief can reach one first.
fn a_mixed_fixture_reports(module: &str, expected: i32) {
    let directory = test_directory();
    let executable = build_executable(module, &directory);
    for workers in ["0", "1", "4"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", workers)
            .bounded_output()
            .expect("run the mixed group");
        assert_eq!(
            output.status.code(),
            Some(expected),
            "WF_WORKERS={workers}: the mixed group must report the source-order result"
        );
    }
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// A recursion that hands one of its two calls out at every level, spelled at
/// one depth.
///
/// Every level scales the value it passes down, so no interprocedural fact
/// about the arguments collapses the sequential frame, and the two lowerings
/// of the same source are compared on the same terms. The whole result decides
/// the exit status, so neither build can drop the recursion.
const DEEP_RECURSION: &str = r#"fn leaf(v: f64) -> result: f64 pure {
  return fmul.strict(v, 0.5_f64);
}

fn spine(depth: u64, v: f64) -> result: f64 pure {
  let done = depth == 0_u64;
  if done {
    return v;
  }
  let below = depth -wrap 1_u64;
  let scaled = fmul.strict(v, 1.0009765625_f64);
  let a = spine(depth: below, v: scaled);
  let b = leaf(v: v);
  return fadd.strict(a, b);
}

fn main() -> status: std::process::ExitStatus pure {
  let total = spine(depth: DEPTH_u64, v: 1.0009765625_f64);
  let bits = reinterpret::<f64, u64>(total);
  let low = iand(bits, 1_u64);
  match cvt.checked::<u64, u8>(low) {
    Ok(value: byte) => {
      return std::process::exit_status(code: byte);
    }
    Err(error: wide) => {
      return std::process::exit_status(code: 2_u8);
    }
  }
}
"#;

/// Two machine-code ledgers protect both exact clone cost and the 48-byte
/// offer-state bound; neither assertion is a deep program execution.
#[test]
fn machine_frames_preserve_clone_cost_and_bound_offer_overhead() {
    let source = DEEP_RECURSION.replace("DEPTH", "1000").into_bytes();
    let overlapped_module = emit_with_overlap(&source);
    assert!(
        module_requires_parallel_runtime(&overlapped_module),
        "the fixture must hand work out, or this case is vacuous"
    );

    let plain_directory = test_directory();
    let overlapped_directory = test_directory();
    let plain = super::stack_ledger::ledger_lines(&emit(&source), &plain_directory);
    let overlapped = super::stack_ledger::ledger_lines(&overlapped_module, &overlapped_directory);

    let sequential = super::stack_ledger::reported_frame_bytes(&plain, "wf_spine");
    let clone = super::stack_ledger::reported_frame_bytes(&overlapped, "wf__par_seq_spine");
    assert_eq!(
        clone, sequential,
        "the --par build's sequential clone costs {clone} bytes a level where \
         the plain build's own function costs {sequential}, so handing calls \
         out is taxing activations that were never granted a lane"
    );

    let budget = super::stack_ledger::reported_frame_bytes(&overlapped, "wf__par_budget_spine");
    assert!(
        budget <= clone + 48,
        "budget frame {budget} exceeds clone {clone} by more than 48 bytes"
    );

    std::fs::remove_dir_all(&plain_directory).expect("remove the test directory");
    std::fs::remove_dir_all(&overlapped_directory).expect("remove the test directory");
}

/// The lane's frame is the lane's: actualizing calls adds no allocation beyond
/// each function's ordinary planned roots.
///
/// This is the whole resource bound of the hand-out. An earlier lowering put
/// the frame in the calling function's entry block, so every activation of an
/// eligible recursive function carried the slot and its argument spills
/// whether or not a lane was ever granted, and a `--par` build reached about a
/// quarter of the sequential build's recursion depth before dying on a bare
/// SIGSEGV. The ordinary frame plan precedes call actualization, so a lane
/// frame or argument spill added by the hand-out cannot enter the expectation.
///
/// A module-wide alloca count cannot express this bound: overlap disables
/// ordinary storage coalescing. In this fixture, `main`'s two `ExitStatus`
/// results retain separate roots instead of sharing the caller's destination.
/// They used to be fields of one frame alloca; independent allocations expose
/// them as two more instructions. Neither is a lane frame. Compare complete
/// allocation inventories per function with each world's plan, retaining the
/// sequential module's bootstrap allocations and excluding sequential clones.
/// Clone cost and machine spills have their own neighboring tests.
#[test]
fn handing_a_call_out_adds_no_stack_slot() {
    use std::collections::BTreeMap;

    fn roots(text: &str) -> Vec<String> {
        text.lines()
            .filter(|line| line.contains(" = alloca "))
            .map(|line| line.trim().to_owned())
            .collect()
    }

    fn allocations(module: &str) -> BTreeMap<String, Vec<String>> {
        module
            .lines()
            .filter(|line| line.starts_with("define "))
            .map(|line| {
                let (_, tail) = line.split_once(" @").expect("a definition has a symbol");
                let (name, _) = tail.split_once('(').expect("a definition has parameters");
                let symbol = format!("@{name}");
                let slots = roots(function_body(module, &symbol));
                (symbol, slots)
            })
            .filter(|(_, slots)| !slots.is_empty())
            .collect()
    }

    let sequential = fold_module(false);
    let overlapped = fold_module(true);
    assert!(
        module_requires_parallel_runtime(&overlapped),
        "the fixture must hand work out, or this test is vacuous"
    );
    let actualized = without_clones(&overlapped);
    assert!(
        actualized.contains("call void @wf__par_publish("),
        "removing the clones must leave the overlapped world:\n{actualized}"
    );
    let mut expected = allocations(&sequential);
    with_parallel_ir(OVERLAPPING_FOLD, |program| {
        let target = TargetLayout::host().expect("supported test target");
        for function in program.functions() {
            if function.blocks().is_empty() {
                continue;
            }
            let symbol = format!("@wf_{}", function.name());
            let budget = format!("@wf__par_budget_{}", function.name());
            let prelude =
                crate::backend::emitter::ordinary_frame_prelude_for_test(program, target, function)
                    .expect("the ordinary roots must have a target layout");
            expected.remove(&symbol);
            // A budgeted function's ordinary symbol is a slot-free wrapper;
            // the variant owns the same source roots, with an SSA budget.
            let body = if actualized.contains(&format!(" {budget}(")) {
                budget
            } else {
                symbol
            };
            let slots = roots(&prelude);
            if !slots.is_empty() {
                expected.insert(body, slots);
            }
        }
    });
    let actual = allocations(&actualized);
    assert_eq!(actual, expected, "a hand-out must add no unplanned root");

    // Keep the observation sensitive to a caller-owned lane frame even when
    // its function already owns ordinary roots and makes actual hand-outs.
    let main = function_body(&actualized, "@wf_main");
    assert!(main.contains("call void @wf__par_publish("));
    let with_lane = main.replacen(
        "  %wf.slot.0 = alloca",
        "  %unexpected.lane = alloca [256 x i8], align 16\n  %wf.slot.0 = alloca",
        1,
    );
    let with_caller_frame = actualized.replacen(main, &with_lane, 1);
    assert_ne!(allocations(&with_caller_frame), expected);
}

/// The sequential clone is the sequential lowering: not similar to it, the
/// same bytes.
///
/// This is the load-bearing property of two-world compilation. The clone
/// exists so that every transform the default build gets fires on it — the one
/// that matters is LLVM's accumulator tail-recursion elimination, which the
/// hand-out's phi at `%par.done` forecloses and which was worth 2.96x on
/// `fib(38)` with the pool off. "Gets the same transforms" is not something a
/// test can ask LLVM directly; what it can ask is whether the input is the same
/// input, which is the whole property and is stronger than any list of
/// properties spelled out one at a time. A clone that drifted — a slot, a phi,
/// an operand read in a different order — would be a second lowering nobody
/// audited, and this case is what stops that.
///
/// The comparison restores the clone's own symbols, because the calls inside a
/// clone name clones: that renaming *is* the difference between the two
/// worlds, and after it there must be nothing left.
#[test]
fn the_sequential_clone_is_the_sequential_lowering() {
    let sequential = fold_module(false);
    let overlapped = fold_module(true);

    // The closure, spelled out: every function from which a handed-out call is
    // reachable. `pair`, `quad`, and `oct` hand out their sibling
    // constructors, `fold` its recursion, and `main` its four `oct` calls.
    // `leaf`, `branch`, `mix`, `low_byte`, and `spell` reach no hand-out at
    // all, so both worlds call the one copy of each and neither needs a clone.
    let mut cloned: Vec<_> = clone_symbols(&overlapped);
    cloned.sort_unstable();
    assert_eq!(
        cloned,
        [
            "@wf__par_seq_fold",
            "@wf__par_seq_main",
            "@wf__par_seq_oct",
            "@wf__par_seq_pair",
            "@wf__par_seq_quad",
        ],
        "the clone set must be the closure of the eligible calls:\n{overlapped}"
    );

    for symbol in &cloned {
        let clone = function_body(&overlapped, symbol);
        let restored = clone.replace("@wf__par_seq_", "@wf_");
        let reference = function_body(&sequential, &symbol.replace("@wf__par_seq_", "@wf_"));
        assert_eq!(
            restored, reference,
            "{symbol} is not the sequential lowering of its function"
        );
    }
}

/// Under the default policy the two worlds never call each other, and which
/// one runs is decided once. Optional refusal/frontier controls have their own
/// cases for entering sequential clones without a new runtime demand query.
///
/// Both halves matter and they fail differently. A clone that called back into
/// the overlapped world would re-enter the lowering it exists to avoid, and
/// would do so *below* the one place the choice is made, so the program would
/// pay the tax again with nothing left to catch it. And a selection made
/// anywhere but the bootstrap would be a test executed per call or per
/// activation: at best a branch in a hot loop, at worst the per-task demand
/// signal this design exists to avoid — the shared word that took the
/// fine-grain oracle cell from 0.4905 s to 0.9254 s when it was measured.
///
/// The query is a separate weak definition, so the four entry points of the
/// lane protocol are exactly the bytes they were; a link that reads them, and
/// the cases that pin them, cannot be disturbed by it.
#[test]
fn the_bootstrap_selects_one_world_once() {
    let overlapped = fold_module(true);

    // Asked once, in the one place that runs once and is inside no loop and no
    // recursion.
    assert_eq!(
        overlapped
            .matches("call i32 @wf__par_pool_active()")
            .count(),
        1,
        "the world must be selected exactly once per process:\n{overlapped}"
    );
    // The bootstrap lives in the entry body: `@main` keeps the host's
    // signature and hands the program to the exhaustion floor, which runs this
    // on a stack the compiler sized.
    let bootstrap = function_body(&overlapped, "@wf__main_body");
    assert!(
        bootstrap.contains("  %par.pool = call i32 @wf__par_pool_active()")
            && bootstrap.contains("call ptr @\"wf_main\"(ptr %status, ptr %wf.parent,")
            && bootstrap.contains("call ptr @\"wf__par_seq_main\"(ptr %status, ptr %wf.parent,"),
        "the bootstrap must branch between the two lowerings of the entry:\n{bootstrap}"
    );
    // These POSIX fallback definitions are an emitted-module property. The
    // shipped driver still links the complete ordinary runtime for every build.
    assert!(
        overlapped.contains(
            "define weak i32 @wf__par_pool_active() #0 align 64 {\nentry:\n  ret i32 0\n}"
        ),
        "the module must carry its own answer:\n{overlapped}"
    );
    for weak in [
        "define weak ptr @wf__par_acquire_lane(i64 %bytes) #0 align 64 {",
        "define weak void @wf__par_publish(ptr %frame, ptr %fn) #0 align 64 {",
        "define weak void @wf__par_join(ptr %frame) #0 align 64 {",
        "define weak void @wf__par_release(ptr %frame) #0 align 64 {",
    ] {
        assert!(
            overlapped.contains(weak),
            "adding the query must not disturb `{weak}`:\n{overlapped}"
        );
    }

    // No clone reaches the overlapped world. A clone may still call a function
    // that has no clone — that copy is shared because its lowering is the same
    // either way — so the forbidden targets are exactly the cloned ones.
    let cloned = clone_symbols(&overlapped);
    for symbol in &cloned {
        let body = function_body(&overlapped, symbol);
        for other in &cloned {
            let forbidden = format!(" @{}(", other.replace("@wf__par_seq_", "wf_"));
            assert!(
                !body.contains(&forbidden),
                "{symbol} calls the overlapped{forbidden}, so the clone world re-enters the \
                 lowering it exists to avoid:\n{body}"
            );
        }
    }
    // And nothing but the bootstrap and the budget family reaches the clone
    // world. The recursion budget is the one other entrance there is — a
    // member whose budget is spent enters its own clone — so each variant is
    // required to name exactly that clone and is then removed; what is left is
    // the overlapped world, and it may name no clone at all.
    // `recursive_controls_preserve_scalar_and_destination_results` reads the
    // spent-budget edge itself, at every setting of the control.
    let actualized = without_clones(&overlapped);
    let mut bootstrap_free = actualized.replace(function_body(&actualized, "@wf__main_body"), "");
    for symbol in budget_symbols(&actualized) {
        let variant = function_body(&actualized, &symbol);
        let clone = symbol.replace("@wf__par_budget_", "@wf__par_seq_");
        assert!(
            variant.contains(&format!("{clone}(")),
            "{symbol} must enter {clone} when its budget is spent:\n{variant}"
        );
        bootstrap_free = bootstrap_free.replace(variant, "");
    }
    assert!(
        !bootstrap_free.contains("@wf__par_seq_"),
        "only the bootstrap and the budget family may name a clone:\n{bootstrap_free}"
    );
}

/// A Windows module with compute offers carries unresolved lane-protocol
/// obligations instead of the sequential weak definitions used by the POSIX
/// optional-runtime path.  Consequently, omitting the scheduler core is a link
/// error and can never turn a requested Windows backend into the sequential
/// world. The shared `sched/core.c` protocol, `sched/entry.c` configuration and
/// platform primitives resolve them. Runtime resource exhaustion may still
/// refuse an offer and execute its ordinary-call fallback.
#[test]
fn windows_parallel_emission_requires_external_runtime_symbols() {
    let windows = TargetLayout::for_triple(crate::target::WINDOWS_X86_64_TRIPLE)
        .expect("the supported Windows target must have a system row");
    let module = super::system::with_ir_layout(
        OVERLAPPING_FOLD,
        crate::OverlapLowering::On,
        windows,
        |program| {
            emit_llvm_with_layout(program, windows)
                .expect("the overlap fixture must emit for Windows")
                .into_string()
        },
    );

    for declaration in [
        "declare ptr @wf__par_acquire_lane(i64)",
        "declare void @wf__par_publish(ptr, ptr)",
        "declare void @wf__par_join(ptr)",
        "declare void @wf__par_release(ptr)",
        "declare i32 @wf__par_pool_active()",
    ] {
        assert!(
            module.contains(declaration),
            "Windows must leave `{declaration}` for the native runtime:\n{module}"
        );
    }
    for fallback in [
        "define weak ptr @wf__par_acquire_lane",
        "define weak void @wf__par_publish",
        "define weak void @wf__par_join",
        "define weak void @wf__par_release",
        "define weak i32 @wf__par_pool_active",
    ] {
        assert!(
            !module.contains(fallback),
            "Windows must not carry sequential fallback `{fallback}`:\n{module}"
        );
    }
    assert!(
        module_requires_parallel_runtime(&module),
        "the Windows declarations must remain a driver-visible link obligation"
    );
}

/// A pair the judgment denies emits exactly the sequential calls, with no
/// frame, no thunk, no offer, and no join anywhere in the module.
#[test]
fn a_denied_pair_emits_exactly_the_sequential_calls() {
    let module = emit_with_overlap(DEPENDENT_SIBLINGS);
    assert!(
        !module.contains("wf_par"),
        "a denied pair must name no part of the runtime:\n{module}"
    );
    let body = function_body(&module, "@wf_main");
    let calls: Vec<_> = body.match_indices("call i64 @wf_twice(").collect();
    assert_eq!(calls.len(), 2, "both calls stay ordinary calls:\n{body}");
}

/// A non-call in a permitted run stays in the instruction stream: it neither
/// ends the call group nor delays a trailing call's join. The dependent form
/// is the control: its binding write denies the run before lowering sees it.
#[test]
fn noncall_members_preserve_call_windows_and_dependency_boundaries() {
    let source = br#"fn heavy(n: u64, seed: u64) -> result: u64 pure {
  let total = seed;
  for (i in 0_u64..n) {
    let rotated = irotl(i, 13_u32);
    let mixed = rotated *wrap 6364136223846793005_u64;
    set total = total +wrap mixed;
  }
  return total;
}

fn pair_adjacent(n: u64, x: u64, y: u64) -> result: u64 pure {
  let a = heavy(n: n, seed: x);
  let b = heavy(n: n, seed: y);
  return a +wrap b;
}

fn pair_split(n: u64, x: u64, y: u64, m: u64) -> result: u64 pure {
  let a = heavy(n: n, seed: x);
  let k = m +wrap 1_u64;
  let b = heavy(n: n, seed: y);
  let s = a +wrap b;
  return s +wrap k;
}

fn pair_dependent(n: u64, x: u64, m: u64) -> result: u64 pure {
  let a = heavy(n: n, seed: x);
  let k = m +wrap 1_u64;
  let b = heavy(n: n, seed: k);
  return a +wrap b;
}

fn pair_trailing(n: u64, x: u64, y: u64, m: u64) -> result: u64 pure {
  let a = heavy(n: n, seed: x);
  let b = heavy(n: n, seed: y);
  let k = m +wrap 1_u64;
  let s = a +wrap b;
  return s +wrap k;
}
"#;
    let (module, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("test.wf", source)],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::On,
    )
    .expect("non-call group members compile");
    let module = module.into_string();
    assert!(
        ledger
            .iter()
            .any(|line| line.contains("run(heavy, a let statement, heavy)  3 members")),
        "{ledger:?}"
    );
    assert!(
        ledger.iter().any(|line| line.starts_with("PAR denied")
            && line.contains("pair(a let statement, heavy)")
            && line.contains("the write of s1 overlaps the operand read of s2")),
        "the checker must deny k/b before lowering: {ledger:?}"
    );
    for name in ["pair_adjacent", "pair_split", "pair_trailing"] {
        let body = function_body(&module, &format!("@wf_{name}"));
        let publish = "call void @wf__par_publish(";
        let join = "call void @wf__par_join(";
        assert_eq!(body.matches(publish).count(), 1, "{name}:\n{body}");
        assert_eq!(body.matches(join).count(), 1, "{name}:\n{body}");
        let publish = body.find(publish).expect("one hand-out");
        let inline = body.find("call i64 @wf_heavy(").expect("inline member");
        let join = body.find(join).expect("one join");
        assert!(publish < inline && inline < join, "{name}:\n{body}");
        // This is the first source addition: k in the split/trailing forms,
        // and the return's use of both joined values in the adjacent form.
        let addition = body.find(" = add i64 ").expect("source addition");
        if name == "pair_split" {
            let one = body
                .find("select i1 true, i64 1, i64 1")
                .expect("k's constant operand");
            assert!(
                publish < one && one < addition && addition < inline,
                "{body}"
            );
            let sum = body[addition + 1..]
                .find(" = add i64 ")
                .map(|offset| addition + 1 + offset)
                .expect("the sum uses the joined values");
            assert!(join < sum, "non-member code stays after the join:\n{body}");
        } else {
            assert!(join < addition, "{name}:\n{body}");
            if name == "pair_trailing" {
                let one = body
                    .find("select i1 true, i64 1, i64 1")
                    .expect("k's constant operand");
                assert!(join < one && one < addition, "{body}");
            }
        }
    }
    let dependent = function_body(&module, "@wf_pair_dependent");
    assert!(!dependent.contains("@wf__par_publish("), "{dependent}");
    assert!(!dependent.contains("@wf__par_join("), "{dependent}");
    assert_eq!(dependent.matches("call i64 @wf_heavy(").count(), 2);
    let first = dependent.find("call i64 @wf_heavy(").expect("first call");
    let addition = dependent.find(" = add i64 ").expect("k's definition");
    let second = dependent.rfind("call i64 @wf_heavy(").expect("second call");
    assert!(first < addition && addition < second, "{dependent}");
}

/// [PAR-1, SHARE-2] a call that uses an entries reference is not handed out
/// beside a call that writes its key set, and is beside one that writes
/// another set.
#[test]
fn a_call_is_not_handed_out_beside_a_write_of_its_key_set() {
    let source = br#"const letters: Array<u8, 2> =[97_u8, 98_u8];

fn weigh(entries: &Entries<u8>, rounds: u64) -> result: u64 reads(entries) {
  let left = rounds;
  let sum = 0_u64;
  loop {
    if left == 0_u64 {
      break;
    }
    set left = left - 1_u64;
    if 0_u64 < entries^.len {
      match entries^[0_u64] {
        Some(value: byte) => {
          let wide = cvt::<u8, u64>(byte^);
          set sum = sum +wrap wide;
        }
        None() => {
        }
      }
    }
  }
  return sum;
}

fn fill(keys: &KeySet, rounds: u64) -> result: unit writes(keys) {
  for (round in 0_u64..rounds) {
    key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  }
  return unit;
}

fn same(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^];
  let count = weigh(entries: entries, rounds: 1000000_u64);
  fill(keys: keys, rounds: 1000000_u64);
  return count;
}

fn apart_sets(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), reads(keys), writes(other) {
  let entries = &m^[keys^];
  let count = weigh(entries: entries, rounds: 1000000_u64);
  fill(keys: other, rounds: 1000000_u64);
  return count;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  let other = key_set_new(capacity: 1_u64);
  let sum = 0_u64;
  atomic t = &store {
    let first = apart_sets(m: t, keys: &keys, other: &other);
    let second = same(m: t, keys: &keys);
    set sum = first +wrap second;
  }
  if sum == 0_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let module = emit_with_overlap(source);
    let hand_outs = |name| {
        function_body(&module, name)
            .matches("call void @wf__par_publish(")
            .count()
    };
    assert_eq!(hand_outs("@wf_same"), 0);
    assert_eq!(hand_outs("@wf_apart_sets"), 1);
}

/// [SHARE-2, PAR-1] two calls that each read through their own entries
/// reference overlap, and the one handed out reads the entries its argument
/// names, whichever thread runs it.
#[test]
fn overlapped_calls_read_through_their_own_entries_references() {
    let source = br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn weigh(entries: &Entries<u8>, rounds: u64) -> result: u64 reads(entries) {
  let left = rounds;
  let sum = 0_u64;
  loop {
    if left == 0_u64 {
      break;
    }
    set left = left - 1_u64;
    if 0_u64 < entries^.len {
      match entries^[0_u64] {
        Some(value: byte) => {
          let wide = cvt::<u8, u64>(byte^);
          set sum = sum +wrap wide;
        }
        None() => {
        }
      }
    }
  }
  return sum;
}

fn both(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet) -> result: u64 reads(m), reads(first), reads(second) {
  let one = &m^[first^];
  let two = &m^[second^];
  let a = weigh(entries: one, rounds: 1000000_u64);
  let b = weigh(entries: two, rounds: 1000000_u64);
  let twice = b +wrap b;
  return a +wrap twice;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  let other = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &other, key: &names[1_u64..2_u64]);
  let sum = 0_u64;
  atomic t = &store {
    set t^[&names[0_u64..1_u64]] = Some<u8>(value: 3_u8);
    set t^[&names[1_u64..2_u64]] = Some<u8>(value: 5_u8);
    set sum = both(m: t, first: &keys, second: &other);
  }
  if sum == 13000000_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let module = emit_with_overlap(source);
    let both = function_body(&module, "@wf_both");
    assert_eq!(
        both.matches("call void @wf__par_publish(").count(),
        1,
        "{both}"
    );
    let directory = test_directory();
    let (grants, output) = CountedProgram::link(&module, &directory).run(Some("4"));
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(grants > 0, "a worker must run a call: {output:?}");
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// A permitted pair whose first member is a borrowed binding is not handed
/// out, because promoting that binding reads the call's value at its
/// definition site — between the offer and the join, where the value does not
/// exist yet.
///
/// The judgment still permits the pair; this is the lowering refusing to
/// actualize a permission it cannot carry on one straight-line edge, and it
/// refuses by dropping the group rather than by moving the read.
#[test]
fn a_permitted_pair_whose_first_member_is_borrowed_is_not_handed_out() {
    let borrowed = br#"fn make() -> result: u64 pure {
  return 7_u64;
}

fn peek(v: &u64) -> result: u64 reads(v) {
  return v^;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = make();
  let second = make();
  let seen = peek(v: &first);
  return std::process::exit_status(code: 0_u8);
}
"#;
    let module = emit_with_overlap(borrowed);
    assert!(
        !module.contains("wf_par"),
        "a borrowed first member must not be handed out:\n{module}"
    );

    // The same pair with only the *second* member borrowed is handed out: the
    // last member always runs on the calling thread, so its own value is read
    // after the join like every other.
    let trailing = br#"fn make() -> result: u64 pure {
  return 7_u64;
}

fn peek(v: &u64) -> result: u64 reads(v) {
  return v^;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = make();
  let second = make();
  let seen = peek(v: &second);
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(
        emit_with_overlap(trailing).contains("call void @wf__par_publish(ptr "),
        "a borrowed last member does not stop the group"
    );
}

/// A call whose result a later range borrow reads through its Box finishes,
/// and its result is stored, before anything after it runs. The two `make`
/// calls are permitted to overlap, and handing the first out would store its
/// result at its definition, before the join that produces it.
///
/// The case above passes also without the rule that ends a group at a member
/// bound to storage (`Groups::select`), so this one holds that rule. The two
/// readers are themselves handed out, so the program still has a group.
#[test]
fn a_call_borrowed_through_its_box_finishes_before_the_next_call_starts() {
    const SOURCE: &str = r#"fn make(count: u64) -> result: Box<Array<u64>> pure contract {
  requires count <= 1000_u64;
  ensures result.inner.len == count;
} {
  let made = box_array_filled::<u64>(count: count, value: 0_u64);
  return move made;
}

fn first(part: &[u64]) -> result: u64 reads(part) contract {
  requires part^.len > 0_u64;
} {
  return part^[0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  let data = make(count: 1000_u64);
  let other = make(count: 16_u64);
  let seen = first(part: &data.inner[0_u64..1000_u64]);
  let more = first(part: &other.inner[0_u64..16_u64]);
  let sum = seen +wrap more;
  if sum == 0_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    // The borrow after both calls, and the borrow between them.
    let between = SOURCE
        .replace(
            "  let other = make(",
            "  let all = &data.inner[0_u64..1000_u64];\n  let other = make(",
        )
        .replace("&data.inner[0_u64..1000_u64])", "all)");
    for source in [SOURCE, &between] {
        let module = emit_with_overlap(source.as_bytes());
        let main = function_body(&module, "@wf_main");
        // Each `make` is one ordinary call, and the next instruction stores
        // the Box it gives.
        let calls: Vec<_> = main
            .lines()
            .skip_while(|line| !line.contains(" = call ptr @wf_make("))
            .collect();
        assert_eq!(main.matches("call ptr @wf_make(").count(), 2, "{main}");
        for (index, line) in calls.iter().enumerate() {
            let Some((value, _)) = line.split_once(" = call ptr @wf_make(") else {
                continue;
            };
            let store = format!("store ptr {}, ptr ", value.trim());
            assert!(calls[index + 1].trim_start().starts_with(&store), "{main}");
        }
        assert_eq!(
            main.matches("call void @wf__par_publish(ptr ").count(),
            1,
            "the pair of readers is still handed out:\n{main}"
        );
        let publish = main.find("@wf__par_publish(").expect("counted above");
        let made = main.rfind("@wf_make(").expect("counted above");
        assert!(made < publish, "{main}");
    }
}

/// [PAR-1, WIN-3, EFF-1] a payload move writes its whole root: the call it
/// feeds releases the payload, and the move releases the enum's others. A call
/// that reads any payload of the same enum therefore finishes first, also when
/// the moved payload has nothing beside it and the move leaves no release of
/// its own. The same reader over another value is handed out.
#[test]
fn a_reader_of_an_enum_finishes_before_a_payload_is_moved_out_of_it() {
    const SOURCE: &str = r#"enum Slot {
  Held(first: Box<u64>, second: Box<u64>);
  Alone(only: Box<u64>);
}

fn look(value: &u64) -> result: u64 reads(value) {
  return value^;
}

fn eat(value: Box<u64>) -> result: u64 pure {
  return value.inner;
}

fn sibling(slot: Slot, other: Box<u64>) -> result: u64 pure {
  match &slot {
    Held(..) => {
      let seen = look(value: &READ_SIBLING);
      let eaten = eat(value: move slot.Held.first);
      return seen +wrap eaten;
    }
    Alone(..) => {
      return 0_u64;
    }
  }
}

fn alone(slot: Slot, other: Box<u64>) -> result: u64 pure {
  match &slot {
    Alone(..) => {
      let seen = look(value: &READ_ALONE);
      let eaten = eat(value: move slot.Alone.only);
      return seen +wrap eaten;
    }
    Held(..) => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for (sibling, alone, handed_out) in [
        ("slot.Held.second.inner", "slot.Alone.only.inner", 0),
        ("other.inner", "other.inner", 1),
    ] {
        let source = SOURCE
            .replace("READ_SIBLING", sibling)
            .replace("READ_ALONE", alone);
        let module = emit_with_overlap(source.as_bytes());
        for symbol in ["@wf_sibling", "@wf_alone"] {
            let body = function_body(&module, symbol);
            assert_eq!(
                body.matches("call void @wf__par_publish(ptr ").count(),
                handed_out,
                "{symbol} reading {sibling}, {alone}:\n{body}"
            );
        }
    }
}

/// The shipped default is a pool: a `--par` binary run with `WF_WORKERS`
/// absent grants lanes, and only an explicit opt-out refuses them.
///
/// This is the whole of the default-behavior change, and it needs its own case
/// because every other case here names a worker count. Before it, an unset
/// variable meant the sequential world, so a `--par` binary handed to anybody
/// who did not know about the variable was byte-for-byte a sequential program
/// and the entire path was off for every real run. The started-worker count
/// is the runtime's own counter, so "the pool started" is read rather than
/// assumed.
///
/// The opt-outs are pinned in the same case against the same executable, so a
/// change that turned the default on by making *every* setting start a pool
/// fails here rather than passing as a stronger version of the same news.
///
/// `abc` used to stand here for the unparsable settings and to be a *third
/// opt-out*: a value that is not a number was read as the sequential world.
/// Step (iv) made every startup setting of this runtime follow one rule on
/// every platform, and under it a value the setting cannot mean is a
/// configuration error rather than a value to repair -- it ends the run before
/// the program body, with one line on the diagnostic channel and nothing on
/// the output channel. So it is checked here as that, beside the two opt-outs
/// it is no longer one of.
#[test]
fn linked_runtime_observes_startup_opt_out_and_a_real_worker() {
    let module = fold_module(true);
    let directory = test_directory();

    // Startup accounting distinguishes the default worker world from the
    // pool-off world. The separate controlled task assertion checks entry.
    let counted = CountedProgram::link(&module, &directory);
    let (_, published) = counted.run(None);
    assert_eq!(published.status.code(), Some(0));
    let started = workers_started(&published);
    let report = String::from_utf8_lossy(&published.stderr);
    let requested = report
        .lines()
        .find_map(|line| line.strip_prefix("compute: threads="))
        .and_then(|tail| tail.split_whitespace().next())
        .and_then(|count| count.parse::<u64>().ok())
        .expect("configured width");
    assert_eq!(
        started > 0,
        requested > 1,
        "the default must start a pool exactly when its configured width enables one: {report}"
    );

    let (granted, parallel) = counted.run(Some("4"));
    assert_eq!(parallel.status.code(), Some(0));
    assert!(granted > 0, "the controlled task must enter a real worker");
    assert_eq!(parallel.stdout, published.stdout);

    let mut runs = vec![("WF_WORKERS absent".to_owned(), published.stdout)];
    for setting in ["0", "1"] {
        let (granted, output) = counted.run(Some(setting));
        assert_eq!(output.status.code(), Some(0), "WF_WORKERS={setting}");
        assert_eq!(
            granted, 0,
            "WF_WORKERS={setting} is an opt-out and must never grant a lane"
        );
        assert_eq!(
            workers_started(&output),
            0,
            "WF_WORKERS={setting} is an opt-out and must never start the pool"
        );
        runs.push((format!("WF_WORKERS={setting}"), output.stdout));
    }
    identical(&runs).expect("the default must not move one byte of the result");

    // A setting this runtime cannot mean, on both ends of the rule: text that
    // is not a number, and a number above the ceiling. Each ends the run
    // before the program body, so no byte of the program's own output can
    // appear, and the one line it writes names the setting and the ceiling.
    for setting in ["abc", "-1", "65"] {
        let refused = Command::new(&counted.executable)
            .env("WF_WORKERS", setting)
            .env("WF_SCHED_REPORT", "1")
            .bounded_output()
            .expect("run the invalid configuration");
        assert_eq!(
            refused.status.code(),
            Some(1),
            "WF_WORKERS={setting} is a configuration error and must not run"
        );
        assert!(
            refused.stdout.is_empty(),
            "a refused configuration must reach no program output"
        );
        // Incomplete startup cannot run observers that query the runtime.
        assert_eq!(
            String::from_utf8_lossy(&refused.stderr),
            "whitefoot scheduler: WF_WORKERS must be an integer from 0 through 64\n",
            "the refusal must name the setting and its ceiling"
        );
    }

    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// Overlap lowering is compile-time opt-in: the default compilation of a
/// program full of eligible sites names no part of the runtime.
///
/// This is what makes the feature free when it is not asked for. The judgment
/// still ran — the same source with the lowering switched on hands work out,
/// which is the second half of this test — so what the default drops is the
/// outlining and nothing else. The outlining is not free: it passes arguments
/// through a memory frame and is reached through a function pointer, so the
/// call cannot be inlined, and the batch audit measured that alone at about
/// 1.2x on the layout demo and 2.1x on `fib(38)` with no runtime linked and
/// `WF_WORKERS` unset.
#[test]
fn the_default_compilation_hands_nothing_out() {
    let default = fold_module(false);
    assert!(
        !default.contains("wf__par_"),
        "the default compilation must name no runtime symbol:\n{default}"
    );
    assert!(
        !default.contains("(ptr %frame) {"),
        "the default compilation must outline no thunk:\n{default}"
    );
    assert!(
        !module_requires_parallel_runtime(&default),
        "no link path may add the runtime to a default build"
    );

    // The same source asked for lanes: the sites were there all along, so the
    // assertions above are about the option and not about the program.
    let requested = fold_module(true);
    assert!(
        requested.contains("call void @wf__par_publish(ptr ")
            && requested.contains(", ptr @wf__par_thunk_"),
        "the fixture must hand work out when asked, or this test is vacuous"
    );
    assert!(module_requires_parallel_runtime(&requested));
}

/// The negative control for the repeat above: its comparison reports a
/// difference when one is present, so a green repeat is evidence about the
/// program rather than about the comparison.
#[test]
fn the_repeat_comparison_reports_an_injected_difference() {
    let same = vec![
        ("WF_WORKERS=1".to_owned(), b"abcdefgh".to_vec()),
        ("WF_WORKERS=2".to_owned(), b"abcdefgh".to_vec()),
    ];
    identical(&same).expect("equal runs must compare equal");

    for injected in [b"abcdefgi".to_vec(), b"abcdefg".to_vec(), Vec::new()] {
        let mut runs = same.clone();
        runs.push(("WF_WORKERS=4".to_owned(), injected));
        let report = identical(&runs).expect_err("a differing run must be reported");
        assert!(report.contains("WF_WORKERS=4"), "{report}");
    }
}

/// Every run produced the same bytes, or the first run that did not.
pub(super) fn identical(runs: &[(String, Vec<u8>)]) -> Result<(), String> {
    let Some((first_name, first)) = runs.first() else {
        return Err("no run to compare".to_owned());
    };
    for (name, bytes) in &runs[1..] {
        if bytes != first {
            return Err(format!(
                "{name} produced {bytes:?}, but {first_name} produced {first:?}"
            ));
        }
    }
    Ok(())
}

/// Select a real worker execution without changing the runtime's code. Only
/// call sites are wrapped; declarations and the actual queue/join stay intact.
pub(super) use crate::native_test_support::observe_worker_schedule;

pub(super) const WORKER_SCHEDULE: &str = include_str!("worker_schedule.c");

/// The observer linked beside a counted program: one destructor that reports
/// the runtime's own grant count on standard error at process exit.
///
/// `wf__par_grants` is the scheduler core's steal count, summed across the
/// core's threads on demand (`sched/entry.c`). It used to be a plain
/// `unsigned long` the parallel runtime incremented; the core keeps its
/// counters per thread so that no two threads ever write one word, so the
/// observer calls rather than reads.
pub(super) const GRANT_OBSERVER: &str = include_str!("../sched/grant_observer.c");

/// One linked build of a module against the scheduler core and the grant
/// observer, so a case that wants several runs of one module pays for the link
/// once.
///
/// The immutable runtime objects are shared. Each distinct emitted module and
/// observer is linked once and executed under the selected fresh-process
/// configurations; no previous output or runtime state is reused.
///
/// The observer reads `wf__par_grants`, which no Whitefoot construct can name;
/// it exists exactly so a pool that never grants a lane cannot pass for one
/// that does.
pub(super) struct CountedProgram {
    executable: std::path::PathBuf,
}

impl CountedProgram {
    /// Links `module` inside `directory`, which the caller removes when it is
    /// done with the fixture.
    pub(super) fn link(module: &str, directory: &Path) -> Self {
        Self {
            executable: link_counting_grants(
                &observe_worker_schedule(module),
                directory,
                &format!("{WORKER_SCHEDULE}\n{GRANT_OBSERVER}"),
            ),
        }
    }

    /// One run, with the grant count the observer reported at process exit.
    ///
    /// `workers` is `None` for the shipped default — the variable removed from
    /// the child's environment, which is how a `--par` binary is actually
    /// handed to somebody — and `Some(count)` for a run that names a count.
    pub(super) fn run(&self, workers: Option<&str>) -> (u64, std::process::Output) {
        counted_run(&self.executable, workers)
    }
}

/// Link the fresh observer/module with the ordinary immutable runtime objects.
pub(super) fn link_counting_grants(
    module: &str,
    directory: &Path,
    observation: &str,
) -> std::path::PathBuf {
    let built = build_linked_executable(module, Some(observation), &[], directory);
    let counted = directory.join("counted");
    std::fs::rename(built, &counted).expect("retain the counted executable");
    counted
}

/// One run of a linked module, with the grant count the observer reported.
fn counted_run(executable: &Path, workers: Option<&str>) -> (u64, std::process::Output) {
    let mut command = Command::new(executable);
    match workers {
        Some(count) => command.env("WF_WORKERS", count),
        None => command.env_remove("WF_WORKERS"),
    };
    // The observer prints the core's counters after the grant line when asked,
    // so a case that fails on the count has the threads' own record beside it.
    command.env("WF_SCHED_REPORT", "1");
    let output = command.bounded_output().expect("run the counted program");
    let report = String::from_utf8_lossy(&output.stderr).into_owned();
    let granted = report
        .lines()
        .find_map(|line| line.strip_prefix("grants="))
        .and_then(|count| count.trim().parse::<u64>().ok())
        .unwrap_or_else(|| panic!("the observer must report a grant count, got {report:?}"));
    (granted, output)
}

/// The number of pool threads the core started in one counted run, read from
/// the `compute:` line the observer prints after the grant line when the run
/// asks for the core's counters, which every counted run does.
fn workers_started(output: &std::process::Output) -> u64 {
    let report = String::from_utf8_lossy(&output.stderr).into_owned();
    report
        .lines()
        .find(|line| line.starts_with("compute: "))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix("workers_started="))
        })
        .and_then(|count| count.parse::<u64>().ok())
        .unwrap_or_else(|| panic!("the observer must report the core's counters, got {report:?}"))
}

/// Every sequential clone the module defines, by symbol.
pub(super) fn clone_symbols(module: &str) -> Vec<String> {
    module
        .lines()
        .filter(|line| line.starts_with("define "))
        .filter_map(|line| line.split_once(" @wf__par_seq_"))
        .filter_map(|(_, tail)| tail.split_once('('))
        .map(|(name, _)| format!("@wf__par_seq_{name}"))
        .collect()
}

/// The symbols of one module's budget-carrying variants, in definition order.
fn budget_symbols(module: &str) -> Vec<String> {
    module
        .lines()
        .filter(|line| line.starts_with("define "))
        .filter_map(|line| line.split_once(" @wf__par_budget_"))
        .filter_map(|(_, tail)| tail.split_once('('))
        .map(|(name, _)| format!("@wf__par_budget_{name}"))
        .collect()
}

/// The module with every sequential clone definition removed, leaving the
/// overlapped world and everything the two worlds share.
fn without_clones(module: &str) -> String {
    let mut kept = String::with_capacity(module.len());
    let mut rest = module;
    while let Some(offset) = rest.find("\ndefine ") {
        let (before, definition) = rest.split_at(offset + 1);
        kept.push_str(before);
        let end = definition
            .find("\n}\n")
            .map(|at| at + 3)
            .expect("a definition must close");
        let (definition, remainder) = definition.split_at(end);
        if !definition
            .lines()
            .next()
            .is_some_and(|header| header.contains(" @wf__par_seq_"))
        {
            kept.push_str(definition);
        }
        rest = remainder;
    }
    kept.push_str(rest);
    kept
}

/// The definition that carries `symbol`'s emitted body: its own definition,
/// or, for a result returned in registers, the internal destination-form
/// body its public entry calls (compiler/src/backend/abi.rs).
fn emitted_body_definition<'module>(module: &'module str, symbol: &str) -> &'module str {
    let body = format!("{symbol}.body");
    if module.contains(&format!("{body}(")) {
        function_body(module, &body)
    } else {
        function_body(module, symbol)
    }
}

/// The text of one emitted function definition, from its `define` line to its
/// closing brace.
pub(super) fn function_body<'module>(module: &'module str, symbol: &str) -> &'module str {
    let opening = format!("{symbol}(");
    let start = module
        .match_indices(&opening)
        .find_map(|(offset, _)| {
            let line = module[..offset]
                .rfind('\n')
                .map_or(0, |newline| newline + 1);
            module[line..offset].starts_with("define").then_some(line)
        })
        .unwrap_or_else(|| panic!("the module must define {symbol}:\n{module}"));
    let end = module[start..]
        .find("\n}\n")
        .map(|offset| start + offset + 2)
        .expect("a definition must close");
    &module[start..end]
}

/// External results live in programs; this case observes the interposed
/// statement's outlined call/join boundary without a native construction.
#[test]
fn an_interposed_builtin_retains_the_outlined_call_and_join() {
    let source = include_bytes!("../../../../tests/programs/parallel/window.wf");
    let module = emit_with_overlap(source);
    let fold = function_body(&module, "@wf__par_budget_fold");
    assert!(fold.contains("call void @wf__par_publish(ptr "));
    assert!(fold.contains("call void @wf__par_join(ptr "));
    assert!(fold.contains(", ptr @wf__par_thunk_"));
}

// Stored results need independent caller storage after lane retirement;
// scalar and descriptor-returning fixtures do not exercise that adapter.
// This two-leaf Pair returns in registers: the thunk stores the returned
// value into the lane frame, and the join copies it out before release.
// `owning_enum_windows_survive_lane_arguments_results_and_refusal` keeps a
// result too large for the registers on the destination adapter.
const OWNED_PAIR_RESULTS: &[u8] = br#"struct Pair {
  left: u64;
  right: u64;
}

fn make(seed: u64) -> result: Pair pure {
  let scaled = seed *wrap 3_u64;
  let adjacent = seed +wrap 100_u64;
  return Pair(left: scaled, right: adjacent);
}

fn main() -> status: std::process::ExitStatus pure {
  let first = make(seed: 7_u64);
  let second = make(seed: 11_u64);
  if first.left != 21_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if first.right != 107_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if second.left != 33_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  if second.right != 111_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  set first.left = 41_u64;
  let second_code = cvt::<u64, u8>(second.left);
  return std::process::exit_status(code: second_code);
}
"#;

#[test]
fn owned_pair_results_survive_ordinary_join_and_forced_refusal() {
    let module = emit_with_overlap(OWNED_PAIR_RESULTS);
    let main = function_body(&module, "@wf_main");
    assert!(main.contains("call void @wf__par_publish(ptr "));
    assert!(main.contains("call void @wf__par_join(ptr "));
    assert!(main.contains("\npar.inline."));
    let make = function_body(&module, "@wf_make");
    let (result, _) = make
        .strip_prefix("define ")
        .and_then(|header| header.split_once(" @wf_make(i64 %v0)"))
        .expect("make takes only its seed");
    assert!(module.contains(&format!("{result} = type {{ i64, i64 }}")));
    // The published thunk and the refused edge call the same by-value ABI;
    // both edges join as one value that enters the caller's own storage.
    // A thunk is named for the function that hands it out and numbered
    // among that function's own [MOD-8]: `main`'s first.
    let thunk = function_body(&module, "@wf__par_thunk_main.0");
    assert!(
        main.contains(", ptr @wf__par_thunk_main.0)"),
        "the call is handed out through this thunk: {main}"
    );
    assert!(thunk.contains(&format!("%result = call {result} @wf_make(i64 %a0)")));
    assert!(thunk.contains(&format!("store {result} %result, ptr %slot")));
    assert!(main.contains(&format!(" = call {result} @wf_make(i64 ")));
    assert!(main.contains(&format!(" = phi {result} [ ")));
    run_owned_lane_cases(OWNED_PAIR_RESULTS, &module, 33, 1, 0, 0, 1);
}

/// Both Empty and a partial window of Box owners cross argument and result
/// boundaries. Each granted frame keeps its dirty inactive storage until join;
/// refusal executes the same calls and must release the same four cells.
#[test]
fn owning_enum_windows_survive_lane_arguments_results_and_refusal() {
    let source = br#"enum Owner {
  Empty();
  Full(values: Slots<Box<u64>, 3>);
}

fn transform(owner: Owner, value: u64) -> result: Owner pure {
  match move owner {
    Empty() => {
      let values = slots_new::<Box<u64>, 3>();
      let cell = box_new::<u64>(value: value);
      place_back(window: &values, value: move cell);
      return Owner::Full(values: move values);
    }
    Full(values: carried_values) => {
      if carried_values.len != 1_u64 {
        return Owner::Full(values: move carried_values);
      }
      let cell = take_back(window: &carried_values);
      if cell.inner != value {
        return Owner::Full(values: move carried_values);
      }
      return Owner::Empty();
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let left_values = slots_new::<Box<u64>, 3>();
  let left_cell = box_new::<u64>(value: 17_u64);
  place_back(window: &left_values, value: move left_cell);
  let left = Owner::Full(values: move left_values);
  let empty_left = Owner::Empty();
  let right_values = slots_new::<Box<u64>, 3>();
  let right_cell = box_new::<u64>(value: 29_u64);
  place_back(window: &right_values, value: move right_cell);
  let right = Owner::Full(values: move right_values);
  let empty_right = Owner::Empty();
  let first = transform(owner: move left, value: 17_u64);
  let second = transform(owner: move empty_left, value: 41_u64);
  let third = transform(owner: move empty_right, value: 53_u64);
  let fourth = transform(owner: move right, value: 29_u64);
  match move first {
    Empty() => {
    }
    Full(values: unexpected_first) => {
      return std::process::exit_status(code: 1_u8);
    }
  }
  match move second {
    Empty() => {
      return std::process::exit_status(code: 2_u8);
    }
    Full(values: second_values) => {
      if second_values.len != 1_u64 {
        return std::process::exit_status(code: 3_u8);
      }
      let second_cell = take_back(window: &second_values);
      if second_cell.inner != 41_u64 {
        return std::process::exit_status(code: 4_u8);
      }
    }
  }
  match move fourth {
    Empty() => {
    }
    Full(values: unexpected_fourth) => {
      return std::process::exit_status(code: 5_u8);
    }
  }
  match move third {
    Empty() => {
      return std::process::exit_status(code: 6_u8);
    }
    Full(values: third_values) => {
      if third_values.len != 1_u64 {
        return std::process::exit_status(code: 7_u8);
      }
      let third_cell = take_back(window: &third_values);
      if third_cell.inner != 53_u64 {
        return std::process::exit_status(code: 8_u8);
      }
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let module = super::owned_places::retain_calls(&emit_with_overlap(source));
    let main = function_body(&module, "@wf_main");
    // The first permission run also contains the preceding constructions, so
    // the four calls form two sibling pairs. Full->Empty and Empty->Full each
    // occupy a published position; the first join retires before the next pair.
    assert_eq!(main.matches("call void @wf__par_publish(ptr ").count(), 2);
    assert_eq!(main.matches("call void @wf__par_join(ptr ").count(), 2);
    assert!(
        function_body(&module, "@wf_transform").starts_with("define void @wf_transform(ptr "),
        "the same aggregate ABI serves ordinary calls and published thunks"
    );
    run_owned_lane_cases(source, &module, 0, 2, 4, 0, 1);
}

// `heap_box_loop_keeps_provider_order_and_updates_borrowed_owners` retired
// here with [PROV-1] and [BLK-0] through [BLK-4]: its observation was a
// per-allocation refusal schedule over a `Heap<'heap>` store provider, and
// [STOR-8] makes allocation total over one heap with no effect entry and no
// refusal arm to schedule. Its successors are [STOR-8], [OP-9]'s
// allocation size, [OP-11] `swap` for the exchange it spelled
// `set (a, b) = move b, move a;` [SET-2], and [WIN-3]'s disposition of a
// displaced affine owner. See this module's header for the full account.

/// The native core still performs every real grant, publication, join and
/// release. The observer can refuse acquisitions and selects the overlapped
/// entry even then, so WF_WORKERS=1 cannot silently test a sequential clone.
/// Only source allocator calls are observed; runtime allocations keep their
/// normal facilities. Each allocation remains owned until its ordinary cleanup.
fn run_owned_lane_cases(
    source: &[u8],
    module: &str,
    expected_status: i32,
    attempts: u32,
    allocations: u32,
    spares: u32,
    minimum_pending: u32,
) {
    let directory = test_directory();
    let reference = Command::new(build_executable(&emit(source), &directory))
        .current_dir(&directory)
        .env("WF_WORKERS", "1")
        .bounded_output()
        .expect("run the source without compute hand-outs");
    assert_eq!(
        reference.status.code(),
        Some(expected_status),
        "{reference:?}"
    );
    assert!(reference.stdout.is_empty() && reference.stderr.is_empty());

    // Preserve the module's genuine runtime declarations and link markers;
    // only call sites pass through the observer.
    let observed = format!(
        "{module}\ndeclare i32 @wf_test_parallel_world()\ndeclare ptr @wf_test_acquire_lane(i64)\ndeclare void @wf_test_release_lane(ptr)\ndeclare void @wf_test_publish_lane(ptr, ptr)\ndeclare void @wf_test_join_lane(ptr)\n"
    )
        .replace("call i32 @wf__par_pool_active(", "call i32 @wf_test_parallel_world(")
        .replace("call ptr @wf__par_acquire_lane(", "call ptr @wf_test_acquire_lane(")
        .replace("call void @wf__par_release(", "call void @wf_test_release_lane(")
        .replace("call void @wf__par_publish(", "call void @wf_test_publish_lane(")
        .replace("call void @wf__par_join(", "call void @wf_test_join_lane(")
        .replace("@wf__heap_take(", "@wf_test_source_allocate(")
        .replace("@wf__heap_give(", "@wf_test_source_release(");
    let executable = build_linked_executable(&observed, Some(OWNED_LANE_OBSERVER), &[], &directory);
    let mut outcomes = Vec::new();
    for (mode, workers) in [("1", "1"), ("0", "4"), ("2", "4")] {
        let output = Command::new(&executable)
            .current_dir(&directory)
            .env("WF_WORKERS", workers)
            .env("WF_TEST_REFUSE_LANE", mode)
            .env_remove("WF_SCHED_REPORT")
            .bounded_output()
            .expect("run the aggregate adapter with forced refusal or real lanes");
        outcomes.push((mode, output));
    }
    let joinless = observed.replace(
        "call void @wf_test_join_lane(",
        "call void @wf_test_join_removed(",
    );
    assert_ne!(joinless, observed);
    let joinless =
        format!("{joinless}\ndefine void @wf_test_join_removed(ptr %frame) {{\n  ret void\n}}\n");
    let broken = build_linked_executable(&joinless, Some(OWNED_LANE_OBSERVER), &[], &directory);
    let missing = Command::new(broken)
        .env("WF_WORKERS", "4")
        .env("WF_TEST_REFUSE_LANE", "2")
        .bounded_output()
        .expect("run one controlled missing-join path");
    assert_eq!(missing.status.code(), Some(86), "{missing:?}");
    assert!(missing.stdout.is_empty(), "{missing:?}");
    assert_eq!(missing.stderr, b"test observer: release before join\n");
    std::fs::remove_dir_all(&directory).expect("remove aggregate lane artifacts");
    // Execute every schedule before asserting. Deferral holds each acquired
    // frame until its actual join, exposing premature backing reuse without
    // relying on worker timing. The native runtime still publishes and joins it.
    for (mode, output) in &outcomes {
        assert_eq!(
            output.status.code(),
            Some(expected_status),
            "mode={mode}; all schedules: {outcomes:?}"
        );
        assert_eq!(output.stdout, reference.stdout);
        let report = String::from_utf8_lossy(&output.stderr);
        let count = |name: &str| {
            report
                .split_whitespace()
                .find_map(|field| field.strip_prefix(&format!("{name}=")))
                .and_then(|value| value.parse::<u32>().ok())
                .unwrap_or_else(|| panic!("missing {name} in observer report: {report}"))
        };
        assert_eq!(count("attempts"), attempts, "{report}");
        let granted = count("granted");
        if *mode == "1" || attempts == 0 {
            assert_eq!(granted, 0, "the actual acquisition edge must refuse");
        } else {
            assert!(
                granted > 0,
                "a real lane must exercise the joined result: {report}"
            );
        }
        assert_eq!(count("released"), granted, "{report}");
        assert_eq!(count("allocations"), allocations, "{report}");
        assert_eq!(count("frees"), allocations, "{report}");
        assert_eq!(count("spares"), spares, "{report}");
        assert_eq!(count("pending"), 0, "{report}");
        if *mode == "2" {
            assert!(count("peak") >= minimum_pending, "{report}");
        }
    }
}

const OWNED_LANE_OBSERVER: &str = r#"#include <stdatomic.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>


extern void *wf__par_acquire_lane(unsigned long bytes);
extern void wf__par_release(void *frame);
extern void wf__par_publish(void *frame, void (*run)(void *));
extern void wf__par_join(void *frame);
static _Atomic unsigned attempts, granted, released, allocations, frees, spares;
static _Atomic(void *) held[10];
static size_t sizes[10];
// These fixtures publish and join only on their command thread. The workers
// run the fixture's leaf helpers; they do not access this deferred queue.
static void *pending_frames[16];
static void (*pending_runs[16])(void *);
static unsigned pending, peak;

int wf_test_parallel_world(void) { return 1; }

void *wf_test_acquire_lane(unsigned long bytes) {
    atomic_fetch_add(&attempts, 1);
    const char *refuse = getenv("WF_TEST_REFUSE_LANE");
    if (refuse != NULL && refuse[0] == '1') return NULL;
    void *frame = wf__par_acquire_lane(bytes);
    if (frame != NULL) {
        memset(frame, 0xa5, bytes);
        atomic_fetch_add(&granted, 1);
    }
    return frame;
}

void wf_test_release_lane(void *frame) {
    for (unsigned i = 0; i < 16; ++i) {
        if (pending_frames[i] == frame) {
            fputs("test observer: release before join\n", stderr);
            _Exit(86);
        }
    }
    wf__par_release(frame);
    atomic_fetch_add(&released, 1);
}

void wf_test_publish_lane(void *frame, void (*run)(void *)) {
    const char *mode = getenv("WF_TEST_REFUSE_LANE");
    if (mode == NULL || mode[0] != '2') {
        wf__par_publish(frame, run);
        return;
    }
    for (unsigned i = 0; i < 16; ++i) {
        if (pending_frames[i] == NULL) {
            pending_frames[i] = frame;
            pending_runs[i] = run;
            ++pending;
            if (pending > peak) peak = pending;
            return;
        }
    }
    abort();
}

void wf_test_join_lane(void *frame) {
    for (unsigned i = 0; i < 16; ++i) {
        if (pending_frames[i] == frame) {
            pending_frames[i] = NULL;
            --pending;
            wf__par_publish(frame, pending_runs[i]);
            break;
        }
    }
    wf__par_join(frame);
}

void *wf_test_source_allocate(size_t size) {
    unsigned id = atomic_fetch_add(&allocations, 1) + 1;
    if (id >= 10) abort();
    void *value = malloc(size);
    if (value == NULL) abort();
    memset(value, 0xa5, size);
    sizes[id] = size;
    atomic_store(&held[id], value);
    return value;
}

void wf_test_source_release(void *value, uint64_t bytes) {
    if (value == NULL) abort();
    for (unsigned id = 1; id < 10; ++id) {
        void *expected = value;
        if (atomic_compare_exchange_strong(&held[id], &expected, NULL)) {
            if (bytes != sizes[id]) abort();
            if (sizes[id] == 3) atomic_fetch_add(&spares, 1);
            atomic_fetch_add(&frees, 1);
            free(value);
            return;
        }
    }
    abort();
}

__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "attempts=%u granted=%u released=%u allocations=%u frees=%u spares=%u pending=%u peak=%u\n",
        atomic_load(&attempts), atomic_load(&granted), atomic_load(&released),
        atomic_load(&allocations), atomic_load(&frees), atomic_load(&spares), pending, peak);
}
"#;

/// Linked declarations enter the same ordinary sibling group as source bodies.
#[test]
fn a_linked_body_and_source_bodies_use_one_ordinary_call_protocol() {
    let source = br#"fn choose(value: u64) -> result: u64 pure {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = choose(value: 17_u64);
  let linked = std::process::exit_status(code: 0_u8);
  let second = choose(value: 19_u64);
  let third = choose(value: 23_u64);
  let pair = first +wrap second;
  let total = pair +wrap third;
  if total != 59_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return move linked;
}
"#;
    let module = emit_with_overlap(source);
    a_mixed_fixture_reports(&module, 0);
    assert!(module.contains("@wf_std.process.exit_status"));
    assert!(!module.contains("@wf__completion_file_"));
}

/// A handed-out call never reaches the host: a statement holding a waiting
/// call has no overlap permission [PAR-1, WAIT-1], so the pair below, whose
/// first member writes through the linked I/O library, is not offered.
///
/// Before v0.77 this pair was offered and the test observed the I/O body
/// running on a worker thread under a join observer. A worker that waits
/// strands every join beneath it (a defect recorded before v0.77), and
/// the language now excludes it, so what that test observed can no longer be
/// written; this is the observation that replaces it.
#[test]
fn a_waiting_helper_is_never_handed_out() {
    let source = br#"fn write_byte(inputs: std::process::Inputs) -> result: u64 pure waits {
  let std::process::Inputs(args: args, drivers: unused_driver_count, cwd: cwd_directory, stdout: out, stderr: err, handles: factory, stdin: input, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &factory, directory: move cwd_write);
  std::fs::close_directory(factory: &factory, directory: move cwd);
  let bytes = box_array_filled::<u8>(count: 1_u64, value: 88_u8);
  let window = &bytes.inner[0_u64..1_u64];
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_1 = std::time::cancel_never();
  let wait_outcome_1 = std::io::write_once(factory: &factory, output: &out, source: window, start: 0_u64, end: 1_u64, deadline: no_deadline, cancel: &wait_cancel_1);
  std::time::close_cancel_watch(watch: move wait_cancel_1);
  match wait_outcome_1 {
    Ok(value: accepted) => {
      return accepted;
    }
    Err(error: problem) => {
      return 0_u64;
    }
  }
}

fn choose(value: u64) -> result: u64 pure {
  return value;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let first = write_byte(inputs: move inputs);
  let second = choose(value: 1_u64);
  if first != second {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let module = emit_with_overlap(source);
    let helper = function_body(&module, "@wf_write_byte");
    assert!(helper.contains("call i32 @wf_std.io.write_once.start("));
    let main = function_body(&module, "@wf_main");
    assert!(
        !main.contains("@wf__par_publish(") && !main.contains("@wf__par_join("),
        "a waiting call is never offered to a worker: {main}"
    );
}

/// A waiting recursion that reaches a compute offer keeps the offer and gets
/// no budget-carrying family.
///
/// `descend` waits and calls itself, and each level calls `pair_total`, whose
/// two `byte_at` reads form a permitted group. Reaching that hand-out puts
/// `descend` in the sequential clone set, which is all a cyclic component
/// needed to be selected for a family. A variant is an ordinary definition
/// with one trailing budget, and a waiting function is a resumable frame
/// entered by a transfer [WAIT-1], so emitting one stopped the build with an
/// invalid-IR failure. This is the shape of `wfgrep.wf`, whose waiting `walk`
/// recursion reaches the byte-pair offers of `name_before`.
///
/// Both `--par` policies are compiled: every eligible group, where the offer
/// and its join stay in the overlapped world and the offered read runs on a
/// real worker, and the shipped call grain, which omits the two reads as
/// below the work unit. Neither gives the waiting component a budget family,
/// the excluded component is named in the ledger, and the recursion computes
/// the same total in both worlds.
#[test]
fn a_waiting_recursion_that_reaches_an_offer_gets_no_budget_family() {
    const SOURCE: &[u8] = br#"fn byte_at(store: &[u8], index: u64) -> result: u8 reads(store) {
  let spare = store^.len;
  let inside = index < spare;
  if inside {
    let value = store^[index];
    return value;
  }
  return 0_u8;
}

fn pair_total(store: &[u8], at: u64) -> result: u64 reads(store) {
  let next = at +wrap 1_u64;
  let first = byte_at(store: store, index: at);
  let second = byte_at(store: store, index: next);
  let wide_first = cvt::<u8, u64>(first);
  let wide_second = cvt::<u8, u64>(second);
  return wide_first +wrap wide_second;
}

fn descend(store: &[u8], remaining: u64) -> result: u64 reads(store) waits {
  if remaining == 0_u64 {
    return 0_u64;
  }
  let here = pair_total(store: store, at: remaining);
  let fewer = remaining -wrap 1_u64;
  let below = descend(store: store, remaining: fewer);
  return here +wrap below;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cells = box_array_filled::<u8>(count: 64_u64, value: 3_u8);
  let view = &cells.inner[0_u64..64_u64];
  let total = descend(store: view, remaining: 20_u64);
  if total == 120_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let every_group = emit_with_overlap(SOURCE);
    let shipped = super::emit_lowered(SOURCE, crate::OverlapLowering::OnWithCallGrain);
    let pair = function_body(&every_group, "@wf_pair_total");
    assert!(
        pair.contains("call void @wf__par_publish(") && pair.contains("call void @wf__par_join("),
        "the byte pair must still be handed out and joined:\n{pair}"
    );
    assert!(
        !function_body(&shipped, "@wf_pair_total").contains("call void @wf__par_publish("),
        "the call grain omits the two reads below the work unit"
    );
    for module in [&every_group, &shipped] {
        assert!(
            budget_symbols(module).is_empty(),
            "a waiting component must get no budget variant: {:?}",
            budget_symbols(module)
        );
    }
    assert!(
        clone_symbols(&every_group).contains(&"@wf__par_seq_descend".to_owned()),
        "the waiting recursion keeps its sequential clone: {:?}",
        clone_symbols(&every_group)
    );
    assert!(
        clone_symbols(&shipped).is_empty(),
        "with every offer omitted no function reaches a hand-out, so none is cloned: {:?}",
        clone_symbols(&shipped)
    );
    let ledger = super::compile_permission_ledger(SOURCE);
    assert!(
        ledger.iter().any(|line| line
            == "PAR frontier    component(descend)  excluded: descend is a waiting function"),
        "the excluded component must be named with its reason: {ledger:?}"
    );

    let directory = test_directory();
    let counted = CountedProgram::link(&every_group, &directory);
    let (granted, parallel) = counted.run(Some("4"));
    assert_eq!(parallel.status.code(), Some(0), "{parallel:?}");
    assert!(granted > 0, "the offered read must enter a real worker");
    for workers in ["1", "0"] {
        let (granted, output) = counted.run(Some(workers));
        assert_eq!(
            output.status.code(),
            Some(0),
            "WF_WORKERS={workers}: {output:?}"
        );
        assert_eq!(
            granted, 0,
            "WF_WORKERS={workers} selects the sequential world"
        );
    }
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
}

/// Omitting offers below the call grain must preserve the last join site and
/// the ordinary evaluation of every removed member, including members inside
/// a mixed run. `counted` is a recursion that offers its own calls, so its
/// offers stay; `increment` is a few instructions and loses its offers; `e`,
/// the join site, is never published.
#[test]
fn call_grain_keeps_mixed_chain_results_and_join_boundary() {
    let source = br#"fn increment(x: u64) -> result: u64 pure {
  return x +wrap 1_u64;
}

fn counted(x: u64, steps: u64) -> result: u64 pure {
  if steps == 0_u64 {
    return x;
  }
  let fewer = steps -wrap 1_u64;
  let left = counted(x: x, steps: fewer);
  let right = counted(x: x, steps: fewer);
  return left +wrap right;
}

fn mixed(x: u64) -> result: u64 pure {
  let a = increment(x: x);
  let b = counted(x: x, steps: 4_u64);
  let c = increment(x: x);
  let d = counted(x: x, steps: 4_u64);
  let e = increment(x: x);
  let first = a +wrap b;
  let second = c +wrap d;
  let partial = first +wrap second;
  return partial +wrap e;
}

fn main() -> status: std::process::ExitStatus pure {
  let result = mixed(x: 3_u64);
  if result == 108_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let all = super::emit_lowered(source, crate::OverlapLowering::On);
    let filtered = super::emit_lowered(source, crate::OverlapLowering::OnWithCallGrain);
    assert_eq!(
        function_body(&all, "@wf_mixed")
            .matches("call void @wf__par_publish(")
            .count(),
        4
    );
    assert_eq!(
        function_body(&filtered, "@wf_mixed")
            .matches("call void @wf__par_publish(")
            .count(),
        2
    );
    assert_eq!(
        function_body(&filtered, "@wf_mixed")
            .matches("call void @wf__par_join(")
            .count(),
        2
    );
    for module in [&all, &filtered] {
        let output = compile_and_run(module);
        assert!(output.status.success(), "{output:?}");
    }
    let renamed = String::from_utf8(source.to_vec())
        .unwrap()
        .replace("increment", "renamed_leaf");
    let renamed = super::emit_lowered(renamed.as_bytes(), crate::OverlapLowering::OnWithCallGrain);
    assert_eq!(
        function_body(&renamed, "@wf_mixed")
            .matches("call void @wf__par_publish(")
            .count(),
        2
    );
    let (_, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("test.wf", source)],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::OnWithCallGrain,
    )
    .expect("the mixed chain compiles");
    assert_eq!(
        ledger
            .iter()
            .filter(|line| line.starts_with(
                "PAR actualization  mixed  call grain: omitted offer of increment (static work "
            ))
            .count(),
        2,
        "each omitted offer is named with its callee's static work: {ledger:?}"
    );
}

/// A permitted recursive pair whose lane frame exceeds the runtime slot hands
/// nothing out, and the ledger says which offer and how many bytes. The same
/// recursion with a 192-byte argument fits and is handed out with no such line;
/// with a 256-byte argument the frame is 304 bytes: 288 of arguments, the
/// `Bool` result, and the `u64` budget its variant carries into its own
/// component.
#[test]
fn a_call_group_over_the_lane_slot_is_named_in_the_ledger() {
    let source = |words: usize| {
        format!(
            "struct Big {{
  words: Array<u64, {words}>;
}}

fn fill(out: &[u64], lo: u64, hi: u64, parent: Big) -> ok: Bool writes(out) {{
  let length = out^.len;
  if hi <= lo {{
    return length == 0_u64;
  }}
  let count = hi - lo;
  if count == 1_u64 {{
    if length == 0_u64 {{
      return False();
    }}
    set out^[0_u64] = lo;
    return True();
  }}
  let half = count / 2_u64;
  let within = half <= length;
  if within {{
  }} else {{
    return False();
  }}
  let middle = lo + half;
  let first = &out^[0_u64..half];
  let second = &out^[half..length];
  let left = fill(out: first, lo: lo, hi: middle, parent: parent);
  let right = fill(out: second, lo: middle, hi: hi, parent: parent);
  let both = band(left, right);
  return both;
}}

fn main() -> status: std::process::ExitStatus pure {{
  let cells = box_array_filled::<u64>(count: 8_u64, value: 0_u64);
  let whole = &cells.inner[0_u64..8_u64];
  let words = array_filled::<u64, {words}>(value: 0_u64);
  let big = Big(words: words);
  let ok = fill(out: whole, lo: 0_u64, hi: 8_u64, parent: big);
  return std::process::exit_status(code: 0_u8);
}}
"
        )
    };
    let lane_lines = |ledger: &[String]| {
        ledger
            .iter()
            .filter(|line| line.contains("lane frame:"))
            .cloned()
            .collect::<Vec<_>>()
    };
    let fits = source(24);
    let fits_ledger = super::compile_permission_ledger(fits.as_bytes());
    assert!(lane_lines(&fits_ledger).is_empty(), "{fits_ledger:?}");
    assert!(
        emit_with_overlap(fits.as_bytes()).contains("call void @wf__par_publish("),
        "a frame with a 192-byte argument fits the slot and is handed out"
    );
    let wide = source(32);
    let wide_ledger = super::compile_permission_ledger(wide.as_bytes());
    assert!(
        wide_ledger
            .iter()
            .any(|line| line.contains("PAR permitted") && line.contains("pair(fill, fill)")),
        "the pair stays permitted: {wide_ledger:?}"
    );
    assert_eq!(
        lane_lines(&wide_ledger),
        vec![
            "PAR actualization  fill  lane frame: offer of fill needs 304 bytes aligned to 8, over the 256-byte lane slot; its group of 1 offers runs as ordinary calls"
                .to_owned()
        ]
    );
    assert!(
        !emit_with_overlap(wide.as_bytes()).contains("call void @wf__par_publish("),
        "nothing is handed out"
    );
}

#[test]
fn call_grain_drops_small_offers_without_clones() {
    let source = br#"fn twice(x: u64) -> result: u64 pure {
  return x +wrap x;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = twice(x: 3_u64);
  let b = twice(x: 4_u64);
  let value = a +wrap b;
  if value == 14_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let filtered = super::emit_lowered(source, crate::OverlapLowering::OnWithCallGrain);
    let sequential = super::emit_lowered(source, crate::OverlapLowering::Off);
    assert_eq!(
        filtered, sequential,
        "pruning every offer must recover the ordinary module"
    );
    let retained = super::emit_lowered(source, crate::OverlapLowering::On);
    assert!(module_requires_parallel_runtime(&retained));
}

/// A recursion that offers none of its own calls spends no budget level at any
/// depth, so it is no ground to keep an offer: a few instructions that reach
/// only such a descent lose their offer like any other small callee, while a
/// callee reaching a recursion that offers its own calls keeps it. Under the
/// former rule `lookup`'s pair was handed out at every call because `descend`
/// recurses, which is how a suffix walk calling a tree lookup at each node
/// handed out ten thousand microsecond tasks per edit in Snowghost's layout.
#[test]
fn call_grain_prices_callees_reaching_only_unoffered_recursion() {
    let linear = br#"fn descend(n: u64) -> result: u64 pure {
  if n == 0_u64 {
    return 1_u64;
  }
  let m = n -wrap 1_u64;
  let below = descend(n: m);
  return below +wrap 1_u64;
}

fn lookup(n: u64) -> result: u64 pure {
  let found = descend(n: n);
  return found;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = lookup(n: 3_u64);
  let b = lookup(n: 4_u64);
  let value = a +wrap b;
  if value == 9_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let every = super::emit_lowered(linear, crate::OverlapLowering::On);
    assert!(
        function_body(&every, "@wf_main").contains("call void @wf__par_publish("),
        "the pair is permitted and handed out when every offer is kept"
    );
    let filtered = super::emit_lowered(linear, crate::OverlapLowering::OnWithCallGrain);
    let sequential = super::emit_lowered(linear, crate::OverlapLowering::Off);
    assert_eq!(
        filtered, sequential,
        "a lookup reaching only a recursion that offers nothing loses its offer"
    );
    let (_, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("test.wf", linear)],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::OnWithCallGrain,
    )
    .expect("the linear recursion compiles");
    assert!(
        ledger.iter().any(|line| line.starts_with(
            "PAR actualization  main  call grain: omitted offer of lookup (static work "
        ) && line
            .ends_with(", reaches only recursion that offers none of its own calls)")),
        "the omitted offer names the recursion it reaches: {ledger:?}"
    );
    let forking = String::from_utf8(linear.to_vec()).unwrap().replace(
        "  let below = descend(n: m);\n  return below +wrap 1_u64;",
        "  let left = descend(n: m);\n  let right = descend(n: m);\n  return left +wrap right;",
    );
    let forking = forking.replace("value == 9_u64", "value == 24_u64");
    let kept = super::emit_lowered(forking.as_bytes(), crate::OverlapLowering::OnWithCallGrain);
    assert!(
        function_body(&kept, "@wf_main").contains("call void @wf__par_publish("),
        "a lookup reaching a recursion that offers its own calls keeps its offer"
    );
    // A recursion whose only group pairs its own call with a small read
    // offers nothing once the read loses its offer, so its callers' offers go
    // too: the classification follows the groups that remain.
    let dissolved = String::from_utf8(linear.to_vec())
        .unwrap()
        .replace(
            "fn descend(n: u64)",
            "fn field(n: u64) -> result: u64 pure {\n  return n +wrap 1_u64;\n}\n\nfn descend(n: u64)",
        )
        .replace(
            "  let below = descend(n: m);\n  return below +wrap 1_u64;",
            "  let k = field(n: n);\n  let below = descend(n: m);\n  return below +wrap k;",
        )
        .replace("value == 9_u64", "value == 25_u64");
    let every_dissolved = super::emit_lowered(dissolved.as_bytes(), crate::OverlapLowering::On);
    assert!(
        function_body(&every_dissolved, "@wf_main").contains("call void @wf__par_publish("),
        "the lookup pair is permitted and handed out when every offer is kept"
    );
    let descend_symbol = if every_dissolved.contains("@wf__par_budget_descend(") {
        "@wf__par_budget_descend"
    } else {
        "@wf_descend"
    };
    assert!(
        function_body(&every_dissolved, descend_symbol).contains("call void @wf__par_publish("),
        "the recursion's own group, the read beside its call, exists before the grain"
    );
    let pruned = super::emit_lowered(
        dissolved.as_bytes(),
        crate::OverlapLowering::OnWithCallGrain,
    );
    assert_eq!(
        pruned,
        super::emit_lowered(dissolved.as_bytes(), crate::OverlapLowering::Off),
        "dissolving the recursion's only group removes the lookup's offer too"
    );
    for module in [&filtered, &kept, &pruned] {
        let output = compile_and_run(module);
        assert!(output.status.success(), "{output:?}");
    }
}

/// The recursion budget bounds how deep offers nest, so only a call in a group
/// spends a level. `tree` descends a spine of forty lone calls before it
/// splits; were each of them to spend a level, the default budget would be
/// gone before the first split and every pair below it would run inline.
#[test]
fn only_a_group_member_spends_a_recursion_budget_level() {
    let source = br#"fn tree(n: u64, spine: u64) -> result: u64 pure contract {
  requires n <= 6_u64;
} {
  if spine > 0_u64 {
    let fewer = spine - 1_u64;
    let below = tree(n: n, spine: fewer);
    return below;
  }
  if n == 0_u64 {
    return 1_u64;
  }
  let m = n - 1_u64;
  let left = tree(n: m, spine: 0_u64);
  let right = tree(n: m, spine: 0_u64);
  return left +wrap right;
}

fn main() -> status: std::process::ExitStatus pure {
  let result = tree(n: 6_u64, spine: 40_u64);
  if result == 64_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let module = emit_with_overlap(source);
    let body = function_body(&module, "@wf__par_budget_tree");
    let calls: Vec<&str> = body
        .lines()
        .filter(|line| line.contains("call i64 @wf__par_budget_tree("))
        .collect();
    let passed = |budget: &str| {
        calls
            .iter()
            .filter(|line| line.ends_with(&format!(", i64 {budget})")))
            .count()
    };
    // The spine call passes its levels on; the inline member and its refused
    // edge spend one. The published member spends its level in the thunk.
    assert_eq!(passed("%wf.budget"), 1, "{body}");
    assert_eq!(passed("%wf.budget.next"), 2, "{body}");
    assert_eq!(calls.len(), 3, "{body}");
    assert!(body.contains("call void @wf__par_publish("), "{body}");
    let output = compile_and_run(&module);
    assert!(output.status.success(), "{output:?}");
}

/// One pinned budget, as the matrix below writes it.
fn pinned(levels: u8) -> crate::RecursionBudget {
    crate::RecursionBudget::Pinned(std::num::NonZeroU8::new(levels).expect("a positive budget"))
}

/// Self/mutual budget families and rejecting a task must compute every leaf.
/// Sequential clones remove descendant attempts without changing result storage.
/// A deferred granted root also checks that its callback spends a level of the
/// budget; carrying the caller's own count across the hand-out instead would
/// exceed the independently counted tree/spine opportunities.
#[test]
fn recursive_controls_preserve_scalar_and_destination_results() {
    for mutual in [false, true] {
        for aggregate in [false, true] {
            let result = if aggregate { "Answer" } else { "u64" };
            let declaration = if aggregate {
                "struct Answer {\n  value: u64;\n}\n\n"
            } else {
                ""
            };
            let leaf = if aggregate {
                "Answer(value: value)"
            } else {
                "value"
            };
            let sum = if aggregate {
                "l.value +wrap r.value"
            } else {
                "l +wrap r"
            };
            let merged = if aggregate {
                "Answer(value: combined)"
            } else {
                "combined"
            };
            let read = if aggregate { "answer.value" } else { "answer" };
            let source = format!(
                r#"{declaration}fn fold(depth: u64, seed: &u64) -> result: {result} reads(seed) contract {{
  requires depth <= 5_u64;
}} {{
  if depth == 0_u64 {{
    let value = seed^;
    return {leaf};
  }}
  let below = depth - 1_u64;
  let l = fold(depth: below, seed: seed);
  let r = fold(depth: below, seed: seed);
  let combined = {sum};
  return {merged};
}}

fn main() -> status: std::process::ExitStatus pure {{
  let seed = 2_u64;
  let answer = fold(depth: 5_u64, seed: &seed);
  if {read} == 64_u64 {{
    return std::process::exit_status(code: 0_u8);
  }}
  return std::process::exit_status(code: 1_u8);
}}
"#
            );
            let source = if mutual {
                let (function, command) = source.split_once("fn main").unwrap();
                let alternate = function[function.find("fn fold(").unwrap()..].replacen(
                    "fn fold(",
                    "fn alternate(",
                    1,
                );
                format!(
                    "{}{alternate}fn main{command}",
                    function.replace("= fold(", "= alternate(")
                )
            } else {
                source
            };
            // The `None` cells are plain `--par`: the policies a build with
            // no recursion control selects, which take the default budget and
            // so get the family. The rest are the control's three forms.
            let mut implicit_modules: [Option<String>; 2] = [None, None];
            for (sequential, budget) in [
                (false, None),
                (true, None),
                (false, Some(crate::RecursionBudget::Off)),
                (false, Some(pinned(1))),
                (false, Some(pinned(3))),
                (false, Some(pinned(6))),
                (true, Some(pinned(3))),
                (false, Some(crate::RecursionBudget::RuntimeDerived)),
                (true, Some(crate::RecursionBudget::RuntimeDerived)),
            ] {
                let policy = if let Some(budget) = budget {
                    crate::OverlapLowering::OnWithRecursionBudget {
                        budget,
                        call_grain: crate::CallGrain::WorkUnit,
                        sequential_refusal: sequential,
                    }
                } else if sequential {
                    crate::OverlapLowering::OnWithSequentialRefusal {
                        call_grain: crate::CallGrain::WorkUnit,
                    }
                } else {
                    crate::OverlapLowering::OnWithCallGrain
                };
                let family = budget != Some(crate::RecursionBudget::Off);
                let module = super::emit_lowered(source.as_bytes(), policy);
                if budget.is_none() {
                    implicit_modules[usize::from(sequential)] = Some(module.clone());
                } else if budget == Some(crate::RecursionBudget::RuntimeDerived) {
                    assert_eq!(
                        implicit_modules[usize::from(sequential)].as_ref().unwrap(),
                        &module
                    );
                    continue; // Equality retains the emission check; its image already ran.
                }
                // `Answer` returns in registers, so each of these definitions
                // is a public entry over an internal destination-form body
                // that holds the calls and the cut (compiler/src/backend/abi.rs).
                let entry = emitted_body_definition(&module, "@wf_fold");
                let target = if mutual { "alternate" } else { "fold" };
                assert_eq!(module.contains("@wf__par_budget_fold("), family);
                if family {
                    // The entry keeps the writer's own signature and result
                    // ABI: what it adds is the budget it enters the family
                    // with, asked of the runtime unless it was pinned.
                    let variant =
                        emitted_body_definition(&module, &format!("@wf__par_budget_{target}"));
                    assert!(entry.contains("@wf__par_budget_fold("), "{entry}");
                    assert!(!entry.contains("@wf__par_acquire_lane("), "{entry}");
                    assert_eq!(
                        entry.contains("@wf__par_recursion_budget()"),
                        !matches!(budget, Some(crate::RecursionBudget::Pinned(_)))
                    );
                    // The cut: a variant handed nothing left enters its own
                    // clone. The refusal control selects the callee's clone at
                    // a refused acquisition, and composes with it unchanged.
                    assert!(variant.contains("par.grain.spent:"), "{variant}");
                    assert!(
                        variant.contains(&format!("@wf__par_seq_{target}(")),
                        "{variant}"
                    );
                    assert_eq!(
                        emitted_body_definition(&module, "@wf__par_budget_fold")
                            .matches(&format!("@wf__par_seq_{target}("))
                            .count(),
                        usize::from(!mutual) + usize::from(sequential)
                    );
                } else {
                    assert_eq!(
                        entry.contains(&format!("@wf__par_seq_{target}(")),
                        sequential
                    );
                }

                assert!(
                    !emitted_body_definition(&module, "@wf__par_seq_fold")
                        .contains("@wf__par_acquire_lane(")
                );
                let mut observed = module
                    .replace(
                        "call ptr @wf__par_acquire_lane(",
                        "call ptr @wf_test_acquire(",
                    )
                    .replace("call void @wf__par_publish(", "call void @wf_test_publish(")
                    .replace("call void @wf__par_join(", "call void @wf_test_join(")
                    .replace("call void @wf__par_release(", "call void @wf_test_release(")
                    .replace(
                        "call i32 @wf__par_pool_active()",
                        "call i32 @wf_test_parallel_world()",
                    )
                    .replace(
                        "call i64 @wf__par_recursion_budget()",
                        "call i64 @wf_test_recursion_budget()",
                    );
                observed.push_str("\ndeclare ptr @wf_test_acquire(i64)\ndeclare void @wf_test_publish(ptr, ptr)\ndeclare void @wf_test_join(ptr)\ndeclare void @wf_test_release(ptr)\ndeclare i32 @wf_test_parallel_world()\ndeclare i64 @wf_test_recursion_budget()\n");
                let directory = test_directory();
                let executable = build_linked_executable(
                    &observed,
                    Some(SEQUENTIAL_REFUSAL_OBSERVER),
                    &[],
                    &directory,
                );
                // The budget the runtime answers, for the forms that ask.
                // Zero is the answer a scheduler-less link gets from the
                // module's own weak stub: the first node runs the clone.
                let derived_values: &[u32] = if budget.is_none() { &[5, 0] } else { &[0] };
                for &derived in derived_values {
                    for granted in [false, true] {
                        let output = Command::new(&executable)
                            .env("WF_TEST_ONE_GRANT", if granted { "1" } else { "0" })
                            .env("WF_TEST_BUDGET", derived.to_string())
                            .bounded_output()
                            .expect("run deterministic refusal schedule");
                        assert!(output.status.success(), "{output:?}");
                        // Full binary tree: 31 internal calls. With no grants
                        // only the right spine tries: 5. A granted root also
                        // runs the left subtree's right spine: 5 + 4. A
                        // budget of N cuts the tree at N levels, and nothing
                        // under the cut acquires anything at all.
                        let levels = match budget {
                            Some(crate::RecursionBudget::Pinned(levels)) => u32::from(levels.get()),
                            // No family: every node of the component offers.
                            Some(crate::RecursionBudget::Off) => 5,
                            Some(crate::RecursionBudget::RuntimeDerived) | None => derived,
                        }
                        .min(5);
                        let granted = granted && levels > 0;
                        let attempts = if levels == 0 {
                            0
                        } else if sequential {
                            if granted { levels + levels - 1 } else { levels }
                        } else {
                            (1 << levels) - 1
                        };
                        assert_eq!(
                            String::from_utf8_lossy(&output.stderr),
                            format!(
                                "attempts={attempts} granted={} released={}\n",
                                u8::from(granted),
                                u8::from(granted)
                            )
                        );
                    }
                }
                std::fs::remove_dir_all(directory).expect("remove refusal artifacts");
            }
        }
    }
}

#[test]
fn recursive_controls_keep_leaf_calls_unchanged() {
    // No descendant compute permission means no clone is needed at the call.
    let source = br#"fn leaf(x: u64) -> result: u64 pure {
  return x +wrap 1_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = leaf(x: 1_u64);
  let b = leaf(x: 2_u64);
  let sum = a +wrap b;
  if sum == 5_u64 {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;
    let reference = emit_with_overlap(source);
    for policy in [
        crate::OverlapLowering::OnWithSequentialRefusal {
            call_grain: crate::CallGrain::Every,
        },
        crate::OverlapLowering::OnWithRecursionBudget {
            budget: crate::RecursionBudget::Pinned(std::num::NonZeroU8::new(3).unwrap()),
            call_grain: crate::CallGrain::Every,
            sequential_refusal: false,
        },
        crate::OverlapLowering::OnWithRecursionBudget {
            budget: crate::RecursionBudget::Off,
            call_grain: crate::CallGrain::Every,
            sequential_refusal: false,
        },
    ] {
        let module = super::emit_lowered(source, policy);
        assert_eq!(module, reference);
    }
    assert!(compile_and_run(&reference).status.success());
}

// C2 removes the suspension-based cycle exclusion. The ordinary linked-call
// protocol is exercised by the worker-helper regression above; recursion
// controls are derived from the same call graph for every function.

const SEQUENTIAL_REFUSAL_OBSERVER: &str = r#"#include <stdio.h>
#include <stdlib.h>
#include <stdalign.h>
static unsigned attempts, grants, releases;
static alignas(16) unsigned char frame[512];
static void (*callback)(void *);
static int joined;
static void require(int value) { if (!value) abort(); }
static void report(void) {
    require(grants == releases);
    fprintf(stderr, "attempts=%u granted=%u released=%u\n", attempts, grants, releases);
}
int wf_test_parallel_world(void) { require(atexit(report) == 0); return 1; }
/* The strong answer to the module's own weak budget stub, so one schedule can
 * be measured at a chosen cut without a scheduler in the link. */
unsigned long long wf_test_recursion_budget(void) {
    const char *budget = getenv("WF_TEST_BUDGET");
    return budget ? strtoull(budget, NULL, 10) : 0;
}
void *wf_test_acquire(unsigned long bytes) {
    require(bytes <= sizeof frame);
    ++attempts;
    const char *grant = getenv("WF_TEST_ONE_GRANT");
    if (attempts == 1 && grant && grant[0] == '1') { ++grants; return frame; }
    return NULL;
}
void wf_test_publish(void *p, void (*run)(void *)) {
    require(p == frame && !callback); callback = run;
}
void wf_test_join(void *p) {
    require(p == frame && callback && !joined); callback(p); joined = 1;
}
void wf_test_release(void *p) {
    require(p == frame && joined && !releases); ++releases;
}
"#;

/// Source permissions, clone/offer shape and actual nonowner execution for
/// both layout folds share one compilation and one observed native image.
/// Public output behavior is exercised separately by the programs collection.
#[test]
fn layout_folds_preserve_permissions_and_each_execute_a_worker() {
    let source = include_bytes!("../../../../tests/programs/par_layout.wf");
    let plain = emit(source);
    assert!(!module_requires_parallel_runtime(&plain));
    let (llvm, ledger) = whitefoot_compile_layout(source);
    let ledger = ledger.join("\n");
    assert!(
        module_requires_parallel_runtime(&llvm),
        "a module with an eligible site must ask for the runtime"
    );

    for name in ["layout", "layout_banded"] {
        let entry = function_body(&llvm, &format!("@wf_{name}"));
        assert!(
            entry.contains("= call i64 @wf__par_recursion_budget()")
                && entry.contains(&format!("call double @wf__par_budget_{name}(")),
            "wf_{name} must obtain a budget and enter its family:\n{entry}"
        );
        let symbol = format!("@wf__par_budget_{name}");
        let symbol = symbol.as_str();
        let fold = function_body(&llvm, symbol);
        assert!(
            fold.contains(&format!("@wf__par_seq_{name}(")),
            "{symbol} must enter its sequential clone with its budget spent:\n{fold}"
        );
        assert!(
            fold.contains("= call ptr @wf__par_acquire_lane(i64 "),
            "{symbol} must acquire a lane for its first child call:\n{fold}"
        );
        assert!(
            fold.contains(", ptr @wf__par_thunk_"),
            "{symbol} must publish the outlined call to the acquired lane:\n{fold}"
        );
        assert!(
            fold.contains("call void @wf__par_join(ptr"),
            "{symbol} must join what it offered:\n{fold}"
        );
    }

    let measure = function_body(&llvm, "@wf_measure_band");
    assert!(
        !measure.contains("call void @wf_trap("),
        "proved source bounds must not lower to a runtime proof-failure call:\n{measure}"
    );
    assert!(
        !measure.contains("wf__par_"),
        "a callee in no permitted pair must name no part of the runtime:\n{measure}"
    );
    assert!(
        ledger.contains("pair(layout, layout)  eligible"),
        "the table-bounded fold's child pair must be reported eligible:\n{ledger}"
    );
    assert!(
        ledger.contains("pair(layout_banded, layout_banded)  eligible"),
        "the caller-bounded fold's child pair must be reported eligible too:\n{ledger}"
    );
    assert!(
        !ledger.contains("not-actualizable"),
        "no verdict may be withheld after all source bounds are proved:\n{ledger}"
    );

    let (observed, host) = crate::native_test_support::observe_layout(&llvm);
    let directory = test_directory();
    let executable = build_linked_executable(&observed, Some(&host), &[], &directory);
    let output = Command::new(executable)
        .env("WF_WORKERS", "4")
        .bounded_output()
        .expect("run observed layout");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(output.stdout, b"420a993efa7437a1 41fa962893d45299\n");
    assert!(output.stderr.is_empty(), "{output:?}");
    std::fs::remove_dir_all(directory).expect("remove observed layout");
}

fn whitefoot_compile_layout(source: &[u8]) -> (String, Vec<String>) {
    crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("par_layout.wf", source)],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::On,
    )
    .map(|(module, ledger)| (module.into_string(), ledger))
    .expect("layout source must compile")
}
