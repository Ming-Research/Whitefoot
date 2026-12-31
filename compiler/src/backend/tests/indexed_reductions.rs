//! Indexed split implementation obligations; complete value oracles live in
//! the program fixture and are also run through its ordinary sequential build.

use super::{BoundedOutput, build_linked_executable, emit, emit_with_overlap, test_directory};
use crate::toolchain::verify_llvm;
use std::path::{Path, PathBuf};
use std::process::Command;

const PROGRAM: &[u8] = include_bytes!("../../../../tests/programs/parallel/indexed_reductions.wf");

const CALL_PROGRAM: &[u8] = include_bytes!("../../../../tests/programs/parallel/indexed_calls.wf");

#[test]
fn indexed_helper_calls_execute_private_blocks_and_preserve_sequential_values() {
    let directory = test_directory();
    let sequential_directory = test_directory();
    let sequential = build_linked_executable(&emit(CALL_PROGRAM), None, &[], &sequential_directory);
    let reference = Command::new(&sequential)
        .env("WF_WORKERS", "1")
        .bounded_output()
        .expect("run sequential helper-call oracle");
    assert_eq!(reference.status.code(), Some(0), "{reference:?}");
    assert!(reference.stderr.is_empty(), "{reference:?}");
    let module = observed_with(
        &emit_with_overlap(CALL_PROGRAM),
        &[
            "call_histogram",
            "slots_histogram",
            "call_marks",
            "shared_call_fields",
            "nested_helper_fields",
            "measure_guarded_calls",
            "empty_call_fields",
            "nested_alias",
        ],
    );
    let executable = build_linked_executable(&module, Some(OBSERVER), &[], &directory);
    for zero in [false, true] {
        let mut command = Command::new(&executable);
        command.env("WF_WORKERS", "4");
        if zero {
            command.env("WF_TEST_ZERO", "1");
        }
        let output = command.bounded_output().expect("run helper-call observer");
        assert_eq!(output.status.code(), Some(0), "zero={zero}: {output:?}");
        assert_eq!(output.stdout, reference.stdout);
        let report = String::from_utf8_lossy(&output.stderr);
        let allocations: u32 = report
            .split_once("indexed allocations=")
            .expect("allocation counter")
            .1
            .split_once(' ')
            .expect("allocation count delimiter")
            .0
            .parse()
            .expect("numeric allocation count");
        if zero {
            assert_eq!(allocations, 0, "{report}");
            // The first seven tags total 13 leaves; each alias shape adds 1 outer + 16 inner: 13 + 2 * 17 = 47.
            assert!(
                report.contains("indexed allocations=0 leaves=47\n"),
                "{report}"
            );
            assert!(
                report.contains("indexed loops=1,1,1,1,5,2,2,34\n"),
                "{report}"
            );
        } else {
            // Ten nonnested roots cost five allocations each (directory
            // plus four blocks). The nested root costs five plus four inner
            // splits of five. Sibling families must share each allocation.
            // Alias shapes add 17 * 5 block allocations and 17 dense slabs: 75 + 85 + 17 = 177.
            assert_eq!(allocations, 177, "{report}");
            // Budget 2 gives four leaves per 16-iteration alias loop: 52 + 2 * (4 + 16 * 4) = 188.
            assert!(
                report.contains("indexed allocations=177 leaves=188\n"),
                "{report}"
            );
            assert!(
                report.contains("indexed loops=4,4,4,4,20,8,8,136\n"),
                "{report}"
            );
        }
    }
    // Fail directories and leaf blocks, including later roots of one
    // multi-root split. The observer checks the acquired prefixes are freed.
    for fail in (1..=5).chain([16, 17, 20, 21, 25]) {
        let output = Command::new(&executable)
            .env("WF_WORKERS", "4")
            .env("WF_TEST_FAIL", fail.to_string())
            .bounded_output()
            .expect("fail a private directory or block acquisition");
        assert_eq!(output.status.code(), Some(90), "failure {fail}: {output:?}");
    }
    std::fs::remove_dir_all(directory).expect("remove helper-call observer artifacts");
    std::fs::remove_dir_all(sequential_directory).expect("remove sequential helper-call artifacts");
}

/// The conformance case with every update of the shared root under one
/// operation: its helper's row writes the whole cells, so an update of a
/// sibling field accumulates beside the call only with the call's operation
/// [PAR-4].
pub(crate) fn aliased_updates_of_one_operation() -> String {
    let source =
        include_str!("../../../../tests/conformance/cases/par2-pos-indexed-aliased-updates.wf");
    let changed = source
        .replace("product *wrap 2_u64", "product +wrap 1_u64")
        .replace("65553_u64", "34_u64");
    assert_eq!(changed.matches("product +wrap 1_u64").count(), 2);
    assert_eq!(changed.matches("34_u64").count(), 2);
    changed
}

#[test]
fn indexed_aliases_execute_one_private_storage_per_resolved_root() {
    let directory = test_directory();
    let executable = observed_executable(
        &aliased_updates_of_one_operation(),
        &["calls", "direct", "fields_reversed", "fields", "mixed"],
        &directory,
    );
    for zero in [false, true] {
        let report = run_observed(&executable, zero);
        if zero {
            assert!(
                report.contains("indexed allocations=0 leaves=5\n"),
                "{report}"
            );
            assert!(
                report.contains("indexed loops=1,1,1,1,1,0,0,0\n"),
                "{report}"
            );
        } else {
            // One dense family allocation, plus four root directories each
            // with four leaf blocks. Aliased sibling fields share a block.
            assert!(
                report.contains("indexed allocations=21 leaves=20\n"),
                "{report}"
            );
            assert!(
                report.contains("indexed loops=4,4,4,4,4,0,0,0\n"),
                "{report}"
            );
        }
    }
    std::fs::remove_dir_all(directory).expect("remove alias observer artifacts");
}

/// [PAR-2] the loops of `par2-pos-indexed-helper-call` update an array through
/// a helper that reads its length before each update: at four workers each is
/// split into four leaves, and the program, which compares each result with the
/// sequential one, exits 0 as it does unsplit.
#[test]
fn indexed_helpers_that_read_a_length_split_and_keep_the_sequential_values() {
    let source =
        include_str!("../../../../tests/conformance/cases/par2-pos-indexed-helper-call.wf");
    let directory = test_directory();
    let executable = observed_executable(
        source,
        &["reduce", "composed", "nested_owner", "two_roots"],
        &directory,
    );
    for (zero, leaves) in [(false, 4), (true, 1)] {
        let report = run_observed(&executable, zero);
        assert!(
            report.contains(&format!(
                "indexed loops={leaves},{leaves},{leaves},{leaves},"
            )),
            "zero={zero}: {report}"
        );
    }
    std::fs::remove_dir_all(directory).expect("remove length-reading helper artifacts");
}

#[test]
fn indexed_ir_contains_private_fill_ordered_combine_and_release() {
    let module = emit_with_overlap(PROGRAM);
    for expected in [
        ".allocation = call ptr @wf__heap_take",
        ".fill.head:",
        "store i64 9223372036854775807, ptr %indexed.",
        "store i64 -9223372036854775808, ptr %indexed.",
        "store i64 1, ptr %indexed.",
        ".combine.head:",
        " = urem i64 %indexed.",
        "call void @wf__heap_give(ptr %indexed.",
        "@llvm.umul.with.overflow.i64",
        "@llvm.uadd.with.overflow.i64",
        ".pays = icmp ugt i64",
    ] {
        assert!(module.contains(expected), "missing {expected}:\n{module}");
    }
    assert!(!emit(PROGRAM).contains("%indexed."));
    // The site folds ascending flat offsets (leaf-major, cell-minor), after
    // the structured splitter call has joined, and releases afterwards.
    for name in ["histogram", "extrema", "products"] {
        let body = super::emitted_body(&module, name);
        let split = body.find("@wf__par_split_").expect("split call");
        let combine = body.find(".combine.head:").expect("combine loop");
        let free = body[combine..]
            .find("call void @wf__heap_give")
            .expect("release after combine");
        assert!(split < combine && free > 0);
        assert!(body.contains(".next = add i64 %indexed."));
    }
}

/// The join reads and writes no element its leaf left at the identity: an
/// enclosing split may be writing it meanwhile. It decides from the private
/// cell alone, before it forms the element's address, in the dense slabs of a
/// loop that updates its array itself and in the blocks of one whose helper
/// does.
#[test]
fn the_join_decides_from_the_private_cell_before_it_touches_the_element() {
    for (program, functions) in [
        (PROGRAM, ["histogram", "extrema", "products"].as_slice()),
        (
            CALL_PROGRAM,
            ["call_histogram", "slots_histogram"].as_slice(),
        ),
    ] {
        let module = emit_with_overlap(program);
        for name in functions {
            let body = super::emitted_body(&module, name);
            let mut joins = 0;
            for join in body.split(".combine.head:\n").skip(1) {
                let end = join.find("wf__heap_give").unwrap_or(join.len());
                let join = &join[..end];
                let decided = join
                    .find(".untouched = icmp eq ")
                    .unwrap_or_else(|| panic!("{name}: the join tests no private cell:\n{join}"));
                let (before, after) = join.split_at(decided);
                assert_eq!(before.matches(" = load i").count(), 1, "{name}:\n{join}");
                assert!(before.contains(".right = load i"), "{name}:\n{join}");
                assert!(!before.contains("store "), "{name}:\n{join}");
                assert!(
                    after.find("br i1 ") < after.find(".left = load i")
                        && after.contains("store i"),
                    "{name}:\n{join}"
                );
                joins += 1;
            }
            assert!(joins > 0, "{name}:\n{body}");
        }
    }
}

/// Force an allowance at the ordinary runtime query, then observe actual
/// private allocations and leaf invocations. A correct answer reached only
/// through the sequential clone fails the observer.
fn observed(module: &str) -> String {
    observed_with(module, &["histogram", "extrema", "products"])
}

/// [`observed`] with the leaf counters tagged by the position of the first
/// listed source function name found in a chunk's symbol; any other chunk
/// carries the tag after the last name.
fn observed_with(module: &str, names: &[&str]) -> String {
    let mut output = String::new();
    let mut chunk_entry = None;
    for line in module.lines() {
        if line.starts_with("define ") && line.contains("@wf__par_chunk_") {
            chunk_entry = Some(
                names
                    .iter()
                    .position(|name| line.contains(name))
                    .unwrap_or(names.len()),
            );
        }
        let line = if line.contains(".allocation = call ptr @wf__heap_take(") {
            line.replace("@wf__heap_take(", "@wf_test_private_allocate(")
        } else if line.contains("call void @wf__heap_give(ptr %indexed.") {
            line.replace("@wf__heap_give(", "@wf_test_private_free(")
        } else {
            line.replace(
                "call i64 @wf__par_split_budget(",
                "call i64 @wf_test_indexed_budget(",
            )
            .replace(
                "call void @wf_resource_abort()",
                "call void @wf_test_indexed_abort()",
            )
        };
        output.push_str(&line);
        output.push('\n');
        if line.ends_with(':')
            && let Some(tag) = chunk_entry.take()
        {
            output.push_str(&format!("  call void @wf_test_indexed_leaf(i32 {tag})\n"));
        }
    }
    output.push_str("\ndeclare ptr @wf_test_private_allocate(i64)\ndeclare void @wf_test_private_free(ptr, i64)\ndeclare i64 @wf_test_indexed_budget(i64, i64)\ndeclare void @wf_test_indexed_abort()\ndeclare void @wf_test_indexed_leaf(i32)\n");
    output
}

const OBSERVER: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdatomic.h>
static _Atomic unsigned allocations, releases, live, leaves, loops[8];
uint64_t wf_test_indexed_budget(uint64_t span, uint64_t weight) {
    (void)span; (void)weight;
    return getenv("WF_TEST_ZERO") ? 0 : 2;
}
void wf_test_indexed_leaf(unsigned tag) {
    if (tag >= 8) _Exit(113);
    atomic_fetch_add(&leaves, 1);
    atomic_fetch_add(&loops[tag], 1);
}
void *wf_test_private_allocate(uint64_t bytes) {
    unsigned n = atomic_fetch_add(&allocations, 1) + 1;
    const char *fail = getenv("WF_TEST_FAIL");
    if (fail && n == (unsigned)atoi(fail)) return NULL;
    uint64_t *block = malloc(sizeof(*block) + (size_t)bytes);
    void *p = block ? block + 1 : NULL;
    if (block) {
        *block = bytes;
        atomic_fetch_add(&live, 1);
    }
    for (uint64_t i = 0; p && i < bytes; ++i)
        ((unsigned char *)p)[i] = (unsigned char)((i * 0x9E3779B1u) >> 11);
    return p;
}
void wf_test_private_free(void *p, uint64_t bytes) {
    if (!p || !atomic_load(&live)) _Exit(110);
    uint64_t *block = (uint64_t *)p - 1;
    if (*block != bytes) _Exit(116);
    atomic_fetch_sub(&live, 1);
    atomic_fetch_add(&releases, 1);
    free(block);
}
void wf_test_indexed_abort(void) {
    const char *fail = getenv("WF_TEST_FAIL");
    if (!fail || atomic_load(&live) ||
        atomic_load(&allocations) != (unsigned)atoi(fail) ||
        atomic_load(&releases) + 1 != atomic_load(&allocations)) _Exit(111);
    _Exit(90);
}
static void report(void) {
    unsigned a = atomic_load(&allocations), r = atomic_load(&releases);
    unsigned l = atomic_load(&leaves);
    int zero = getenv("WF_TEST_ZERO") || getenv("WF_TEST_TINY");
    if (atomic_load(&live) || a != r || (!zero && (!a || l < 4)) ||
        (zero && a) || getenv("WF_TEST_FAIL")) _Exit(112);
    if (getenv("WF_TEST_PROGRAM")) {
        unsigned expected = zero ? 1 : 4;
        if (a != (zero ? 0 : 4)) _Exit(114);
        for (unsigned i = 0; i < 3; ++i)
            if (atomic_load(&loops[i]) != expected) _Exit(115);
    }
    fprintf(stderr, "indexed allocations=%u leaves=%u\n", a, l);
    fprintf(stderr, "indexed loops=%u,%u,%u,%u,%u,%u,%u,%u\n",
            atomic_load(&loops[0]), atomic_load(&loops[1]), atomic_load(&loops[2]),
            atomic_load(&loops[3]), atomic_load(&loops[4]), atomic_load(&loops[5]),
            atomic_load(&loops[6]), atomic_load(&loops[7]));
}
__attribute__((constructor)) static void setup(void) { atexit(report); }
"#;

#[test]
fn indexed_split_executes_private_leaves_and_zero_budget_executes_source() {
    let directory = test_directory();
    let module = observed(&emit_with_overlap(PROGRAM));
    let executable = build_linked_executable(&module, Some(OBSERVER), &[], &directory);
    for zero in [false, true] {
        let mut command = Command::new(&executable);
        command.env("WF_WORKERS", "4").env("WF_TEST_PROGRAM", "1");
        if zero {
            command.env("WF_TEST_ZERO", "1");
        }
        let output = command.bounded_output().expect("run indexed program");
        assert_eq!(output.status.code(), Some(0), "zero={zero}: {output:?}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("indexed allocations="));
    }
    std::fs::remove_dir_all(directory).expect("remove indexed native artifacts");
}

const TWO_ROOTS: &str = r#"fn main() -> status: std::process::ExitStatus pure {
  doc "Two live private roots exercise release when the second allocation fails.";
  let low = array_filled::<i64, 4>(value: 100_i64);
  let high = array_filled::<i64, 4>(value: -100_i64);
  for (i in 0_u64..262144_u64) {
    set low[0_u64] = imin(low[0_u64], 7_i64);
    set high[0_u64] = imax(high[0_u64], -7_i64);
  }
  if low[0_u64] != 7_i64 {
    return std::process::exit_status(code: 1_u8);
  }
  if high[0_u64] != -7_i64 {
    return std::process::exit_status(code: 2_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn indexed_allocation_failure_releases_every_previously_acquired_buffer() {
    let directory = test_directory();
    let module = observed(&emit_with_overlap(TWO_ROOTS.as_bytes()));
    let executable = build_linked_executable(&module, Some(OBSERVER), &[], &directory);
    for fail in ["1", "2"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", "4")
            .env("WF_TEST_FAIL", fail)
            .bounded_output()
            .expect("run resource failure");
        assert_eq!(
            output.status.code(),
            Some(90),
            "allocation {fail}: {output:?}"
        );
    }
    std::fs::remove_dir_all(directory).expect("remove resource test artifacts");
}

#[test]
fn indexed_tiny_loop_refuses_buffers_even_when_runtime_offers_a_split() {
    let source = TWO_ROOTS
        .replace("i64, 4>", "i64, 4096>")
        .replace("262144_u64", "4_u64");
    let directory = test_directory();
    let module = observed(&emit_with_overlap(source.as_bytes()));
    let executable = build_linked_executable(&module, Some(OBSERVER), &[], &directory);
    let output = Command::new(&executable)
        .env("WF_WORKERS", "4")
        .env("WF_TEST_TINY", "1")
        .bounded_output()
        .expect("run refused indexed split");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        report.contains("indexed allocations=0 leaves=1"),
        "{report}"
    );
    std::fs::remove_dir_all(directory).expect("remove grain test artifacts");
}

#[test]
fn indexed_storage_shapes_and_all_operations_emit_private_ranges() {
    // These formal fixtures already own the type/operation coverage. This
    // checks their lowering payload, without changing conformance verdicts.
    let shapes = include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-shapes.wf");
    let module = emit_with_overlap(shapes);
    for name in [
        "slots",
        "inline_array",
        "referenced",
        "several_roots",
        "branches",
        "overlapping_maps",
        "measured_index",
        "borrowed_index",
    ] {
        let body = super::emitted_body(&module, name);
        assert!(
            body.contains(".allocation = call ptr @wf__heap_take"),
            "{name}: {body}"
        );
    }
    for source in [
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-band.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-bor.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-bxor.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-iand.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-ior.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/par2-pos-indexed-ixor.wf").as_slice(),
    ] {
        let module = emit_with_overlap(source);
        assert!(module.contains(".fill.head:"));
        assert!(module.contains(".combine.head:"));
    }
}

#[test]
fn indexed_capture_pruning_keeps_counts_and_rebinds_refused_roots() {
    for (length, splits) in [(1, true), (256, false)] {
        // A live by-value array forces the shared target-layout query after
        // pruning. The small one fits; the wide one must reuse the body with
        // indexed ranges rebound to the original cells.
        let source = format!(
            r#"fn folded(values: Array<u8, {length}>) -> result: u64 pure {{
  let cells = array_filled::<u64, 4>(value: 3_u64);
  for (i in 0_u64..262144_u64) {{
    let copied = values;
    let byte = copied[0_u64];
    let word = cvt::<u8, u64>(byte);
    set cells[0_u64] = cells[0_u64] +wrap word;
  }}
  return cells[0_u64];
}}

fn main() -> status: std::process::ExitStatus pure {{
  let values = array_filled::<u8, {length}>(value: 19_u8);
  let total = folded(values: values);
  if total != 4980739_u64 {{
    return std::process::exit_status(code: 1_u8);
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        let module = emit_with_overlap(source.as_bytes());
        let body = super::emitted_body(&module, "folded");
        assert_eq!(
            body.contains(".allocation = call ptr @wf__heap_take"),
            splits,
            "length={length}: {body}"
        );
        let directory = test_directory();
        let executable =
            build_linked_executable(&observed(&module), Some(OBSERVER), &[], &directory);
        let mut command = Command::new(&executable);
        command.env("WF_WORKERS", "4");
        if !splits {
            command.env("WF_TEST_ZERO", "1");
        }
        let output = command.bounded_output().expect("run indexed capture frame");
        assert_eq!(output.status.code(), Some(0), "length={length}: {output:?}");
        let report = String::from_utf8_lossy(&output.stderr);
        let expected = if splits {
            "indexed allocations=1 leaves=4"
        } else {
            "indexed allocations=0 leaves=0"
        };
        assert!(report.contains(expected), "length={length}: {report}");
        std::fs::remove_dir_all(directory).expect("remove capture frame artifacts");
    }
}

const ITERATIONS: u64 = 262_144;
const QUARTER: u64 = ITERATIONS / 4;
const CELLS: usize = 8;
const TOUCHED: u64 = 5;
const OPERATION_FUNCTIONS: [&str; 6] = [
    "int_and", "int_or", "int_xor", "bool_and", "bool_or", "bool_xor",
];

const INT_AND: &str = r#"fn int_and() -> made: Box<Array<u64>> pure {
  doc "Each quarter of the iterations clears its own lane; all of them clear a shared bit and a cell mark; untouched cells keep the all-ones incoming value.";
  let cells = box_array_filled::<u64>(count: 8_u64, value: 18446744073709551615_u64);
  for (i in 0_u64..262144_u64) {
    let quarter = i / 65536_u64;
    let bucket = i % 5_u64;
    let lane = 1_u64;
    if quarter == 1_u64 {
      set lane = 2_u64;
    } else if quarter == 2_u64 {
      set lane = 4_u64;
    } else if quarter == 3_u64 {
      set lane = 8_u64;
    }
    let step = bucket +wrap 1_u64;
    let mark = step *wrap 65536_u64;
    let shared = ior(lane, 256_u64);
    let clear = ior(shared, mark);
    let keep = inot(clear);
    set cells.inner[bucket] = iand(cells.inner[bucket], keep);
  }
  return move cells;
}
"#;

const INT_OR: &str = r#"fn int_or() -> made: Box<Array<u64>> pure {
  doc "Each quarter sets its own lane; all of them set a shared bit and a cell mark; untouched cells keep a nonzero incoming value.";
  let cells = box_array_filled::<u64>(count: 8_u64, value: 1099511627776_u64);
  for (i in 0_u64..262144_u64) {
    let quarter = i / 65536_u64;
    let bucket = i % 5_u64;
    let lane = 1_u64;
    if quarter == 1_u64 {
      set lane = 2_u64;
    } else if quarter == 2_u64 {
      set lane = 4_u64;
    } else if quarter == 3_u64 {
      set lane = 8_u64;
    }
    let step = bucket +wrap 1_u64;
    let mark = step *wrap 65536_u64;
    let shared = ior(lane, 256_u64);
    let bits = ior(shared, mark);
    set cells.inner[bucket] = ior(cells.inner[bucket], bits);
  }
  return move cells;
}
"#;

const INT_XOR: &str = r#"fn int_xor() -> made: Box<Array<u64>> pure {
  doc "Pseudorandom contributions give every leaf and cell an odd or even number of distinct hits; untouched cells keep a nonzero incoming value.";
  let cells = box_array_filled::<u64>(count: 8_u64, value: 1311768467463790320_u64);
  for (i in 0_u64..262144_u64) {
    let bucket = i % 5_u64;
    let scaled = i *wrap 2654435761_u64;
    let value = scaled +wrap 40503_u64;
    set cells.inner[bucket] = ixor(cells.inner[bucket], value);
  }
  return move cells;
}
"#;

const BOOL_AND: &str = r#"fn bool_and() -> made: Box<Array<Bool>> pure {
  doc "Cells zero to three see one quarter that contributes False, cell four sees two, and the remaining cells keep True.";
  let seed = True();
  let cells = box_array_filled::<Bool>(count: 8_u64, value: seed);
  for (i in 0_u64..262144_u64) {
    let quarter = i / 65536_u64;
    let bucket = i % 5_u64;
    let same = quarter == bucket;
    let corner = bucket == 4_u64;
    let early = quarter < 2_u64;
    let both = band(corner, early);
    let clearing = bor(same, both);
    let flag = bnot(clearing);
    set cells.inner[bucket] = band(cells.inner[bucket], flag);
  }
  return move cells;
}
"#;

const BOOL_OR: &str = r#"fn bool_or() -> made: Box<Array<Bool>> pure {
  doc "Cells zero to three see one quarter that contributes True, cell four sees two, and the remaining cells keep False.";
  let seed = False();
  let cells = box_array_filled::<Bool>(count: 8_u64, value: seed);
  for (i in 0_u64..262144_u64) {
    let quarter = i / 65536_u64;
    let bucket = i % 5_u64;
    let same = quarter == bucket;
    let corner = bucket == 4_u64;
    let late = quarter >= 2_u64;
    let both = band(corner, late);
    let flag = bor(same, both);
    set cells.inner[bucket] = bor(cells.inner[bucket], flag);
  }
  return move cells;
}
"#;

const BOOL_XOR: &str = r#"fn bool_xor() -> made: Box<Array<Bool>> pure {
  doc "Every third iteration contributes True, so the hits of a cell are odd in some leaves and even in others; untouched cells keep True.";
  let seed = True();
  let cells = box_array_filled::<Bool>(count: 8_u64, value: seed);
  for (i in 0_u64..262144_u64) {
    let bucket = i % 5_u64;
    let phase = i % 3_u64;
    let flag = phase == 0_u64;
    set cells.inner[bucket] = bxor(cells.inner[bucket], flag);
  }
  return move cells;
}
"#;

/// The sequential meaning of one integer loop, from the definition of
/// `set cells[i % 5] = cells[i % 5] op x(i)` alone.
fn fold_words(
    init: u64,
    contribution: impl Fn(u64) -> u64,
    combine: fn(u64, u64) -> u64,
) -> [u64; CELLS] {
    let mut cells = [init; CELLS];
    for i in 0..ITERATIONS {
        let bucket = (i % TOUCHED) as usize;
        cells[bucket] = combine(cells[bucket], contribution(i));
    }
    cells
}

/// The same fold for Boolean cells.
fn fold_flags(
    init: bool,
    contribution: impl Fn(u64) -> bool,
    combine: fn(bool, bool) -> bool,
) -> [bool; CELLS] {
    let mut cells = [init; CELLS];
    for i in 0..ITERATIONS {
        let bucket = (i % TOUCHED) as usize;
        cells[bucket] = combine(cells[bucket], contribution(i));
    }
    cells
}

/// Quarter q of the iterations is leaf q once a budget of two halves the range
/// twice; its lane is the bit q.
fn lane_bits(i: u64) -> u64 {
    (1_u64 << (i / QUARTER)) | 256 | ((i % TOUCHED + 1) * 65_536)
}

enum Cells {
    Words([u64; CELLS]),
    Flags([bool; CELLS]),
}

fn operation_expectations() -> Vec<(&'static str, Cells)> {
    let and = fold_words(u64::MAX, |i| !lane_bits(i), |cell, bits| cell & bits);
    let or = fold_words(1 << 40, lane_bits, |cell, bits| cell | bits);
    let xor = fold_words(
        0x1234_5678_9ABC_DEF0,
        |i| i.wrapping_mul(2_654_435_761).wrapping_add(40_503),
        |cell, bits| cell ^ bits,
    );
    let band = fold_flags(
        true,
        |i| {
            let (quarter, bucket) = (i / QUARTER, i % TOUCHED);
            !(quarter == bucket || (bucket == 4 && quarter < 2))
        },
        |cell, flag| cell & flag,
    );
    let bor = fold_flags(
        false,
        |i| {
            let (quarter, bucket) = (i / QUARTER, i % TOUCHED);
            quarter == bucket || (bucket == 4 && quarter >= 2)
        },
        |cell, flag| cell | flag,
    );
    let bxor = fold_flags(true, |i| i % 3 == 0, |cell, flag| cell ^ flag);
    // Fixed anchors computed once outside this module keep the oracle itself
    // from drifting with the fixture arithmetic.
    assert_eq!(and[0], 0xFFFF_FFFF_FFFE_FEF0);
    assert_eq!(and[CELLS - 1], u64::MAX);
    assert_eq!(or[0], 0x0100_0001_010F);
    assert_eq!(or[CELLS - 1], 1 << 40);
    assert_eq!(xor[4], 0x1237_D540_037F_C1AC);
    assert_eq!(xor[CELLS - 1], 0x1234_5678_9ABC_DEF0);
    assert_eq!(bxor, [false, true, true, false, true, true, true, true]);
    assert_eq!(band, [false, false, false, false, false, true, true, true]);
    assert_eq!(bor, [true, true, true, true, true, false, false, false]);
    vec![
        ("int_and", Cells::Words(and)),
        ("int_or", Cells::Words(or)),
        ("int_xor", Cells::Words(xor)),
        ("bool_and", Cells::Flags(band)),
        ("bool_or", Cells::Flags(bor)),
        ("bool_xor", Cells::Flags(bxor)),
    ]
}

/// The six loops followed by a driver whose every comparison is a literal
/// computed by the Rust oracle above, never by another compilation.
fn operations_source() -> String {
    let mut source = String::new();
    for function in [INT_AND, INT_OR, INT_XOR, BOOL_AND, BOOL_OR, BOOL_XOR] {
        source.push_str(function);
        source.push('\n');
    }
    source.push_str("fn main() -> status: std::process::ExitStatus pure {\n");
    for (ordinal, (name, cells)) in operation_expectations().iter().enumerate() {
        source.push_str(&format!(
            "  let res_{name} = {name}();\n  let len_{name} = res_{name}.inner.len;\n  if len_{name} != 8_u64 {{\n    return std::process::exit_status(code: {}_u8);\n  }}\n",
            ordinal + 1
        ));
        for cell in 0..CELLS {
            let code = 10 * (ordinal + 1) + cell;
            let failure = format!("    return std::process::exit_status(code: {code}_u8);\n");
            match cells {
                Cells::Words(values) => source.push_str(&format!(
                    "  if res_{name}.inner[{cell}_u64] != {}_u64 {{\n{failure}  }}\n",
                    values[cell]
                )),
                Cells::Flags(values) => {
                    source.push_str(&format!(
                        "  let seen_{name}_{cell} = res_{name}.inner[{cell}_u64];\n"
                    ));
                    if values[cell] {
                        source.push_str(&format!(
                            "  let flipped_{name}_{cell} = bnot(seen_{name}_{cell});\n  if flipped_{name}_{cell} {{\n{failure}  }}\n"
                        ));
                    } else {
                        source.push_str(&format!("  if seen_{name}_{cell} {{\n{failure}  }}\n"));
                    }
                }
            }
        }
    }
    source.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    source
}

/// Instrument `source` with the forced-allowance observer and link it.
fn observed_executable(source: &str, names: &[&str], directory: &Path) -> PathBuf {
    let module = observed_with(&emit_with_overlap(source.as_bytes()), names);
    build_linked_executable(&module, Some(OBSERVER), &[], directory)
}

/// Run an observed program with four workers and return the observer's
/// report. A nonzero exit is the program's own failing comparison or the
/// observer's accounting failure (leaked or unmatched private storage).
fn run_observed(executable: &Path, zero: bool) -> String {
    let mut command = Command::new(executable);
    command.env("WF_WORKERS", "4");
    if zero {
        command.env("WF_TEST_ZERO", "1");
    }
    let output = command.bounded_output().expect("run observed program");
    assert_eq!(
        output.status.code(),
        Some(0),
        "zero={zero}: exit code 10*(operation+1)+cell names the first wrong cell: {output:?}"
    );
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn indexed_bitwise_and_boolean_combines_match_an_independent_oracle_across_forced_leaves() {
    let source = operations_source();
    let module = emit_with_overlap(source.as_bytes());
    for name in OPERATION_FUNCTIONS {
        let body = super::emitted_body(&module, name);
        assert!(
            body.contains(".allocation = call ptr @wf__heap_take"),
            "{name} must be permitted to split:\n{body}"
        );
    }
    let directory = test_directory();
    let executable = observed_executable(&source, &OPERATION_FUNCTIONS, &directory);
    // Budget two halves the range twice: every loop runs four leaves over
    // four private ranges, each combined into the root after the join. The
    // observer fails the run unless every private range was freed.
    let report = run_observed(&executable, false);
    assert!(
        report.contains("indexed allocations=6 leaves=24\n"),
        "{report}"
    );
    assert!(
        report.contains("indexed loops=4,4,4,4,4,4,0,0\n"),
        "{report}"
    );
    // The same source with no allowance allocates nothing and still matches
    // the oracle, so the oracle and the fixture agree on the sequential meaning.
    let report = run_observed(&executable, true);
    assert!(
        report.contains("indexed allocations=0 leaves=6\n"),
        "{report}"
    );
    std::fs::remove_dir_all(directory).expect("remove operation artifacts");
}

/// One operation an indexed family combines under, with what the four touched
/// cells receive. Cell 0 receives `amount`, cell 1 the identity, cell 2 the
/// two values of `pair` by turns, which cancel, and cell 3 `other`.
struct Combined<T> {
    name: &'static str,
    update: &'static str,
    combine: fn(T, T) -> T,
    incoming: T,
    identity: T,
    amount: T,
    pair: [T; 2],
    other: T,
}

const WORDS: [Combined<u64>; 8] = [
    Combined {
        name: "add_wrap",
        update: "cells.inner[bucket] +wrap amount",
        combine: u64::wrapping_add,
        incoming: 11,
        identity: 0,
        amount: 3,
        pair: [1, u64::MAX],
        other: 1 << 60,
    },
    Combined {
        name: "add_sat",
        update: "cells.inner[bucket] +sat amount",
        combine: u64::saturating_add,
        incoming: 11,
        identity: 0,
        amount: 3,
        pair: [0, 0],
        other: 1 << 60,
    },
    Combined {
        name: "multiply_wrap",
        update: "cells.inner[bucket] *wrap amount",
        combine: u64::wrapping_mul,
        incoming: 11,
        identity: 1,
        amount: 3,
        // Three and its inverse modulo two to the sixty-fourth.
        pair: [3, 12_297_829_382_473_034_411],
        other: 5,
    },
    Combined {
        name: "bit_and",
        update: "iand(cells.inner[bucket], amount)",
        combine: |cell, amount| cell & amount,
        incoming: 0xFF,
        identity: u64::MAX,
        amount: 0xF0,
        pair: [u64::MAX, u64::MAX],
        other: 0x0F,
    },
    Combined {
        name: "bit_or",
        update: "ior(cells.inner[bucket], amount)",
        combine: |cell, amount| cell | amount,
        incoming: 0x0F,
        identity: 0,
        amount: 0xF0,
        pair: [0, 0],
        other: 0x100,
    },
    Combined {
        name: "bit_xor",
        update: "ixor(cells.inner[bucket], amount)",
        combine: |cell, amount| cell ^ amount,
        incoming: 0x0F,
        identity: 0,
        amount: 0xF0,
        pair: [5, 5],
        other: 0x101,
    },
    Combined {
        name: "minimum",
        update: "imin(cells.inner[bucket], amount)",
        combine: Ord::min,
        incoming: 11,
        identity: u64::MAX,
        amount: 3,
        pair: [u64::MAX, u64::MAX],
        other: 12,
    },
    Combined {
        name: "maximum",
        update: "imax(cells.inner[bucket], amount)",
        combine: Ord::max,
        incoming: 11,
        identity: 0,
        amount: 3,
        pair: [0, 0],
        other: 12,
    },
];

const FLAGS: [Combined<bool>; 3] = [
    Combined {
        name: "flag_and",
        update: "band(cells.inner[bucket], amount)",
        combine: |cell, amount| cell & amount,
        incoming: true,
        identity: true,
        amount: false,
        pair: [true, true],
        other: true,
    },
    Combined {
        name: "flag_or",
        update: "bor(cells.inner[bucket], amount)",
        combine: |cell, amount| cell | amount,
        incoming: false,
        identity: false,
        amount: true,
        pair: [false, false],
        other: false,
    },
    Combined {
        name: "flag_xor",
        update: "bxor(cells.inner[bucket], amount)",
        combine: |cell, amount| cell ^ amount,
        incoming: true,
        identity: false,
        amount: true,
        pair: [true, true],
        other: true,
    },
];

impl<T: Copy> Combined<T> {
    /// What iteration `i` contributes to the cell `i % 4`.
    fn contribution(&self, i: u64) -> T {
        match i % 4 {
            0 => self.amount,
            1 => self.identity,
            2 => self.pair[usize::from(i % 8 != 2)],
            _ => self.other,
        }
    }

    fn cells(&self) -> [T; CELLS] {
        let mut cells = [self.incoming; CELLS];
        for i in 0..ITERATIONS {
            let cell = &mut cells[(i % 4) as usize];
            *cell = (self.combine)(*cell, self.contribution(i));
        }
        cells
    }

    fn function(&self, ty: &str, literal: impl Fn(T) -> String) -> String {
        format!(
            "fn {name}() -> made: Box<Array<{ty}>> pure {{\n  let incoming = {incoming};\n  let cells = box_array_filled::<{ty}>(count: 8_u64, value: incoming);\n  for (i in 0_u64..{ITERATIONS}_u64) {{\n    let bucket = i % 4_u64;\n    let phase = i % 8_u64;\n    let amount = {amount};\n    if bucket == 1_u64 {{\n      set amount = {identity};\n    }} else if bucket == 3_u64 {{\n      set amount = {other};\n    }} else if phase == 2_u64 {{\n      set amount = {first};\n    }} else if phase == 6_u64 {{\n      set amount = {second};\n    }}\n    set cells.inner[bucket] = {update};\n  }}\n  return move cells;\n}}\n\n",
            name = self.name,
            update = self.update,
            incoming = literal(self.incoming),
            amount = literal(self.amount),
            identity = literal(self.identity),
            other = literal(self.other),
            first = literal(self.pair[0]),
            second = literal(self.pair[1]),
        )
    }
}

/// Every admitted operation keeps the cells no iteration touches and those
/// whose contributions combine to its identity, each with an incoming value
/// of its own, beside cells it changes. The expected cells come from the
/// operations of Rust.
#[test]
fn every_operation_keeps_untouched_cells_and_cells_that_receive_the_identity() {
    let word = |value: u64| format!("{value}_u64");
    let flag = |value: bool| if value { "True()" } else { "False()" }.to_owned();
    let mut source = String::new();
    let mut main = String::from("fn main() -> status: std::process::ExitStatus pure {\n");
    let mut names = Vec::new();
    let mut check = |name: &str, tests: Vec<String>| {
        let ordinal = names.len();
        main.push_str(&format!(
            "  let res_{name} = {name}();\n  if res_{name}.inner.len != 8_u64 {{\n    return std::process::exit_status(code: {}_u8);\n  }}\n",
            200 + ordinal
        ));
        for (cell, test) in tests.iter().enumerate() {
            main.push_str(&format!(
                "  let seen_{name}_{cell} = res_{name}.inner[{cell}_u64];\n{test}    return std::process::exit_status(code: {}_u8);\n  }}\n",
                16 * ordinal + cell + 1
            ));
        }
        names.push(name.to_owned());
    };
    for operation in &WORDS {
        source.push_str(&operation.function("u64", word));
        let cells = operation.cells();
        assert_eq!(cells[1], operation.incoming, "{}", operation.name);
        assert_eq!(cells[2], operation.incoming, "{}", operation.name);
        let tests = cells.iter().enumerate().map(|(cell, value)| {
            format!("  if seen_{}_{cell} != {value}_u64 {{\n", operation.name)
        });
        check(operation.name, tests.collect());
    }
    for operation in &FLAGS {
        source.push_str(&operation.function("Bool", flag));
        let tests = operation.cells().into_iter().enumerate();
        let tests = tests.map(|(cell, value)| {
            let seen = format!("seen_{}_{cell}", operation.name);
            if value {
                format!("  let not_{seen} = bnot({seen});\n  if not_{seen} {{\n")
            } else {
                format!("  if {seen} {{\n")
            }
        });
        check(operation.name, tests.collect());
    }
    main.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    source.push_str(&main);
    let directory = test_directory();
    let executable = observed_executable(&source, &[], &directory);
    let count = names.len();
    for (zero, allocations, leaves) in [(false, count, 4 * count), (true, 0, count)] {
        let report = run_observed(&executable, zero);
        let expected = format!("indexed allocations={allocations} leaves={leaves}\n");
        assert!(report.contains(&expected), "{expected}{report}");
    }
    std::fs::remove_dir_all(directory).expect("remove operation artifacts");
}

const OUTER_SHARED: u64 = 32;
const OUTER_OWNED: u64 = 64;
const INNER: u64 = 4096;

/// The outer loop and the inner loop both update `cells`, so the inner split
/// runs inside an outer leaf and must combine into that leaf's private range.
const SHARED_CELLS: &str = r#"fn shared_cells() -> made: Box<Array<u64>> pure {
  doc "Both counted loops update the same cells; the inner updates reach the enclosing leaf's private range.";
  let cells = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  for (batch in 0_u64..32_u64) {
    for (offset in 0_u64..4096_u64) {
      let base = batch *wrap 4096_u64;
      let item = base +wrap offset;
      let bucket = item % 5_u64;
      let scaled = item *wrap 11400714819323198485_u64;
      let amount = scaled +wrap 1_u64;
      set cells.inner[bucket] = cells.inner[bucket] +wrap amount;
    }
  }
  return move cells;
}
"#;

/// Each outer iteration owns a row; only the inner loop updates it by index.
const OWNED_ROWS: &str = r#"fn owned_rows() -> result: u64 pure {
  doc "Every outer iteration owns a four-cell row that its inner loop updates by index; the outer loop folds the rows into a scalar.";
  let total = 0_u64;
  for (batch in 0_u64..64_u64) {
    let row = array_filled::<u64, 4>(value: 0_u64);
    for (offset in 0_u64..4096_u64) {
      let bucket = offset % 4_u64;
      let amount = batch +wrap offset;
      set row[bucket] = row[bucket] +wrap amount;
    }
    let first = row[0_u64];
    let second = row[1_u64] *wrap 3_u64;
    let third = row[2_u64] *wrap 5_u64;
    let fourth = row[3_u64] *wrap 7_u64;
    let low = first +wrap second;
    let high = third +wrap fourth;
    let combined = low +wrap high;
    set total = total +wrap combined;
  }
  return total;
}
"#;

fn shared_cells_expectation() -> [u64; CELLS] {
    let mut cells = [5_u64; CELLS];
    for batch in 0..OUTER_SHARED {
        for offset in 0..INNER {
            let item = batch * INNER + offset;
            let amount = item
                .wrapping_mul(11_400_714_819_323_198_485)
                .wrapping_add(1);
            let bucket = (item % TOUCHED) as usize;
            cells[bucket] = cells[bucket].wrapping_add(amount);
        }
    }
    cells
}

fn owned_rows_expectation() -> u64 {
    let mut total = 0_u64;
    for batch in 0..OUTER_OWNED {
        let mut row = [0_u64; 4];
        for offset in 0..INNER {
            row[(offset % 4) as usize] += batch + offset;
        }
        for (weight, cell) in [1_u64, 3, 5, 7].into_iter().zip(row) {
            total = total.wrapping_add(cell.wrapping_mul(weight));
        }
    }
    total
}

fn nested_source() -> String {
    let mut source = format!("{SHARED_CELLS}\n{OWNED_ROWS}\n");
    source.push_str("fn main() -> status: std::process::ExitStatus pure {\n  let res_shared = shared_cells();\n  let len_shared = res_shared.inner.len;\n  if len_shared != 8_u64 {\n    return std::process::exit_status(code: 1_u8);\n  }\n");
    for (cell, value) in shared_cells_expectation().into_iter().enumerate() {
        source.push_str(&format!(
            "  if res_shared.inner[{cell}_u64] != {value}_u64 {{\n    return std::process::exit_status(code: {}_u8);\n  }}\n",
            10 + cell
        ));
    }
    source.push_str(&format!(
        "  let rows = owned_rows();\n  if rows != {}_u64 {{\n    return std::process::exit_status(code: 2_u8);\n  }}\n  return std::process::exit_status(code: 0_u8);\n}}\n",
        owned_rows_expectation()
    ));
    source
}

/// The chunk definitions the splitter of `function` calls, numbered by their
/// preorder among the function's helpers.
fn chunk_bodies<'module>(module: &'module str, function: &str) -> Vec<&'module str> {
    let prefix = format!("@wf__par_chunk_{function}.");
    let mut bodies = Vec::new();
    let mut offset = 0;
    for line in module.split_inclusive('\n') {
        if line.starts_with("define ")
            && let Some((_, tail)) = line.split_once(&prefix)
            && let Some((number, _)) = tail.split_once('(')
            && number.parse::<u32>().is_ok()
        {
            let end = module[offset..]
                .find("\n}\n")
                .map_or(module.len(), |length| offset + length + 2);
            bodies.push(&module[offset..end]);
        }
        offset += line.len();
    }
    bodies
}

fn enters_a_splitter(body: &str) -> bool {
    body.matches("@wf__par_split_").count() > body.matches("@wf__par_split_budget").count()
}

#[test]
fn indexed_reductions_split_inside_a_split_and_release_every_nested_private_range() {
    let source = nested_source();
    let module = emit_with_overlap(source.as_bytes());
    for (function, outer_allocates_in_caller) in [("shared_cells", true), ("owned_rows", false)] {
        let chunks = chunk_bodies(&module, function);
        assert_eq!(
            chunks.len(),
            2,
            "{function}: outer and inner chunk\n{module}"
        );
        let outer: Vec<_> = chunks
            .iter()
            .filter(|chunk| enters_a_splitter(chunk))
            .collect();
        let [outer] = outer.as_slice() else {
            panic!("{function}: exactly the outer chunk enters the inner splitter\n{module}");
        };
        assert!(
            outer.contains(".allocation = call ptr @wf__heap_take")
                && outer.contains(".combine.head:")
                && outer.contains("call void @wf__heap_give(ptr %indexed."),
            "{function}: the inner split must own its private ranges inside the outer leaf:\n{outer}"
        );
        let inner: Vec<_> = chunks
            .iter()
            .filter(|chunk| !enters_a_splitter(chunk))
            .collect();
        assert!(
            inner
                .iter()
                .all(|chunk| !chunk.contains(".allocation = call ptr @wf__heap_take")),
            "{function}: a leaf never allocates for itself"
        );
        assert_eq!(
            super::emitted_body(&module, function)
                .contains(".allocation = call ptr @wf__heap_take"),
            outer_allocates_in_caller,
            "{function}"
        );
    }
    let directory = test_directory();
    let executable = observed_executable(&source, &["shared_cells", "owned_rows"], &directory);
    // Each program has four outer leaves under a budget of two. Every outer
    // iteration runs its own inner split of four leaves with one private
    // allocation; the shared-cells program adds the outer split's allocation.
    // The observer fails the run unless frees equal allocations.
    let report = run_observed(&executable, false);
    let allocations = (1 + OUTER_SHARED) + OUTER_OWNED;
    let leaves = (4 + 4 * OUTER_SHARED) + (4 + 4 * OUTER_OWNED);
    let expected = format!("indexed allocations={allocations} leaves={leaves}\n");
    assert!(report.contains(&expected), "{expected}{report}");
    let expected = format!(
        "indexed loops={},{},0,0,0,0,0,0\n",
        4 + 4 * OUTER_SHARED,
        4 + 4 * OUTER_OWNED
    );
    assert!(report.contains(&expected), "{expected}{report}");
    // No allowance: no private range, one chunk call per splitter call, and
    // the same exact answers.
    let report = run_observed(&executable, true);
    let expected = format!(
        "indexed allocations=0 leaves={}\n",
        (1 + OUTER_SHARED) + (1 + OUTER_OWNED)
    );
    assert!(report.contains(&expected), "{expected}{report}");
    std::fs::remove_dir_all(directory).expect("remove nested artifacts");
}

/// Each outer iteration accumulates into one element of its own of an array
/// that outlives them all.
#[test]
fn iterations_that_own_their_elements_split_with_their_inner_loops() {
    let mut source = String::from(
        r#"fn disjoint_rows() -> made: Box<Array<u64>> pure {
  let cells = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  for (batch in 0_u64..8_u64) {
    for (offset in 0_u64..4096_u64) {
      let scaled = offset *wrap 11400714819323198485_u64;
      let amount = scaled +wrap batch;
      set cells.inner[batch] = cells.inner[batch] +wrap amount;
    }
  }
  return move cells;
}

fn main() -> status: std::process::ExitStatus pure {
  let made = disjoint_rows();
  if made.inner.len != 8_u64 {
    return std::process::exit_status(code: 1_u8);
  }
"#,
    );
    for batch in 0..CELLS as u64 {
        let expected = (0..INNER).fold(5_u64, |cell, offset| {
            cell.wrapping_add(offset.wrapping_mul(11_400_714_819_323_198_485))
                .wrapping_add(batch)
        });
        source.push_str(&format!(
            "  if made.inner[{batch}_u64] != {expected}_u64 {{\n    return std::process::exit_status(code: {}_u8);\n  }}\n",
            10 + batch
        ));
    }
    source.push_str("  return std::process::exit_status(code: 0_u8);\n}\n");
    let module = emit_with_overlap(source.as_bytes());
    let chunks = chunk_bodies(&module, "disjoint_rows");
    assert_eq!(chunks.len(), 2, "outer and inner chunk\n{module}");
    let outer = chunks
        .iter()
        .filter(|chunk| enters_a_splitter(chunk))
        .collect::<Vec<_>>();
    let [outer] = outer.as_slice() else {
        panic!("exactly the outer chunk enters the inner splitter\n{module}");
    };
    assert!(outer.contains(".allocation = call ptr @wf__heap_take"));
    assert!(
        !super::emitted_body(&module, "disjoint_rows")
            .contains(".allocation = call ptr @wf__heap_take"),
        "the outer split needs no private range"
    );
    let directory = test_directory();
    let executable = observed_executable(&source, &["disjoint_rows"], &directory);
    let report = run_observed(&executable, false);
    assert!(
        report.contains("indexed allocations=8 leaves=36\n"),
        "{report}"
    );
    std::fs::remove_dir_all(directory).expect("remove nested artifacts");
}

const EXTENDED_FORMS: &str = r#"fn measured(extent: u64) -> made: Box<Array<u64>> pure {
  doc "Read the unchanged descriptor inside every colliding update; the caller supplies the extent, so the guard on it is a run-time test.";
  let cells = box_array_filled::<u64>(count: extent, value: 5_u64);
  for (i in 0_u64..262144_u64) {
    let bucket = i % 5_u64;
    if bucket < cells.inner.len {
      set cells.inner[bucket] = cells.inner[bucket] +wrap 1_u64;
    }
  }
  return move cells;
}

fn temporaries() -> made: Box<Array<u64>> pure {
  doc "A commuted one-step update crosses unrelated work before its store.";
  let cells = box_array_filled::<u64>(count: 8_u64, value: 5_u64);
  for (i in 0_u64..262144_u64) {
    let bucket = i % 5_u64;
    let updated = 2_u64 +wrap cells.inner[bucket];
    let unrelated = i +wrap 3_u64;
    set cells.inner[bucket] = updated;
  }
  return move cells;
}

fn indexed_saturation() -> made: Box<Array<u32>> pure {
  doc "Each quarter sums to 1310720000; only combining quarters saturates.";
  let cells = box_array_filled::<u32>(count: 2_u64, value: 7_u32);
  for (i in 0_u64..262144_u64) {
    set cells.inner[0_u64] = cells.inner[0_u64] +sat 20000_u32;
  }
  return move cells;
}

fn scalar_saturation() -> result: u32 pure {
  doc "The same cross-leaf clamp applies to a scalar accumulator.";
  let total = 7_u32;
  for (i in 0_u64..262144_u64) {
    set total = 20000_u32 +sat total;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  doc "Check literal counts, untouched cells, and the mathematical clamped sum.";
  let measured_cells = measured(extent: 8_u64);
  let temporary_cells = temporaries();
  let saturated_cells = indexed_saturation();
  let saturated_scalar = scalar_saturation();
  let measured_len = measured_cells.inner.len;
  let temporary_len = temporary_cells.inner.len;
  let saturated_len = saturated_cells.inner.len;
  if measured_len != 8_u64 {
    return std::process::exit_status(code: 6_u8);
  }
  if temporary_len != 8_u64 {
    return std::process::exit_status(code: 7_u8);
  }
  if saturated_len != 2_u64 {
    return std::process::exit_status(code: 8_u8);
  }
  for (cell in 0_u64..8_u64) {
    let expected_measure = 5_u64;
    let expected_temporary = 5_u64;
    if cell < 4_u64 {
      set expected_measure = 52434_u64;
      set expected_temporary = 104863_u64;
    } else if cell == 4_u64 {
      set expected_measure = 52433_u64;
      set expected_temporary = 104861_u64;
    }
    if measured_cells.inner[cell] != expected_measure {
      return std::process::exit_status(code: 1_u8);
    }
    if temporary_cells.inner[cell] != expected_temporary {
      return std::process::exit_status(code: 2_u8);
    }
  }
  if saturated_cells.inner[0_u64] != 4294967295_u32 {
    return std::process::exit_status(code: 3_u8);
  }
  if saturated_cells.inner[1_u64] != 7_u32 {
    return std::process::exit_status(code: 4_u8);
  }
  if saturated_scalar != 4294967295_u32 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn extended_forms_lower_to_private_ranges_and_unsigned_saturating_combines() {
    let module = emit_with_overlap(EXTENDED_FORMS.as_bytes());
    for name in ["measured", "temporaries", "indexed_saturation"] {
        let body = super::emitted_body(&module, name);
        for expected in [
            ".allocation = call ptr @wf__heap_take",
            ".fill.head:",
            ".combine.head:",
            "call void @wf__heap_give(ptr %indexed.",
        ] {
            assert!(
                body.contains(expected),
                "{name}: missing {expected}:\n{body}"
            );
        }
    }
    let indexed = super::emitted_body(&module, "indexed_saturation");
    assert!(indexed.contains("store i32 0, ptr %indexed."), "{indexed}");
    assert!(
        indexed.contains("= call i32 @llvm.uadd.sat.i32(i32 %indexed."),
        "{indexed}"
    );
    assert!(!emit(EXTENDED_FORMS.as_bytes()).contains("%indexed."));
}

#[test]
fn extended_forms_execute_forced_splits_against_literal_oracles() {
    let directory = test_directory();
    let executable = observed_executable(
        EXTENDED_FORMS,
        &[
            "measured",
            "temporaries",
            "indexed_saturation",
            "scalar_saturation",
        ],
        &directory,
    );
    let report = run_observed(&executable, false);
    // Budget 2 gives 2^2 leaves per 262144-iteration loop: 4 * 4 = 16; only three use indexed slabs.
    assert!(
        report.contains("indexed allocations=3 leaves=16\n"),
        "{report}"
    );
    assert!(
        report.contains("indexed loops=4,4,4,4,0,0,0,0\n"),
        "{report}"
    );
    let report = run_observed(&executable, true);
    // Budget 0 gives 4 * 1 = 4 leaves and no slabs; the 8-iteration verification loop has returns and never splits.
    assert!(
        report.contains("indexed allocations=0 leaves=4\n"),
        "{report}"
    );
    assert!(
        report.contains("indexed loops=1,1,1,1,0,0,0,0\n"),
        "{report}"
    );
    std::fs::remove_dir_all(directory).expect("remove extended-form artifacts");
}

/// The LLVM verifier of the resolved toolchain's clang accepts `module`. The
/// CI host's clang already rejects a non-dominating use when it links the
/// executable these tests build, so this adds no failure there; it names the
/// violation and does not depend on a clang's default of running the verifier.
/// It costs one `clang -S` run per module and no extra program build.
fn assert_llvm_verifies(module: &str, directory: &Path, name: &str) {
    let output = verify_llvm(directory, name, module).expect("run clang's LLVM verifier");
    assert!(
        output.status.success(),
        "{name} is not well-formed LLVM:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The helper above must be able to fail: the parser accepts this module, and
/// only the verifier finds that `%x` is used where its definition does not
/// dominate the use.
#[test]
fn llvm_verifier_helper_rejects_a_value_that_does_not_dominate_its_use() {
    let directory = test_directory();
    let module = "define i64 @f(i1 %c) {\nentry:\n  br i1 %c, label %a, label %b\n\
                  a:\n  %x = add i64 1, 2\n  br label %b\n\
                  b:\n  %y = add i64 %x, 1\n  ret i64 %y\n}\n";
    let output = verify_llvm(&directory, "dominance", module).expect("run clang's LLVM verifier");
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && diagnostic.contains("dominate"),
        "the verifier must reject the use of %x: {diagnostic}"
    );
    std::fs::remove_dir_all(directory).expect("remove verifier artifacts");
}

const MARKS_FIELDS: &str =
    include_str!("../../../../tests/programs/parallel/indexed_marks_fields.wf");

#[test]
fn indexed_marks_and_fields_execute_private_dense_slabs_and_nested_joins() {
    let module = emit_with_overlap(MARKS_FIELDS.as_bytes());
    for function in ["marks_one", "marks_zero", "marks_bool"] {
        let body = super::emitted_body(&module, function);
        assert!(body.contains("store i1 0, ptr %indexed."), "{body}");
        assert!(body.contains(".merged = or i1"), "{body}");
        assert!(body.contains(".is_private = or i1"), "{body}");
    }
    let fields = super::emitted_body(&module, "field_values");
    assert_eq!(
        fields
            .matches(".allocation = call ptr @wf__heap_take")
            .count(),
        2
    );
    assert!(fields.contains(".field = select i1"), "{fields}");
    assert!(fields.contains(".stride = select i1"), "{fields}");
    assert!(!emit(MARKS_FIELDS.as_bytes()).contains("%indexed."));
    let directory = test_directory();
    assert_llvm_verifies(&module, &directory, "marks_fields");
    let names = [
        "marks_one",
        "marks_zero",
        "marks_bool",
        "field_values",
        "nested_families",
    ];
    let executable = build_linked_executable(
        &observed_with(&module, &names),
        Some(OBSERVER),
        &[],
        &directory,
    );
    let report = run_observed(&executable, false);
    assert!(
        report.contains("indexed allocations=22 leaves=36\n"),
        "{report}"
    );
    assert!(
        report.contains("indexed loops=4,4,4,4,20,0,0,0\n"),
        "{report}"
    );
    let report = run_observed(&executable, true);
    assert!(
        report.contains("indexed allocations=0 leaves=9\n"),
        "{report}"
    );
    assert!(
        report.contains("indexed loops=1,1,1,1,5,0,0,0\n"),
        "{report}"
    );
    // `main` runs `marks_one` first and it splits over two mark roots, so
    // private allocations 1 and 2 of this executable are their two masks; each
    // failure must release every mask already taken before the program ends.
    for fail in ["1", "2"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", "4")
            .env("WF_TEST_FAIL", fail)
            .bounded_output()
            .expect("run mark mask acquisition failure");
        assert_eq!(
            output.status.code(),
            Some(90),
            "mask allocation {fail}: {output:?}"
        );
    }
    std::fs::remove_dir_all(directory).expect("remove mark/field native artifacts");
}

#[test]
fn indexed_field_family_acquisition_failure_releases_earlier_sibling_slabs() {
    let source = include_bytes!(
        "../../../../tests/conformance/cases/par2-pos-indexed-fields-test-undecided.wf"
    );
    let module = emit_with_overlap(source);
    let directory = test_directory();
    assert_llvm_verifies(&module, &directory, "indexed_fields");
    let executable = build_linked_executable(
        &observed_with(&module, &["reduce"]),
        Some(OBSERVER),
        &[],
        &directory,
    );
    for fail in ["1", "2"] {
        let output = Command::new(&executable)
            .env("WF_WORKERS", "4")
            .env("WF_TEST_FAIL", fail)
            .bounded_output()
            .expect("run field slab acquisition failure");
        assert_eq!(
            output.status.code(),
            Some(90),
            "allocation {fail}: {output:?}"
        );
    }
    std::fs::remove_dir_all(directory).expect("remove field acquisition artifacts");
}
