//! The resource-exhaustion floor: what an execution does when it runs out.
//!
//! Running out of stack or heap needs no source defect at all and, before this
//! floor, produced zero bytes and a bare host signal. These cases pin the
//! deliberately deferred resource-availability behavior without turning it
//! into a source proof obligation.
//!
//! Two separate obligations live here and must not be confused:
//!
//! - *containment* — a frame larger than the guard region walks its pages on
//!   the way down, so it cannot step over the guard into whatever is mapped
//!   below. This is a safety property, not a reporting one: without it an
//!   accepted program can silently overwrite a neighbouring thread's live
//!   stack. [`every_generated_definition_carries_the_stack_probe`] is its
//!   case.
//! - *reporting* — exhaustion ends the process by a defined abort that first
//!   writes one fixed record naming only the resource class. The record
//!   carries no `rule_id`, no function, and no node path.
//!
//! Compiler-generated probes, allocation edges and cleanup stay here. Pure C
//! floor setup, signal classification, stack provisioning and record-latch
//! observations live in `floor_probe.c`, under the common native test target.
//! Record bytes are a runtime implementation contract; SCOPE-3 keeps resource
//! availability outside the source outcome model.
//!
//! Allocation is total in the source language [STOR-8]; heap exhaustion ends
//! the process inside the trusted base. The tests below cover the resource
//! record and abort edges for scalar, array, Slots and Ring cells, cleanup of
//! initialized elements before their backing allocation, probe attachment to
//! every emitted definition, native containment on a guarded stack, two
//! lanes of one `--par` module refused an allocation at the same moment, and
//! an `exit_now` that finds a record already begun.

use super::BoundedOutput;
use std::process::Command;

use super::{build_linked_executable, compile, test_directory};

/// A program that reaches several kinds of generated definition at once: a
/// heap box and its compiler-generated drop glue, a recursive walk, a system
/// transfer, and the entry itself.
const MIXED_DEFINITIONS: &[u8] = br#"enum Chain {
  End();
  More(tail: Box<Chain>);
}

fn depth(chain: &Box<Chain>) -> result: u64 reads(chain) {
  match chain^.inner {
    End() => {
      return 0_u64;
    }
    More(tail: below_chain) => {
      let below = depth(chain: below_chain);
      return below +wrap 1_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let end = Chain::End();
  let bottom = box_new::<Chain>(value: move end);
  let one = Chain::More(tail: move bottom);
  let boxed = box_new::<Chain>(value: move one);
  let measured = depth(chain: &boxed);
  if measured == 1_u64 {
  } else {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

fn mixed_module(parallel: bool) -> String {
    use std::sync::OnceLock;
    static PLAIN: OnceLock<String> = OnceLock::new();
    static PARALLEL: OnceLock<String> = OnceLock::new();
    let cell = if parallel { &PARALLEL } else { &PLAIN };
    cell.get_or_init(|| {
        if parallel {
            super::emit_with_overlap(MIXED_DEFINITIONS)
        } else {
            compile(MIXED_DEFINITIONS)
        }
    })
    .clone()
}

fn heap_module() -> String {
    static MODULE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    MODULE.get_or_init(|| compile(ALL_HEAP_FORMS)).clone()
}

fn boxed_module() -> String {
    static MODULE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    MODULE
        .get_or_init(|| compile(&boxed_spine_source(4)))
        .clone()
}

fn buffer_module() -> String {
    static MODULE: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    MODULE
        .get_or_init(|| compile(&buffer_chain_source(4)))
        .clone()
}

/// Every definition the module emits carries the probe attribute, and the
/// group it names matches the resolved consumer's measured capability.
///
/// The count equality is the point of the case. Containment is a completeness
/// property — one unprobed large frame is enough to jump the guard region into
/// a neighbouring thread's live stack — so a case that merely found *some*
/// probed definition would pass against a module that left the drop glue, a
/// clone, or a thunk unprobed. Counting both sides is what makes "every
/// generated function" checkable rather than asserted.
#[test]
fn every_generated_definition_carries_the_stack_probe() {
    assert_stack_probes(&mixed_module(false));
    assert_stack_probes(&mixed_module(true));
}

/// Every definition names group #0, and the group carries exactly the probing
/// method, LLVM's inline hint and `uwtable`.
///
/// Called also by retained loop and pair fixtures, which actually emit chunks,
/// thunks and sequential clones in addition to the mixed fixture's drop glue.
pub(super) fn assert_stack_probes(module: &str) {
    let definitions = module
        .lines()
        .filter(|line| line.starts_with("define "))
        .count();
    assert!(
        definitions > 1,
        "the fixture must reach more than one definition:\n{module}"
    );
    let probed = module
        .lines()
        .filter(|line| line.starts_with("define ") && line.ends_with(" #0 align 64 {"))
        .count();
    assert_eq!(
        probed,
        definitions,
        "every generated definition must carry the probe group; \
             {} of {definitions} did not:\n{module}",
        definitions - probed
    );
    assert_eq!(
        module.matches("attributes #0 = { ").count(),
        1,
        "the module declares its one attribute group once:\n{module}"
    );
    let target = crate::target::TargetLayout::host().expect("the native host is supported");
    let attributes =
        target.stack_probe_attributes(crate::toolchain::facts().darwin_stack_probe_helper);
    assert!(
        module.contains(&format!(
            "attributes #0 = {{ {attributes} inlinehint uwtable }}"
        )),
        "the group must carry the resolved consumer's probing method and the inline hint:\n{module}"
    );
}

/// Compare the small function's actual assembly with and without its probe
/// attribute. This observes target code, including inline Linux probes; a
/// whole-executable symbol-name search could not establish ordinary cost.
#[test]
fn an_ordinary_frame_has_the_same_machine_body_without_probe_instrumentation() {
    let directory = test_directory();
    let module = mixed_module(false);
    let (_, probed) = super::stack_ledger::machine_report(&module, &directory);
    let (_, ablated) =
        super::stack_ledger::machine_report(&ablate_probe(&module, "@wf_depth("), &directory);
    let body = |assembly: &str| {
        let label = if cfg!(target_os = "macos") {
            "_wf_depth:"
        } else {
            "wf_depth:"
        };
        let start = assembly
            .find(label)
            .expect("the small function survives native codegen");
        let tail = &assembly[start..];
        let end = tail
            .find(".cfi_endproc")
            .expect("the machine function ends its unwind region");
        tail[..end].to_owned()
    };
    assert_eq!(
        body(&probed),
        body(&ablated),
        "a small frame must pay no added probe instructions"
    );
    std::fs::remove_dir_all(directory).expect("remove assembly comparison");
}

/// A recursion whose depth is a parameter, in a shape the host optimizer
/// cannot turn back into a loop.
///
/// The recursive result is consumed by an addition after a second call
/// returns, so there is no tail call to eliminate and each level really takes
/// a frame. `spine`'s two callees are also an eligible overlap pair, which is
/// what lets the `--par` build carry the deep half onto a lane.
pub(super) use crate::native_test_support::spine_source;

/// The record is the resource class and nothing else.
///
/// Exhaustion is external to source proof: no operation in the program has
/// "runs out of stack" in its meaning, and the same source on the same input
/// succeeds or fails depending on the environment. The record therefore names
/// only the unavailable resource.
pub(super) fn assert_resource_record(stderr: &[u8], resource: &str) {
    let text = String::from_utf8_lossy(stderr);
    assert_eq!(
        text,
        format!("{{\"resource\":\"{resource}\"}}\n"),
        "an exhausted execution writes exactly its resource record"
    );
}

/// The signal that ended a process, or `None` if it exited normally.
fn signal_of(output: &std::process::Output) -> Option<i32> {
    std::os::unix::process::ExitStatusExt::signal(&output.status)
}

#[cfg(not(target_os = "macos"))]
const fn libc_sigsegv() -> i32 {
    11
}

const fn libc_sigabrt() -> i32 {
    6
}

/// A `--par` module that can write a heap-resource record.
///
/// Handing a call out makes concurrent allocation refusal possible, so this
/// module must use the shared first-record latch.
///
/// The count is a literal the host cannot satisfy but can represent, so the
/// allocator is asked and refuses, and the module really carries the
/// construction whose heap exhaustion the trusted base reports. Nothing in the source names that outcome: [STOR-8] hands back no
/// payload and the program holds no failure arm.
const HEAP_RECORD_LANE: &[u8] = br#"fn leafwork(v: u64) -> result: u64 pure {
  return v *wrap 3_u64;
}

fn build(n: u64) -> result: u64 pure {
  let b = box_array_filled::<u8>(count: 4000000000000000000_u64, value: 7_u8);
  let e = b.inner.len;
  return 0_u64 +wrap n;
}

fn both(n: u64) -> result: u64 pure {
  let a = build(n: n);
  let c = leafwork(v: n);
  return a +wrap c;
}

fn main() -> status: std::process::ExitStatus pure {
  let r = both(n: 5_u64);
  let ok = r > 0_u64;
  if ok {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;

#[test]
fn a_module_that_writes_a_resource_record_and_hands_a_call_out_is_latched() {
    let module = super::emit_with_overlap(HEAP_RECORD_LANE);
    assert!(
        module.contains("@wf__par_thunk_"),
        "the fixture must hand a call out, or the latch is not the question: \
         {module}"
    );
    assert!(module.contains("@.wf_resource_record.latch"));
    // KEPT AS WRITTEN for the lowering port: whether a v0.60 construction
    // still emits an inline null test that calls `@wf_resource_abort()`, or
    // whether the trusted base's own allocator terminates and the generated
    // module carries no refusal edge at all, is the lowering port's decision
    // under [STOR-8]. Re-derive this symbol and the latch symbol from it.
    assert!(
        module.contains("call void @wf_resource_abort()"),
        "the fixture must reach a resource record: {module}"
    );
    assert!(
        module.contains("%latch = call ptr @wf__floor_record_latch()"),
        "a module that writes a record on more than one thread must take the \
         shared latch: {module}"
    );
}

/// One program reaching every allocation form the emitter lowers: a filled
/// array, an empty window, a heap box, and a ring.
///
/// The counts are small constants so the fixture stays about the allocator's
/// refusal edges; a size the target cannot allocate at all is the subject of
/// `an_allocation_size_the_target_cannot_serve_is_heap_exhaustion_before_the_allocator`.
///
/// The arena node this image carried in v0.59 is gone with regions and arenas
/// [OWN-3, OWN-4, OWN-10, FORM-8, STOR-4]; the fourth form is now
/// `box_ring_new`, the fourth [OP-13] cell construction. Each form contributes
/// one observed measure [OP-15] so the successful run still proves it ran:
/// 7 + 4 + 4 + 3 = 18, the same exit code v0.59's image produced.
const ALL_HEAP_FORMS: &[u8] = br#"fn shapes(n: u64) -> result: u64 pure {
  let packed = box_array_filled::<u64>(count: 4_u64, value: 5_u64);
  let vacant = box_slots_new::<u32>(capacity: 4_u64);
  let cycle = box_ring_new::<u32>(capacity: 3_u64);
  let boxed = box_new::<u64>(value: 7_u64);
  let observed_state = boxed.inner;
  let packed_len = packed.inner.len;
  let vacant_cap = vacant.inner.cap;
  let cycle_cap = cycle.inner.cap;
  let total = observed_state +wrap packed_len;
  set total = total +wrap vacant_cap;
  set total = total +wrap cycle_cap;
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  let total = shapes(n: 4_u64);
  match cvt.checked::<u64, u8>(total) {
    Ok(value: byte) => {
      return std::process::exit_status(code: byte);
    }
    Err(error: wide) => {
      return std::process::exit_status(code: 9_u8);
    }
  }
}
"#;

/// Generated allocation calls alone are interposed; runtime startup allocation
/// remains real. One small four-form image covers success and every refusal.
///
/// The subject survives [STOR-8] unchanged: the program holds no failure arm
/// and receives no payload, and an exhausted heap ends the process from the
/// trusted base with the one record naming the resource class.
///
/// One [OP-13] cell construction is one interposed allocation, for every one
/// of the four forms. [TYPE-9] fixes it in the language: a `Box`'s one field
/// `inner` is its content, "stored in exactly one heap object the `Box` value
/// owns [TYPE-12]", and [TYPE-12] repeats that a `Box<T>` is "one
/// compiler-derived allocation released by one compiler-derived free at owner
/// scope exit [STOR-3]" while a runtime-capacity shape "exists only as `Box`
/// content [TYPE-9] and is heap-owned with that `Box`" -- one owner, one
/// object, not a cell beside a block. The implementation choice under that
/// rule is the pending amendment compiler/storage-representation: "A boxed
/// runtime-capacity shape is thin: `Box<Slots<T>>`, `Box<Ring<T>>` and
/// `Box<Array<T>>` are each one pointer to one block laid out `[len | cap |
/// elements]`". The four-form image is therefore four interposed allocations
/// and four frees, and the observer limit, the refusal range and both
/// identity lists below say exactly that. It is the same count
/// `a_runtime_capacity_window_crosses_functions_updates_and_frees_once` reads
/// as one `@wf__heap_give` per boxed `Array`.
#[test]
fn each_generated_allocation_form_reaches_its_refusal_record() {
    let directory = test_directory();
    let observed = heap_module()
        .replace("@wf__heap_take(", "@wf_test_allocate(")
        .replace("@wf__heap_give(", "@wf_test_release(");
    let host = format!(
        "{}\n__attribute__((constructor)) static void unbuffer(void) {{ setvbuf(stdout, NULL, _IONBF, 0); }}\n",
        super::owned_places::allocation_observer_by_process(4)
    );
    let executable = build_linked_executable(&observed, Some(&host), &[], &directory);
    for refused in 0..=4 {
        let output = Command::new(&executable)
            .env("WF_TEST_REFUSE_ALLOCATION", refused.to_string())
            .bounded_output()
            .expect("run scoped allocation refusal");
        let trace = std::str::from_utf8(&output.stdout).expect("ASCII allocation trace");
        if refused == 0 {
            assert_eq!(output.status.code(), Some(18), "{output:?}");
            assert!(output.stderr.is_empty());
            assert!(trace.starts_with("A1;A2;A3;A4;"), "{trace}");
            let mut freed = trace
                .split(';')
                .filter_map(|event| event.strip_prefix('F'))
                .collect::<Vec<_>>();
            freed.sort_unstable();
            assert_eq!(freed, ["1", "2", "3", "4"], "{trace}");
        } else {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(
                output.status.signal(),
                Some(libc_sigabrt()),
                "refused={refused}: {output:?}"
            );
            let expected = (1..refused).map(|id| format!("A{id};")).collect::<String>()
                + &format!("X{refused};");
            assert_eq!(trace, expected);
            assert_resource_record(&output.stderr, "heap");
        }
    }
    std::fs::remove_dir_all(directory).expect("remove allocation refusal image");
}

/// Script only the generated record write, leaving host startup and the floor
/// untouched. Both record writers must retry EINTR at the same byte offset,
/// keep positive partial progress, and stop on zero or a different error.
#[test]
fn heap_record_writers_retry_interruption_without_losing_partial_progress() {
    let source = std::str::from_utf8(HEAP_RECORD_LANE)
        .unwrap()
        .replace("4000000000000000000_u64", "4_u64");
    for overlap in [super::OverlapLowering::Off, super::OverlapLowering::On] {
        let directory = test_directory();
        let module = super::emit_lowered(source.as_bytes(), overlap);
        assert_eq!(
            module.contains("%latch = call ptr @wf__floor_record_latch()"),
            overlap == super::OverlapLowering::On,
            "exercise the sequential and latched record writers"
        );
        let observed = module
            .replace("@wf__heap_take(", "@wf_test_allocate(")
            .replace("@wf__heap_give(", "@wf_test_release(")
            .replace("@write(", "@wf_test_record_write(");
        let host = format!(
            "{}\n{}",
            super::owned_places::allocation_observer_by_process(1),
            RECORD_WRITE_OBSERVER
        );
        let executable = build_linked_executable(&observed, Some(&host), &[], &directory);
        for schedule in 0..4 {
            let output = Command::new(&executable)
                .env("WF_TEST_REFUSE_ALLOCATION", "1")
                .env("WF_TEST_WRITE_SCHEDULE", schedule.to_string())
                .current_dir(&directory)
                .bounded_output()
                .expect("run interrupted heap record writer");
            assert_eq!(signal_of(&output), Some(libc_sigabrt()), "{output:?}");
            if schedule < 2 {
                assert_resource_record(&output.stderr, "heap");
                assert_eq!(output.stdout, b"X1;W1;W2;W3;", "{output:?}");
            } else {
                assert_eq!(output.stderr, b"{\"res", "{output:?}");
                assert_eq!(output.stdout, b"X1;W1;W2;", "{output:?}");
            }
        }
        std::fs::remove_dir_all(directory).expect("remove interrupted record image");
    }
}

const RECORD_WRITE_OBSERVER: &str = r#"
#include <errno.h>
#include <unistd.h>

__attribute__((constructor)) static void unbuffer(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
}

ssize_t wf_test_record_write(int fd, const void *bytes, size_t length) {
    static const char record[] = "{\"resource\":\"heap\"}\n";
    static unsigned calls;
    static size_t offset;
    const char *selected = getenv("WF_TEST_WRITE_SCHEDULE");
    if (selected == NULL || selected[0] < '0' || selected[0] > '3'
        || selected[1] != '\0') _Exit(90);
    unsigned schedule = (unsigned)(selected[0] - '0');
    unsigned step = calls++;
    if (step >= (schedule < 2 ? 3u : 2u)) _Exit(91);
    if (fd != 2 || length != sizeof(record) - 1 - offset
        || memcmp(bytes, record + offset, length) != 0) _Exit(92);
    printf("W%u;", calls);
    if ((schedule == 0 && step == 0) || (schedule == 1 && step == 1)) {
        errno = EINTR;
        return -1;
    }
    if (schedule >= 2 && step == 1) {
        errno = schedule == 2 ? EINTR : EIO;
        return schedule == 2 ? 0 : -1;
    }
    size_t count = step < 2 ? 5 : length;
    ssize_t written = write(fd, bytes, count);
    if (written != (ssize_t)count) _Exit(93);
    offset += count;
    /* A positive result remains progress even with stale EINTR. */
    errno = EINTR;
    return written;
}
"#;

/// Two heap-refusal paths on two lanes of one `--par` module.
///
/// `both` hands one `build_*` call to a worker lane and runs the other on its
/// own thread, so one refused allocation can end each thread at its own site
/// at the same moment. The sites differ in their fill value only, so a record
/// cannot name the thread that wrote it.
const RACING_HEAP_RECORD_LANES: &[u8] = br#"fn build_left(n: u64) -> result: u64 pure {
  let b = box_array_filled::<u8>(count: 4_u64, value: 7_u8);
  let e = b.inner.len;
  return e +wrap n;
}

fn build_right(n: u64) -> result: u64 pure {
  let b = box_array_filled::<u8>(count: 4_u64, value: 9_u8);
  let e = b.inner.len;
  return e +wrap n;
}

fn both(n: u64) -> result: u64 pure {
  let a = build_left(n: n);
  let c = build_right(n: n);
  return a +wrap c;
}

fn main() -> status: std::process::ExitStatus pure {
  let r = both(n: 5_u64);
  let ok = r > 0_u64;
  if ok {
    return std::process::exit_status(code: 0_u8);
  }
  return std::process::exit_status(code: 1_u8);
}
"#;

/// The module with the record path's host edges handed to
/// [`RACING_RECORD_OBSERVER`]: every allocation, the record's `write`, and the
/// latch accessor the record writer asks the floor for.
///
/// With `leaky`, the writer's winner test becomes a constant: the same writer
/// with nothing arbitrating between threads, which is what the sequential
/// writer would be on a module that has more than one.
fn observe_racing_records(module: &str, leaky: bool) -> String {
    const ACCESSOR: &str = "call ptr @wf__floor_record_latch()";
    const WINNER: &str = "%won = extractvalue { i32, i1 } %acquired, 1";
    assert!(
        module.contains(ACCESSOR) && module.contains(WINNER),
        "the fixture must carry the latched record writer: {module}"
    );
    let mut observed = module
        .replace("@wf__heap_take(", "@wf_test_allocate(")
        .replace("@wf__heap_give(", "@wf_test_release(")
        .replace("@write(", "@wf_test_record_write(")
        .replace(ACCESSOR, "call ptr @wf_test_record_latch()");
    if leaky {
        observed = observed.replace(WINNER, "%won = icmp eq i32 0, 0");
    }
    observed.push_str("\ndeclare ptr @wf_test_record_latch()\n");
    observed
}

/// One fresh process of the linked fixture, four worker lanes.
fn run_racing_records(executable: &std::path::Path) -> std::process::Output {
    Command::new(executable)
        .env("WF_WORKERS", "4")
        .bounded_output()
        .expect("run racing heap record writers")
}

/// Two failure paths reach the record writer together; one record is written.
///
/// The allocator the observer links refuses every request, and holds each
/// caller until a second thread is inside it too, so the two refusals — one on
/// a worker lane, one on the thread that handed the call out — leave the
/// allocator together and reach the record writer together. The observer's
/// `write` then holds the first record until the other path has asked for the
/// latch and had time to write its own. A latch that arbitrates leaves the
/// other path parked, and the output is one well-formed record. That is a
/// runtime contract and no source outcome, since [SCOPE-3] keeps resource
/// exhaustion outside the source execution model; without the latch, two
/// threads refused at once would put two records on one channel.
///
/// The control runs the same schedule with the writer's winner test replaced
/// by a constant. It must write both records; if it did not, the schedule
/// would not be racing the writers and the first half would prove nothing.
#[test]
fn failure_paths_racing_for_the_record_leave_exactly_one() {
    let module = super::emit_with_overlap(RACING_HEAP_RECORD_LANES);
    assert!(
        module.contains("@wf__par_thunk_"),
        "the fixture must hand a call out, or the paths cannot race: {module}"
    );
    let latched_directory = test_directory();
    let latched = build_linked_executable(
        &observe_racing_records(&module, false),
        Some(RACING_RECORD_OBSERVER),
        &[],
        &latched_directory,
    );
    // The winner may be either lane, so the schedule is run more than once.
    for run in 0..4 {
        let output = run_racing_records(&latched);
        assert_eq!(
            signal_of(&output),
            Some(libc_sigabrt()),
            "run {run}: {output:?}"
        );
        assert_eq!(
            output.stdout, b"R;R;",
            "run {run}: two threads must be inside the refused allocation together: {output:?}"
        );
        assert_resource_record(&output.stderr, "heap");
    }
    std::fs::remove_dir_all(latched_directory).expect("remove latched racing image");

    let leaky_directory = test_directory();
    let leaky = build_linked_executable(
        &observe_racing_records(&module, true),
        Some(RACING_RECORD_OBSERVER),
        &[],
        &leaky_directory,
    );
    let output = run_racing_records(&leaky);
    assert_eq!(signal_of(&output), Some(libc_sigabrt()), "{output:?}");
    assert_eq!(output.stdout, b"R;R;", "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "{\"resource\":\"heap\"}\n".repeat(2),
        "without the latch the same schedule writes a record on each path: {output:?}"
    );
    std::fs::remove_dir_all(leaky_directory).expect("remove unlatched racing image");
}

/// The host side of [`failure_paths_racing_for_the_record_leave_exactly_one`].
///
/// Every wait is on an event, with a long deadline that only a hung run
/// reaches; the one fixed interval (half a second) is the time a path the
/// latch lets through has to start its own write, and only a leaking writer
/// can be caught by it. Markers go straight to standard output so that an
/// abort loses none: `R;` for each thread that left the allocator with the
/// other inside it, `T;` for one that found no second thread.
const RACING_RECORD_OBSERVER: &str = r#"
#define _POSIX_C_SOURCE 200809L
#include <sched.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

/* The heap runtime a module that allocates links against. */
extern const unsigned char wf__empty_window[64];
extern volatile int *wf__floor_record_latch(void);

static atomic_uint allocator_arrivals;
static atomic_uint latch_arrivals;
static atomic_uint writes_started;
static atomic_uint writes_finished;

static uint64_t now_us(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * 1000000u + (uint64_t)now.tv_nsec / 1000u;
}

static void wait_for(atomic_uint *counter, unsigned target, uint64_t microseconds) {
    uint64_t deadline = now_us() + microseconds;
    while (atomic_load(counter) < target && now_us() < deadline) sched_yield();
}

static void note(const char *text) {
    ssize_t ignored = write(1, text, strlen(text));
    (void)ignored;
}

/* Refuse every allocation, once a second thread is also asking. */
void *wf_test_allocate(size_t size) {
    (void)size;
    atomic_fetch_add(&allocator_arrivals, 1);
    wait_for(&allocator_arrivals, 2, 10000000);
    note(atomic_load(&allocator_arrivals) >= 2 ? "R;" : "T;");
    return NULL;
}

/* Nothing is ever allocated, so nothing is ever released. */
void wf_test_release(void *allocation, uint64_t bytes) {
    (void)bytes;
    if (allocation == (const void *)&wf__empty_window) return;
    _Exit(90);
}

/* The record writer asks for the latch exactly once per path. */
volatile int *wf_test_record_latch(void) {
    atomic_fetch_add(&latch_arrivals, 1);
    return wf__floor_record_latch();
}

ssize_t wf_test_record_write(int fd, const void *bytes, size_t length) {
    unsigned started = atomic_fetch_add(&writes_started, 1) + 1;
    if (started == 1) {
        /* Hold the first record until the other path has asked for the latch,
           then give a path the latch lets through time to begin its write. */
        wait_for(&latch_arrivals, 2, 10000000);
        wait_for(&writes_started, 2, 500000);
    }
    ssize_t written = write(fd, bytes, length);
    atomic_fetch_add(&writes_finished, 1);
    /* No path aborts before every write that began has ended, so a record
       that was let through is a record in the output. */
    uint64_t deadline = now_us() + 10000000;
    while (atomic_load(&writes_finished) < atomic_load(&writes_started)
           && now_us() < deadline) sched_yield();
    return written;
}
"#;

/// An entry that ends the execution with `exit_now` and status 1 [WAIT-2].
const EXIT_FROM_ENTRY: &[u8] = br#"alias ExitStatus = std::process::ExitStatus;
alias Inputs = std::process::Inputs;
alias exit_status = std::process::exit_status;

fn main(inputs: Inputs) -> status: ExitStatus pure waits {
  let Inputs(cwd: directory, handles: factory, exit: exit, ..) = move inputs;
  let std::fs::Directory(read: read_directory, write: write_directory) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move write_directory);
  std::fs::close_directory(factory: &factory, directory: move read_directory);
  let one = exit_status(code: 1_u8);
  std::process::exit_now(exit: &exit, status: move one);
  return exit_status(code: 0_u8);
}
"#;

/// An exit never cuts a resource record another thread has begun.
///
/// [`EXIT_WITH_A_RECORD_BEGUN`] takes the floor's record latch before the
/// entry runs, as a record writer does, and ends the process with that record
/// once the exit has asked for the latch and half a second more has passed.
/// An exit that takes the latch finds it held and parks, so the process ends
/// with the record and its abort. An exit that skips the latch, or takes it
/// and ends the process anyway, ends it with status 1 instead, the record
/// unwritten. Resource exhaustion is no source outcome [SCOPE-3]; that one
/// record is written whole is the runtime contract the latch keeps.
#[test]
fn an_exit_leaves_the_process_to_a_record_already_begun() {
    let module = super::emit(EXIT_FROM_ENTRY);
    let directory = test_directory();
    let executable = super::build_linked_executable_with_library_defines(
        &module,
        Some(EXIT_WITH_A_RECORD_BEGUN),
        &[],
        &["wf__floor_record_latch=wf_test_exit_latch".to_owned()],
        &directory,
    );
    let output = Command::new(&executable)
        .bounded_output()
        .expect("run the exit with a record begun");
    assert_eq!(
        signal_of(&output),
        Some(libc_sigabrt()),
        "the record's writer, not the exit, must end the process: {output:?}"
    );
    assert_resource_record(&output.stderr, "stack");
    std::fs::remove_dir_all(directory).expect("remove the exit and record case");
}

/// The host side of [`an_exit_leaves_the_process_to_a_record_already_begun`].
///
/// The ordinary library is compiled with its latch accessor renamed to
/// `wf_test_exit_latch`, so the writer below starts only once the exit has
/// asked for the latch; the half second after that is the time an exit that
/// does not park has to end the process first.
const EXIT_WITH_A_RECORD_BEGUN: &str = r#"
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

extern volatile int *wf__floor_record_latch(void);

static atomic_uint exit_arrivals;

volatile int *wf_test_exit_latch(void) {
    atomic_fetch_add(&exit_arrivals, 1);
    return wf__floor_record_latch();
}

static const char STACK_RECORD[] = "{\"resource\":\"stack\"}\n";

static void *record_writer(void *unused) {
    struct timespec interval = {0, 500000000};
    (void)unused;
    while (atomic_load(&exit_arrivals) == 0) sched_yield();
    nanosleep(&interval, NULL);
    ssize_t ignored = write(2, STACK_RECORD, sizeof(STACK_RECORD) - 1);
    (void)ignored;
    abort();
}

__attribute__((constructor)) static void take_the_record_latch(void) {
    pthread_t writer;
    *wf__floor_record_latch() = 1;
    if (pthread_create(&writer, NULL, record_writer, NULL) != 0) _exit(90);
}
"#;

/// Filled and empty windows whose proved byte ceilings fit the selected target
/// carry no runtime target-domain path. The allocator can still return null,
/// so each operation keeps its ordinary heap-resource edge, which is the
/// trusted base's termination and not a source outcome [STOR-8].
///
/// The subject is [STOR-6]'s separation: a target-qualification failure stops
/// compilation and may not become a runtime guard. That rule is unchanged.
///
/// A construction row is emitted as its own out-of-line body [PRE-1], so the
/// allocation and its refusal edge are in `wf_box_array_filled$instance$N` and
/// `wf_box_slots_new$instance$N` rather than at the call in `shapes`. The
/// emitted block names are `buffer.fill.` for a boxed `Array`'s block and
/// `window.block.` for a `Slots` or `Ring` block.
///
/// The former `*.target.` label probes were vacuous: the emitter has no
/// target-domain label, symbol or record at all, so no module could ever
/// contain one and the assertion could not fail. The falsifiable statement of
/// the same subject is the module's resource-record inventory: [STOR-6] makes
/// a failed qualification "a target-layout failure under [DIAG-1], not a
/// source-language rejection", and [DIAG-2] forbids target lowering to
/// "replace a missing proof with a runtime guard", so the only runtime
/// resource class an accepted module names is the heap [STOR-8]. A second
/// record constant, or a written record naming anything but the heap one,
/// fails an assertion below.
#[test]
fn target_qualified_buffers_keep_only_the_heap_refusal_path() {
    let module = heap_module();
    let records: Vec<&str> = module
        .lines()
        .filter(|line| line.starts_with("@.wf_resource."))
        .collect();
    assert_eq!(
        records.len(),
        1,
        "an accepted module names exactly one runtime resource class: {records:?}"
    );
    assert!(
        records[0].starts_with("@.wf_resource.heap = "),
        "and that class is the heap: {records:?}"
    );
    let written = module
        .lines()
        .filter(|line| {
            line.trim_start()
                .starts_with("call void @wf_resource_record_abort(")
        })
        .collect::<Vec<_>>();
    assert!(
        !written.is_empty(),
        "the fixture must reach a resource record:\n{module}"
    );
    for line in written {
        assert!(
            line.contains("ptr @.wf_resource.heap"),
            "every record written names the heap class: {line}"
        );
    }

    for (row, refusal_label) in [
        ("box_array_filled", "buffer.fill.oom."),
        ("box_slots_new", "window.block.oom."),
    ] {
        let body = super::emitted_prelude_row(&module, row);
        let lines: Vec<&str> = body.lines().collect();
        let refusal = lines
            .iter()
            .position(|line| line.starts_with(refusal_label))
            .expect("the allocator's null result must retain a refusal block");
        // Block ordering, restored: the allocator call is reached first and
        // the refusal block is its null-result successor, never a block the
        // row falls into before it has asked for storage.
        let allocation = lines
            .iter()
            .position(|line| line.contains("call ptr @wf__heap_take"))
            .expect("the row must reach the allocator");
        assert!(
            allocation < refusal,
            "the allocation precedes its refusal block:\n{body}"
        );
        let allocation_path = lines[allocation..refusal].join("\n");
        assert!(
            allocation_path.contains("icmp ne ptr"),
            "the refusal edge is the allocator's own null test:\n{body}"
        );
        assert_eq!(
            lines.get(refusal + 1).copied(),
            Some("  call void @wf_resource_abort()"),
            "{body}"
        );
    }
}

/// Every allocation-refusal edge reaches the resource abort, not a bare one.
///
/// The completeness matters the same way the probe attribute's does: a module
/// that routed three of its four refusal edges and left the fourth calling
/// `@abort` directly would still die silently on exactly the allocation that
/// took the fourth path, and nothing about the program would say which.
///
/// The `arena.new.oom.` edge is retired here with regions and arenas [OWN-3,
/// OWN-4, OWN-10, FORM-8, STOR-4]; the form no longer exists, so it has no
/// successor edge. The fourth form of the image above is `box_ring_new`.
///
/// The emitted label names the storage a construction takes rather than the
/// row that takes it, so the four [OP-13] cell constructions publish three
/// distinct refusal edges over four allocations: `box_new`'s scalar cell takes
/// `box.new.oom.`, the one block of `box_array_filled` takes
/// `buffer.fill.oom.`, and `box_slots_new` and `box_ring_new` share
/// `window.block.oom.`, because a window's block is header-first and one
/// address computation serves both [TYPE-12, WIN-1]. Each construction takes
/// exactly one block: [TYPE-9] stores a `Box`'s content "in exactly one heap
/// object the `Box` value owns".
#[test]
fn every_allocation_refusal_edge_reaches_the_resource_abort() {
    let module = heap_module();
    let lines: Vec<&str> = module.lines().collect();
    for refusal in ["box.new.oom.", "buffer.fill.oom.", "window.block.oom."] {
        let mut found = 0;
        for (index, line) in lines.iter().enumerate() {
            if !line.starts_with(refusal) || !line.ends_with(':') {
                continue;
            }
            found += 1;
            assert_eq!(
                lines.get(index + 1).copied().unwrap_or_default(),
                "  call void @wf_resource_abort()",
                "the {line} edge must reach the resource abort, not a bare one"
            );
        }
        assert!(
            found > 0,
            "the fixture must reach a {refusal} edge:\n{module}"
        );
    }
}

/// One runtime-capacity allocation whose count the process's argument count
/// selects, so one executable reaches each count at run time. `statements`
/// allocate with the count `n`.
fn runtime_count_allocation(statements: &str) -> String {
    format!(
        r#"fn allocate(n: u64) -> result: u64 pure {{
  {statements}
  return 7_u64;
}}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {{
  let std::process::Inputs(args: args, drivers: unused_driver_count, cwd: unused_cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: entry_factory, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: unused_cwd, write: unused_cwd_write) = move unused_cwd_directory;
  std::fs::close_directory_write(factory: &entry_factory, directory: move unused_cwd_write);
  std::fs::close_directory(factory: &entry_factory, directory: move unused_cwd);
  let selector = std::text::args_count(args: &args);
  let n = 1000_u64;
  if selector == 2_u64 {{
    set n = 1001_u64;
  }}
  if selector == 3_u64 {{
    set n = 9223372036854775808_u64;
  }}
  if selector == 4_u64 {{
    set n = 9223372036854775807_u64;
  }}
  let kept = allocate(n: n);
  if kept == 7_u64 {{
    return std::process::exit_status(code: 0_u8);
  }}
  return std::process::exit_status(code: 1_u8);
}}
"#
    )
}

/// [OP-9] an allocation's size is computed with checked arithmetic, and a
/// size the selected target cannot allocate is heap exhaustion [STOR-8]
/// before the allocator is asked.
///
/// The selected target admits exactly `header + 2000` bytes, so each shape's
/// `u16` block holds 1000 elements. The three refused counts separate the
/// three ways a size can be unservable, each caught by one condition of the
/// emitted check alone: 1001 elements exceed the maximum without wrapping,
/// `2^63` elements wrap the product to zero, and `2^63 - 1` elements leave a
/// product the header's addition carries out of `u64`. Each ends with the
/// heap record and no interposed allocation, where a size computed without
/// its check would hand the allocator a wrapped, small byte count, or ask it
/// for more than the target serves. 1000 elements allocate once and run.
///
/// `grow` computes its size at its own emitted site, so it is observed the
/// same way: capacity zero allocates nothing (TYPE-12), `grow` to 1000
/// takes the first block, and a refused count ends before any allocation.
/// A servable count whose allocator refuses ends in the same record without
/// releasing the shared static header.
///
/// `box_segments_filled` [OP-13] sums its lengths before it sizes its block,
/// so its run has two lengths of `n` one-byte elements behind a 32-byte
/// descriptor, and its lengths array is the first allocation: 1000 and 1000
/// fill the maximum, 1001 and 1001 exceed it, two lengths of `2^63` sum past
/// `u64`, which only the sum's own check refuses since the wrapped total is
/// zero, and two of `2^63 - 1` leave a total the descriptor's addition
/// carries.
#[test]
fn an_allocation_size_the_target_cannot_serve_is_heap_exhaustion_before_the_allocator() {
    let host = crate::target::TargetLayout::host().expect("supported test target");
    for (shape, statements, header, served_trace, refused_trace) in [
        (
            "Array",
            "let values = box_array_filled::<u16>(count: n, value: 0_u16);",
            8_u64,
            "A1;F1;",
            "",
        ),
        (
            "Slots",
            "let values = box_slots_new::<u16>(capacity: n);",
            16_u64,
            "A1;F1;",
            "",
        ),
        (
            "Ring",
            "let values = box_ring_new::<u16>(capacity: n);",
            24_u64,
            "A1;F1;",
            "",
        ),
        (
            "grow",
            "let values = box_slots_new::<u16>(capacity: 0_u64);\n  grow(cell: &values, capacity: n);",
            16_u64,
            // TYPE-12: the capacity-zero window now allocates nothing.
            "A1;F1;",
            "",
        ),
        (
            "Segments",
            "let lengths = box_array_filled::<u64>(count: 2_u64, value: n);\n  let values = box_segments_filled::<u8>(lengths: &lengths.inner[0_u64..2_u64], value: 0_u8);",
            32_u64,
            "A1;A2;F2;F1;",
            "A1;",
        ),
    ] {
        let limited = host.with_runtime_allocation_limits_for_test(header + 2_000, 8);
        let source = runtime_count_allocation(statements);
        let module = super::system::with_ir(source.as_bytes(), |program| {
            let mut llvm = crate::backend::emitter::emit_llvm_with_layout(program, limited)
                .expect("the limited target qualifies every layout")
                .into_string();
            llvm.push_str(
                &crate::driver::launcher::render(program, "main")
                    .expect("ordinary test launcher")
                    .render(),
            );
            llvm
        });
        let observed = module
            .replace("@wf__heap_take(", "@wf_test_allocate(")
            .replace("@wf__heap_give(", "@wf_test_release(")
            // The observer recognizes retake of the shared empty header;
            // TYPE-12 makes it A(new) only, with no old allocation to release.
            .replace("@wf__heap_retake(", "@wf_test_reallocate(");
        let observer = format!(
            "{}\n__attribute__((constructor)) static void unbuffer(void) {{ setvbuf(stdout, NULL, _IONBF, 0); }}\n",
            // TYPE-12 removes the initial capacity-zero allocation in grow.
            super::owned_places::allocation_observer_by_process(if shape == "grow" {
                1
            } else {
                2
            })
        );
        let directory = test_directory();
        let executable = build_linked_executable(&observed, Some(&observer), &[], &directory);
        for (extra, served) in [(0, true), (1, false), (2, false), (3, false)] {
            let output = Command::new(&executable)
                .args(std::iter::repeat_n("x", extra))
                .env("WF_TEST_REFUSE_ALLOCATION", "0")
                .bounded_output()
                .expect("run the selected allocation");
            let trace = std::str::from_utf8(&output.stdout).expect("ASCII allocation trace");
            if served {
                assert_eq!(output.status.code(), Some(0), "{shape}: {output:?}");
                assert_eq!(trace, served_trace, "{shape}");
                assert!(output.stderr.is_empty(), "{shape}: {output:?}");
            } else {
                assert_eq!(
                    signal_of(&output),
                    Some(libc_sigabrt()),
                    "{shape} with {extra} arguments: {output:?}"
                );
                assert_eq!(trace, refused_trace, "{shape} with {extra} arguments");
                assert_resource_record(&output.stderr, "heap");
            }
        }
        if shape == "grow" {
            // TYPE-12: capacity zero allocates nothing, so the observer
            // refuses allocation id 1 at grow and never frees the static header.
            let output = Command::new(&executable)
                .env("WF_TEST_REFUSE_ALLOCATION", "1")
                .bounded_output()
                .expect("run the refused growth from the shared header");
            assert_eq!(signal_of(&output), Some(libc_sigabrt()), "{output:?}");
            assert_eq!(output.stdout, b"X1;", "{output:?}");
            assert_resource_record(&output.stderr, "heap");
        }
        std::fs::remove_dir_all(directory).expect("remove allocation size image");
    }
}

/// A recursion whose every activation carries an array far larger than a guard
/// page, handed to a retained reader so the frame cannot be shrunk away. A
/// same-index local store/load can forward its scalar value and erase the
/// array entirely; it does not establish a large physical frame. The
/// controlled harness below enters only its base case; the
/// recursive edge keeps the generated function representative of an ordinary
/// source recursion without making the fault depend on a sequence of frames.
const LARGE_FRAME_SPINE: &[u8] =
    br#"fn read_pad(values: &Array<u64, 7168>, index: u64) -> result: u64 reads(values) contract {
  requires index < 7168_u64;
} {
  return values^[index];
}

fn spine(depth: u64, v: u64, i: u8) -> result: u64 pure {
  let pad = array_filled::<u64, 7168>(value: v);
  let wide = cvt::<u8, u64>(i);
  set pad[wide] = depth;
  let done = depth == 0_u64;
  if done {
    return read_pad(values: &pad, index: wide);
  }
  let below = depth -wrap 1_u64;
  let a = spine(depth: below, v: v, i: i);
  let b = read_pad(values: &pad, index: wide);
  return a +wrap b;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: args, drivers: unused_driver_count, cwd: unused_cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: entry_factory, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: unused_cwd, write: unused_cwd_write) = move unused_cwd_directory;
  std::fs::close_directory_write(factory: &entry_factory, directory: move unused_cwd_write);
  std::fs::close_directory(factory: &entry_factory, directory: move unused_cwd);
  let count = 0_u64;
  set count = std::text::args_count(args: &args);
  match cvt.checked::<u64, u8>(count) {
    Ok(value: idx) => {
      let depth = count *wrap 20000_u64;
      let r = spine(depth: depth, v: 3_u64, i: idx);
      let ok = r > 0_u64;
      if ok {
        return std::process::exit_status(code: 0_u8);
      }
      return std::process::exit_status(code: 1_u8);
    }
    Err(error: e) => {
      return std::process::exit_status(code: 9_u8);
    }
  }
}
"#;

/// Runs the generated large-frame function once on a stack whose surrounding
/// address space belongs to this fixture.
///
/// The stack is smaller than the array payload in one source activation. The
/// reservation beneath it is much larger than that payload and remains
/// `PROT_NONE`, so neither the floor's alternate stack nor another incidental
/// mapping can absorb the first access after an unprobed frame steps over the
/// stack. The thread attaches before making the call, exactly as a runtime lane
/// does, and its signal is classified against these known bounds.
const LARGE_FRAME_BODY: &str = r#"#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <sys/mman.h>

extern int wf__floor_run(int argc, char **argv);
extern void wf__floor_attach_thread(void);
extern uint64_t wf_spine(uint64_t depth, uint64_t value, uint8_t index);

#define PAD_BYTES ((size_t)16 * 1024 * 1024)
#define STACK_BYTES ((size_t)32 * 1024)

static char *reservation;

static void *call_large_frame(void *opaque) {
    (void)opaque;
    wf__floor_attach_thread();
    (void)wf_spine(0, 3, 0);
    return NULL;
}

int wf__main_body(int argc, char **argv) {
    pthread_attr_t attributes;
    pthread_t thread;
    void *returned = NULL;
    (void)argc;
    (void)argv;
    reservation = mmap(NULL, PAD_BYTES + STACK_BYTES, PROT_NONE,
                       MAP_PRIVATE | MAP_ANON, -1, 0);
    if (reservation == MAP_FAILED) {
        return 2;
    }
    if (mprotect(reservation + PAD_BYTES, STACK_BYTES,
                 PROT_READ | PROT_WRITE) != 0) {
        return 3;
    }
    if (pthread_attr_init(&attributes) != 0
        || pthread_attr_setstack(&attributes, reservation + PAD_BYTES,
                                 STACK_BYTES) != 0
        || pthread_create(&thread, &attributes, call_large_frame, NULL) != 0) {
        return 4;
    }
    pthread_attr_destroy(&attributes);
    if (pthread_join(thread, &returned) != 0) {
        return 5;
    }
    return 6;
}

int main(int argc, char **argv) { return wf__floor_run(argc, argv); }
"#;

/// A frame far larger than the guard region is still contained and reported.
///
/// This is the behaviour the probe attribute buys, as distinct from the
/// attribute being present. Both binaries call the same generated function
/// once from the top of the fixture's small stack. Probed, the frame walks its
/// pages and first touches the protected memory within one stride of the low
/// bound, which the floor reports. Ablated, its first access beyond the stack
/// is farther into the fixture's protected reservation, which the floor leaves
/// to the host signal.
///
/// Owning both the stack and the memory beneath it is part of the assertion. A
/// recursive descent on a host-created stack leaves the final pre-fault stack
/// position and neighbouring mappings to target code generation and address
/// placement; either can make an unprobed run fault inside the reporting band
/// even though its large frame did not walk the guard.
#[test]
fn a_frame_larger_than_the_guard_region_is_still_reported() {
    let module = expose_large_frame_spine(&compile(LARGE_FRAME_SPINE));
    let directory = test_directory();
    let (_, probed_assembly) = super::stack_ledger::machine_report(&module, &directory);
    let executable = build_linked_executable(&module, Some(LARGE_FRAME_BODY), &[], &directory);
    let output = Command::new(&executable)
        .bounded_output()
        .expect("run the probed large frame");
    assert_eq!(
        signal_of(&output),
        Some(libc_sigabrt()),
        "a probed frame that exhausts its stack ends in the floor's abort: {:?}",
        output.status,
    );
    assert_resource_record(&output.stderr, "stack");

    let ablated = ablate_large_frame_probe(&module);
    assert_eq!(
        module.matches(" #0 align 64 {").count() - ablated.matches(" #0 align 64 {").count(),
        1,
        "the ablation must remove the group from exactly one definition"
    );
    let elsewhere = test_directory();
    let (_, assembly) = super::stack_ledger::machine_report(&ablated, &elsewhere);
    assert_native_spine_probe_was_ablated(&probed_assembly, &assembly);
    let unprobed = build_linked_executable(&ablated, Some(LARGE_FRAME_BODY), &[], &elsewhere);
    let output = Command::new(&unprobed)
        .bounded_output()
        .expect("run the unprobed large frame");
    assert!(
        output.stderr.is_empty(),
        "an unprobed frame steps over the guard region, so the fault it \
         eventually takes is not this thread running out and must not be \
         reported as one: {:?}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        signal_of(&output),
        Some(protected_page_signal()),
        "an unprobed frame keeps the host's protection-fault signal rather than \
         becoming the floor's abort: {:?}",
        output.status,
    );
    std::fs::remove_dir_all(&directory).expect("remove the test directory");
    std::fs::remove_dir_all(&elsewhere).expect("remove the second test directory");
}

/// Makes the generated function callable by the C fixture and leaves the
/// fixture to supply the program entry. The generated entry remains in the
/// module under an unused name so this changes no part of `wf_spine` itself.
fn expose_large_frame_spine(module: &str) -> String {
    let mut exposed = module
        .replacen("define internal i64 @wf_spine(", "define i64 @wf_spine(", 1)
        .replacen(
            "define i32 @wf__main_body(",
            "define i32 @wf__unused_main_body(",
            1,
        )
        .replacen("define i32 @main(", "define i32 @wf__unused_main(", 1);
    // Keep the ordinary source borrow crossing an opaque call boundary. The
    // reader's body and result stay unchanged; external visibility prevents
    // whole-program argument specialization and noinline preserves its call.
    exposed = exposed
        .lines()
        .map(|line| {
            if line.starts_with("define i64 @wf_read_pad(") {
                line.replace(" #0 align 64 {", " noinline #0 align 64 {")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    exposed.push_str("\ndeclare i32 @wf__main_body(i32, ptr)\n");
    assert_eq!(
        module.matches("define i64 @wf_spine(").count(),
        1,
        "the fixture must expose exactly one generated spine"
    );
    assert_eq!(
        exposed.matches("define i64 @wf_read_pad(").count(),
        1,
        "the fixture retains exactly one source array reader"
    );
    assert_eq!(
        exposed.matches("define i32 @wf__unused_main_body(").count(),
        1,
        "the fixture must rename exactly one generated entry body"
    );
    assert_eq!(
        exposed.matches("define i32 @wf__unused_main(").count(),
        1,
        "the fixture must rename exactly one generated host entry"
    );
    exposed
}

#[cfg(target_os = "macos")]
const fn protected_page_signal() -> i32 {
    10
}

#[cfg(not(target_os = "macos"))]
const fn protected_page_signal() -> i32 {
    libc_sigsegv()
}

/// The same module with probing disabled on the one definition whose `define`
/// line contains `signature`.
///
/// Darwin probes large frames by target default even when `probe-stack` is
/// absent. LLVM's function-local `no-stack-arg-probe` attribute is therefore
/// the negative control: it suppresses that default only for the selected
/// definition and leaves the emitted module and every other definition's
/// production probe untouched.
fn ablate_probe(module: &str, signature: &str) -> String {
    assert!(
        !module.contains("attributes #1 ="),
        "the test-only negative-control attribute needs one fresh group"
    );
    let mut ablated = module
        .lines()
        .map(|line| {
            if line.starts_with("define ") && line.contains(signature) {
                line.strip_suffix(" #0 align 64 {")
                    .map(|head| format!("{head} #1 align 64 {{"))
                    .unwrap_or_else(|| line.to_owned())
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    // The control differs from group 0 only in its probe, so it keeps the
    // inline hint and `uwtable`: without it the unwind directives would
    // differ too.
    ablated.push_str("\nattributes #1 = { \"no-stack-arg-probe\" inlinehint uwtable }\n");
    ablated
}

/// Isolates the large-frame negative control from the probed fill helper.
///
/// At `-O2`, LLVM inlines the compiler-owned `array_filled` body into the
/// spine and propagates that callee's production `probe-stack` attribute back
/// onto the caller. Marking only this negative control's one fill definition
/// `noinline` keeps the same complete frame and fill operation while allowing
/// [`ablate_probe`] to remove the spine's own probe. The positive module and
/// every production definition remain unchanged.
fn ablate_large_frame_probe(module: &str) -> String {
    let mut fills = 0;
    let isolated = module
        .lines()
        .map(|line| {
            if line.starts_with("define void @wf_array_filled$instance$") {
                fills += 1;
                line.strip_suffix(" #0 align 64 {")
                    .map(|head| format!("{head} noinline #0 align 64 {{"))
                    .unwrap_or_else(|| line.to_owned())
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        fills, 1,
        "the large-frame control must have exactly one compiler-owned fill helper"
    );
    ablate_probe(&isolated, "@wf_spine(")
}

/// Confirms the exact positive probe and its absence from the exact negative
/// control before relying on that control's signal.
fn assert_native_spine_probe_was_ablated(probed: &str, ablated: &str) {
    let label = if cfg!(target_os = "macos") {
        "_wf_spine:"
    } else {
        "wf_spine:"
    };
    let probed = native_function_body(probed, label);
    let ablated = native_function_body(ablated, label);
    let has_probe = |body: &str| {
        if cfg!(target_os = "macos") {
            darwin_native_stack_probe(body)
        } else if cfg!(target_arch = "x86_64") {
            body.contains("subq\t$4096, %rsp") && body.contains("movq\t$0, (%rsp)")
        } else if cfg!(target_arch = "aarch64") {
            body.contains("sub\tsp, sp, #1, lsl #12") && body.contains("str\txzr, [sp]")
        } else {
            panic!("the stack floor has no qualified native-probe check on this architecture")
        }
    };
    assert!(
        has_probe(probed),
        "the positive-control spine has no recognized native stack probe:\n{probed}"
    );
    assert!(
        !has_probe(ablated),
        "the negative-control spine still contains a native stack probe:\n{ablated}"
    );
}

/// Darwin's helper call or a complete inline page walk in this function.
/// Inline recognition requires adjacent descent, touch, SP/target comparison
/// and a backedge to that descent; scattered prologue substrings are no proof.
fn darwin_native_stack_probe(body: &str) -> bool {
    body.lines().any(|line| {
        let mut words = line.split_whitespace();
        matches!(words.next(), Some("bl" | "call" | "callq"))
            && words
                .next()
                .is_some_and(|callee| callee.trim_start_matches('_') == "chkstk_darwin")
    }) || darwin_indirect_helper_call(body)
        || darwin_inline_stack_probe(body)
}

/// Apple's AArch64 backend may reach the helper through the GOT: it loads
/// `___chkstk_darwin@GOTPAGEOFF` into a register and later branches through
/// that register with `blr`, rather than a direct `bl`.
fn darwin_indirect_helper_call(body: &str) -> bool {
    let mut loaded: Option<String> = None;
    for line in body.lines() {
        let code = line.split(';').next().unwrap_or_default().trim();
        let mut words = code.split_whitespace();
        match words.next() {
            Some("ldr") => {
                let operands: String = words.collect();
                if operands.contains("chkstk_darwin@GOTPAGEOFF]") {
                    loaded = operands.split(',').next().map(str::to_owned);
                }
            }
            Some("blr") if loaded.is_some() && words.next() == loaded.as_deref() => {
                return true;
            }
            _ => {}
        }
    }
    false
}

// This exact inline sequence is qualified only for AArch64. Intel Darwin
// retains its helper check; recognizing another backend's loop needs evidence.
fn darwin_inline_stack_probe(body: &str) -> bool {
    let mut instructions = Vec::new();
    let mut labels = std::collections::HashMap::new();
    for original in body.lines() {
        let line = original
            .split(';')
            .next()
            .unwrap_or_default()
            .split("//")
            .next()
            .unwrap_or_default()
            .trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if let Some(label) = line.strip_suffix(':') {
            if labels
                .insert(label.to_owned(), instructions.len())
                .is_some()
            {
                return false;
            }
            continue;
        }
        if line.starts_with('.') {
            continue; // Assembler and CFI directives emit no instruction.
        }
        let end = line.find(char::is_whitespace).unwrap_or(line.len());
        let mnemonic = &line[..end];
        let operands: String = line[end..].chars().filter(|c| !c.is_whitespace()).collect();
        instructions.push((mnemonic, operands));
    }
    for (index, window) in instructions.windows(4).enumerate() {
        let [
            (sub, decrement),
            (store, touch),
            (cmp, comparison),
            (branch, target),
        ] = window
        else {
            unreachable!("windows(4) always contains four instructions")
        };
        let arm = *sub == "sub"
            && matches!(
                decrement.as_str(),
                "sp,sp,#4096" | "sp,sp,#0x1000" | "sp,sp,#1,lsl#12" | "sp,sp,#0x1,lsl#12"
            )
            && *store == "str"
            && touch == "xzr,[sp]"
            && *cmp == "cmp"
            && arm_sp_target_comparison(comparison)
            && *branch == "b.ne";
        if arm && labels.get(target).copied() == Some(index) {
            return true;
        }
    }
    false
}

fn arm_sp_target_comparison(operands: &str) -> bool {
    let mut parts = operands.split(',');
    if parts.next() != Some("sp") {
        return false;
    }
    let Some(register) = parts.next().and_then(|part| part.strip_prefix('x')) else {
        return false;
    };
    if !register.bytes().all(|byte| byte.is_ascii_digit())
        || !register.parse::<u8>().is_ok_and(|number| number <= 30)
    {
        return false;
    }
    matches!(parts.next(), None | Some("uxtx" | "uxtx#0")) && parts.next().is_none()
}

#[test]
fn darwin_probe_recognizer_requires_a_complete_backward_page_walk() {
    let assembly = "Lprobe:\n\tsub sp, sp, #1, lsl #12\n\tstr xzr, [sp]\n\tcmp sp, x9\n\tb.ne Lprobe\nLafter:\n\tret\n";
    assert!(darwin_inline_stack_probe(assembly), "{assembly}");
    for malformed in [
        assembly.replace("str xzr, [sp]", "nop"),
        assembly.replace("#1, lsl #12", "#2, lsl #12"),
        assembly.replace("b.ne Lprobe", "b.ne Lafter"),
        assembly.replace("cmp sp, x9", "cmp x10, x9"),
        assembly.replace("cmp sp, x9", "cmp sp, #0"),
    ] {
        assert!(!darwin_inline_stack_probe(&malformed), "{malformed}");
    }
    assert!(darwin_native_stack_probe("\tbl ___chkstk_darwin\n"));
    assert!(darwin_native_stack_probe("\tcallq ___chkstk_darwin\n"));
    assert!(!darwin_native_stack_probe(
        "; ___chkstk_darwin\n\tbl _other\n"
    ));
    let indirect = "\tadrp x16, ___chkstk_darwin@GOTPAGE\n\tldr x16, [x16, ___chkstk_darwin@GOTPAGEOFF]\n\tblr x16\n";
    assert!(darwin_native_stack_probe(indirect), "{indirect}");
    for malformed in [
        indirect.replace("blr x16", "blr x17"),
        indirect.replace("\tblr x16\n", ""),
        indirect.replace("___chkstk_darwin@GOTPAGEOFF", "_other@GOTPAGEOFF"),
    ] {
        assert!(!darwin_native_stack_probe(&malformed), "{malformed}");
    }
}

fn native_function_body<'assembly>(assembly: &'assembly str, label: &str) -> &'assembly str {
    assembly
        .split_once(label)
        .map(|(_, tail)| tail)
        // An unprobed leaf-like native function may need no unwind directives,
        // so `.cfi_endproc` is not a stable end marker for the very negative
        // control this helper examines. Clang emits this function-end marker
        // for both qualified architectures regardless of CFI presence.
        .and_then(|tail| tail.split_once("-- End function").map(|(body, _)| body))
        .expect("the native module must retain the selected function")
}

// ------------------------------------------- the compiler's own recursion

/// A boxed spine whose length is a runtime quantity, built by a counted loop.
///
/// The source contains no recursive function at all. The only recursion in the
/// program used to be the one the compiler generated to *destroy* the value at
/// scope exit, which is the point: a writer looking at this program can see no
/// depth to bound, cannot instrument the traversal, and cannot avoid it.
///
/// The loop read the old node out with `replace`, which is retired: [SET-1]
/// writes exactly one place and [WIN-3] gives the old value its disposition,
/// which for an affine one is its release. Here the old value must survive the
/// write, so the successor is [OP-11] `swap`: neither root is consumed, no
/// program point holds a hole, and the binding the exchange leaves behind is
/// the one the round releases. The allocation and release identities are
/// unchanged by that substitution.
fn boxed_spine_source(depth: u64) -> Vec<u8> {
    format!(
        r#"enum Tree {{
  Leaf();
  Branch(left: Box<Tree>, right: Box<Tree>);
}}

struct Holder {{
  node: Box<Tree>;
}}

fn boxed_leaf() -> result: Box<Tree> pure {{
  let leaf = Tree::Leaf();
  return box_new::<Tree>(value: move leaf);
}}

fn boxed_branch(left: Box<Tree>, right: Box<Tree>) -> result: Box<Tree> pure {{
  let branch = Tree::Branch(left: move left, right: move right);
  return box_new::<Tree>(value: move branch);
}}

fn main() -> status: std::process::ExitStatus pure {{
  let seed = boxed_leaf();
  let observed_state = Holder(node: move seed);
  for @grow (i in 0_u64..{depth}_u64) {{
    let sibling = boxed_leaf();
    let placeholder = boxed_leaf();
    swap(first: &observed_state.node, second: &placeholder);
    let taller = boxed_branch(left: move placeholder, right: move sibling);
    swap(first: &observed_state.node, second: &taller);
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
    .into_bytes()
}

/// A cleanup cycle that closes through a window instead of through a bare
/// cell.
///
/// `Box` supplies the indirection the target layout needs while the window
/// stays inside the cycle: `Chain` -> `Box<Slots<Chain>>` -> `Slots<Chain>` ->
/// `Chain`. Nothing about the program says "recursive"; as with the boxed
/// spine, the only recursion is the one the compiler would generate to destroy
/// the value.
///
/// The shape matters because the two indirections need different traversal
/// arms. A `Box` names one content, so one traversal step carries the whole
/// edge. A window names many elements whose reclamation order [STOR-3] fixes,
/// so it takes one step per element plus one for the block.
///
/// v0.59 modelled a vacant slot as `Option<Chain>` and moved values in and out
/// with `replace`, matching the `None()` arm each time. Both retire: [WIN-1]
/// says a slot inside the window always holds a value and no program point can
/// observe one as empty, so the vacancy is the window itself, and [OP-10]'s
/// `place_back` and `take_back` are what move the boundary. The `Option` layer
/// leaves the cycle with them, which shortens the chain by one node type but
/// not the cycle: `Slots<Chain>` still names `Chain`.
fn buffer_chain_source(depth: u64) -> Vec<u8> {
    format!(
        r#"enum Chain {{
  Nil();
  Cons(kids: Box<Slots<Chain>>);
}}

fn nest(inner: Chain) -> result: Chain pure {{
  let observed_state = box_slots_new::<Chain>(capacity: 1_u64);
  place_back(window: &observed_state.inner, value: move inner);
  return Chain::Cons(kids: move observed_state);
}}

fn main() -> status: std::process::ExitStatus pure {{
  let holder = box_slots_new::<Chain>(capacity: 1_u64);
  let seed = Chain::Nil();
  place_back(window: &holder.inner, value: move seed);
  for @build (
    i in 0_u64..{depth}_u64,
    invariant width: holder.inner.cap == 1_u64,
    invariant stored: holder.inner.len == 1_u64
  ) {{
    let taken = take_back(window: &holder.inner);
    let grown = nest(inner: move taken);
    place_back(window: &holder.inner, value: move grown);
  }}
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
    .into_bytes()
}

/// A value whose ownership graph is a chain rather than a cycle: deep in
/// nothing, and reached by the same emitter.
///
/// The chain is `Box<Slots<Box<u64>>>` -> `Slots<Box<u64>>` -> `Box<u64>` ->
/// `u64`, and no node type names another one above it.
const SHALLOW_OWNERSHIP: &[u8] = br#"fn main() -> status: std::process::ExitStatus pure {
  let slots = box_slots_new::<Box<u64>>(capacity: 2_u64);
  let boxed = box_new::<u64>(value: 7_u64);
  place_back(window: &slots.inner, value: move boxed);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Every compiler-derived drop in one module, with the drops each one calls.
pub(super) fn drop_glue_calls(module: &str) -> Vec<(String, Vec<String>)> {
    let mut glue: Vec<(String, Vec<String>)> = Vec::new();
    // A drop is a caller only inside its own definition. The program's own
    // functions call these helpers too, and attributing those calls to
    // whichever definition happened to be last would invent an edge.
    let mut inside = false;
    for line in module.lines() {
        if let Some(rest) = line.strip_prefix("define private void @wf.drop.") {
            let name = rest.split('(').next().expect("a definition names a symbol");
            glue.push((format!("wf.drop.{name}"), Vec::new()));
            inside = true;
            continue;
        }
        if line == "}" {
            inside = false;
            continue;
        }
        if inside
            && let Some((_, callee)) = line.split_once("call void @wf.drop.")
            && let Some((_, calls)) = glue.last_mut()
        {
            calls.push(format!(
                "wf.drop.{}",
                callee.split('(').next().unwrap_or_default()
            ));
        }
    }
    glue
}

/// The derived release of a type whose release graph has a cycle is one
/// release action per node type, entering itself where the graph closes
/// [PROV-6].
///
/// This assertion was its own opposite until 2026-09-04. The compiler ran such
/// a walk on an explicit heap worklist, and the property under test was that no
/// compiler-derived drop reached itself, because the recursion has no name in
/// the source. The owner deleted [PROV-6]'s release-graph cycle refusal that
/// day and ruled that the walk may recurse: a cycle can arise only where a heap
/// is allowed, and a heap-allowed program's resource behaviour is a runtime
/// quantity already, while the worklist bought its bounded depth with a
/// `realloc` on the release path — an allocation, and on refusal an abort, that
/// the writer never wrote. The recursion is not invisible: it is a `STACK
/// cycle` row of the stack ledger, beside the recursions the writer did write.
///
/// The check is over the emitted module rather than over a list of names, so a
/// new nominal shape whose glue closes a cycle is read here without anyone
/// remembering to extend a table.
#[test]
fn a_cyclic_release_graph_lowers_to_one_release_action_that_enters_itself() {
    // Both owning indirections a cleanup cycle can close through.
    assert_recursive_drop_glue(&boxed_module());
    assert_recursive_drop_glue(&buffer_module());
}

fn assert_recursive_drop_glue(module: &str) {
    let glue = drop_glue_calls(module);
    assert!(
        !glue
            .iter()
            .any(|(name, _)| name.starts_with("wf.drop.step.")),
        "the release walk is the type's own release actions and no traversal \
         driver: {module}"
    );
    assert!(
        !module.contains("@wf.drop.push"),
        "a release walk allocates nothing: {module}"
    );
    let mut inside = false;
    for line in module.lines() {
        if line.starts_with("define private void @wf.drop.") {
            inside = true;
        } else if line == "}" {
            inside = false;
        } else if inside {
            assert!(
                !line.contains("@wf_resource_abort")
                    && !line.contains("@realloc")
                    && !line.contains("@wf__heap_retake")
                    && !line.contains("@wf__heap_take"),
                "a release action allocates nothing and reaches no abort: \
                 {line}"
            );
        }
    }
    assert!(
        release_graph_has_cycle(&glue),
        "a recursive nominal's release graph must close: {module}"
    );
}

fn release_graph_has_cycle(glue: &[(String, Vec<String>)]) -> bool {
    let index: std::collections::HashMap<&str, usize> = glue
        .iter()
        .enumerate()
        .map(|(position, (name, _))| (name.as_str(), position))
        .collect();
    // The release graph closes, so exactly one of these definitions reaches
    // itself through the module's own call graph. Depth-first, looking for the
    // back edge rather than refusing it.
    let mut colour = vec![0_u8; glue.len()];
    let mut path: Vec<(usize, usize)> = Vec::new();
    let mut closed = false;
    for root in 0..glue.len() {
        if colour[root] != 0 {
            continue;
        }
        colour[root] = 1;
        path.push((root, 0));
        while let Some((node, cursor)) = path.last_mut() {
            let node = *node;
            let Some(callee) = glue[node].1.get(*cursor) else {
                colour[node] = 2;
                path.pop();
                continue;
            };
            *cursor += 1;
            let Some(target) = index.get(callee.as_str()).copied() else {
                continue;
            };
            if colour[target] == 1 {
                closed = true;
                continue;
            }
            if colour[target] == 0 {
                colour[target] = 1;
                path.push((target, 0));
            }
        }
    }
    closed
}

/// An acyclic ownership graph must have no direct or mutual release cycle.
#[test]
fn an_ownership_chain_keeps_its_straight_line_drop() {
    let module = compile(SHALLOW_OWNERSHIP);
    let glue = drop_glue_calls(&module);
    assert!(!glue.is_empty(), "the fixture must derive release actions");
    assert!(!release_graph_has_cycle(&glue), "{module}");
}

/// A window in a cleanup cycle whose elements each own further storage.
///
/// The four `replace` writes and their matched `None()` arms retire with
/// [SET-2] and [LIV-2]; the successor is four [OP-10] `place_back` calls onto
/// a window that starts empty [OP-13] and whose slots are never observable as
/// empty [WIN-1]. The element identities and their order are unchanged.
const WIDE_BUFFER_CYCLE: &[u8] = br#"enum Chain {
  Nil();
  Cons(kids: Box<Slots<Chain>>);
}

fn leafy() -> result: Chain pure {
  let observed_state = box_slots_new::<Chain>(capacity: 1_u64);
  return Chain::Cons(kids: move observed_state);
}

fn main() -> status: std::process::ExitStatus pure {
  let slots = box_slots_new::<Chain>(capacity: 4_u64);
  let child0 = leafy();
  place_back(window: &slots.inner, value: move child0);
  let child1 = leafy();
  place_back(window: &slots.inner, value: move child1);
  let child2 = leafy();
  place_back(window: &slots.inner, value: move child2);
  let child3 = leafy();
  place_back(window: &slots.inner, value: move child3);
  let root = Chain::Cons(kids: move slots);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The body of one definition, from its `define` line to its closing brace.
fn definition_body<'a>(module: &'a str, signature: &str) -> &'a str {
    let start = module
        .find(signature)
        .unwrap_or_else(|| panic!("the module defines {signature}: {module}"));
    let body = &module[start..];
    let end = body.find("\n}\n").expect("a definition closes");
    &body[..end]
}

/// [STOR-3] fixes a window's release as each element's release in ascending
/// logical index order. Its enclosing `Box` then performs the one heap free,
/// and a window inside a cycle follows the same walk as any other.
///
/// The run action walks the live elements but frees no separate backing:
/// [TYPE-9] places a runtime-capacity `Slots` only inside its `Box`, and
/// [TYPE-12] gives that pair exactly one heap object. The enclosing owner action
/// therefore calls the run action and then frees the cell [STOR-3].
///
/// The order is pinned where it is chosen because nothing downstream can see
/// it: [STOR-3] gives memory reclamation the empty effect row. Walking the
/// indices downward, or freeing the block first, both emit a release that
/// looks right and reclaims in the wrong order — and freeing first would read
/// every element out of storage the release had already given back.
///
/// The case read a worklist step here until 2026-09-04. The order it pins is
/// the same one; what changed is that the elements are released by an ordinary
/// ascending loop rather than pushed in reverse onto a last-in first-out list.
#[test]
fn a_buffer_in_a_cleanup_cycle_is_walked_in_the_order_the_rule_fixes() {
    let module = buffer_module();
    let run_definitions = module
        .lines()
        .filter(|line| line.starts_with("define private void @wf.drop.run."))
        .collect::<Vec<_>>();
    let [run_definition] = run_definitions.as_slice() else {
        panic!("the module must define one runtime-window release: {run_definitions:?}");
    };
    let buffer_drop = definition_body(&module, run_definition.trim_end_matches(" #0 align 64 {"));
    assert!(
        buffer_drop.contains("%index = phi i64 [ 0, %entry ], [ %next, %body ]")
            && buffer_drop.contains("%next = add i64 %index, 1"),
        "the elements must be released from index zero upward: {buffer_drop}"
    );
    let element = buffer_drop
        .find("%element = load")
        .expect("the buffer release reads each live element");
    let body = buffer_drop
        .split("body:")
        .nth(1)
        .expect("element loop body")
        .split("done:")
        .next()
        .unwrap();
    assert!(
        body.contains("call void @wf.drop."),
        "each live element invokes its release action: {body}"
    );
    let element_release = buffer_drop
        .find("call void @wf.drop.")
        .expect("the run release calls its element release");
    assert!(
        element < element_release,
        "the element must be loaded before its release action: {buffer_drop}"
    );
    assert!(
        body.contains("br label %walk") && !body.contains("call void @wf__heap_give("),
        "the element loop returns to its header and frees no enclosing cell: {body}"
    );
    assert!(
        !buffer_drop.contains("call void @wf__heap_give("),
        "Slots has no storage reclamation separate from its Box: {buffer_drop}"
    );
    let owner_drop = module
        .split("\n\n")
        .find(|body| {
            body.starts_with("define private void @wf.drop.")
                && body.contains("call void @wf.drop.run.")
                && body.contains("call void @wf__heap_give(")
        })
        .expect("the enclosing owner releases the run and its one Box cell");
    let elements = owner_drop
        .find("call void @wf.drop.run.")
        .expect("the owner calls the run release");
    let cell = owner_drop
        .find("call void @wf__heap_give(")
        .expect("the owner frees the Box cell");
    assert!(
        elements < cell,
        "every element must be released before the Box cell that holds it: {owner_drop}"
    );
}

/// Allocation-instance identities expose omitted/double releases, field/element
/// order and backing lifetime directly. Large depth and unverified allocator
/// scribbling did not establish those properties.
///
/// The boxed-branch arithmetic is re-derived and holds under the `swap`
/// rewrite: each round still allocates sibling, placeholder and branch in that
/// order and releases the placeholder the exchange left behind, and the final
/// walk still descends left before right.
///
/// Each `box_slots_new` is one interposed allocation: [TYPE-9] makes the
/// runtime-capacity shape the content of its `Box`, and [TYPE-12] stores the
/// pair in exactly one heap object. The nested and wide fixtures each create
/// one root cell and four child cells.
#[test]
fn branching_and_nested_release_walks_reclaim_each_instance_in_order() {
    let mut boxed_trace = String::from("A1;");
    for round in 0..4 {
        let first = 2 + 3 * round;
        boxed_trace.push_str(&format!(
            "A{first};A{};A{};F{};",
            first + 1,
            first + 2,
            first + 1
        ));
    }
    boxed_trace.push_str("F1;");
    for round in 0..4 {
        let first = 2 + 3 * round;
        boxed_trace.push_str(&format!("F{first};F{};", first + 2));
    }
    let nested_trace = (1..=5).map(|id| format!("A{id};")).collect::<String>()
        + &(2..=5).map(|id| format!("F{id};")).collect::<String>()
        + "F1;";
    let wide_trace = nested_trace.clone();
    for (name, module, limit, expected) in [
        ("boxed branches", boxed_module(), 13, boxed_trace),
        ("nested buffer", buffer_module(), 5, nested_trace),
        ("wide buffer", compile(WIDE_BUFFER_CYCLE), 5, wide_trace),
    ] {
        let observed = module
            .replace("@wf__heap_take(", "@wf_test_allocate(")
            .replace("@wf__heap_give(", "@wf_test_release(");
        let directory = test_directory();
        let observer = super::owned_places::allocation_observer(limit, 0);
        let executable = build_linked_executable(&observed, Some(&observer), &[], &directory);
        let output = Command::new(executable)
            .bounded_output()
            .expect("run observed release walk");
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
        std::fs::remove_dir_all(directory).expect("remove release observation");
    }
}
