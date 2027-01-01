//! The context runtime's part of [WAIT-2]'s progress promise: while at most as
//! many contexts as drivers compute without reaching a wait and every atomic
//! block ends, a context whose wait has ended proceeds, and a program that can take no further step is
//! stopped with a report. Cases
//! identify the prior failure they distinguish or the additional coverage
//! they provide; the original progress witnesses are recorded in
//! `research/investigations/io-model/CONCURRENCY-MODEL.md`, section 10.4.
//! Bound-spawn cases also check their results, joins at block end [WAIT-3]
//! and the source sites carried by a runtime stop.

use std::io::Write as _;

use super::support::{build_program, compile_program, compile_sources};
use super::timing::{Case, Judged, require};

/// Identities are assigned on the first actual guard/join park, so child
/// numbering can follow either driver's schedule. Source descriptions remain
/// exact, every identity is distinct, and the root retains identity zero.
pub(super) fn assert_report_waits(report: &str, expected: &[(Option<u64>, &str)]) {
    let waits: Vec<_> = report
        .lines()
        .filter_map(|line| line.strip_prefix("  context "))
        .map(|line| {
            let (identity, site) = line.split_once(' ').expect("identity and wait site");
            (
                identity.parse::<u64>().expect("numeric context identity"),
                site,
            )
        })
        .collect();
    assert_eq!(waits.len(), expected.len(), "{report}");
    let identities: std::collections::BTreeSet<_> =
        waits.iter().map(|(identity, _)| *identity).collect();
    assert_eq!(
        identities.len(),
        waits.len(),
        "duplicate identity: {report}"
    );
    for (identity, site) in expected {
        assert!(
            waits.iter().any(|(actual_identity, actual_site)| {
                actual_site == site
                    && identity.map_or(*actual_identity != 0, |id| id == *actual_identity)
            }),
            "missing context {identity:?} at {site:?}: {report}"
        );
    }
}

#[test]
fn wait_report_checks_accept_child_order_and_detect_wrong_reports() {
    let expected = [
        (Some(0), "waits at the root"),
        (None, "waits at A"),
        (None, "waits at B"),
    ];
    for report in [
        "  context 0 waits at the root\n  context 1 waits at A\n  context 2 waits at B\n",
        "  context 2 waits at A\n  context 0 waits at the root\n  context 1 waits at B\n",
    ] {
        assert_report_waits(report, &expected);
    }
    for report in [
        "  context 0 waits at the root\n  context 1 waits at A\n",
        "  context 0 waits at the root\n  context 1 waits at A\n  context 1 waits at B\n",
        "  context 0 waits at the root\n  context 1 waits at A\n  context 2 waits at C\n",
        "  context 3 waits at the root\n  context 1 waits at A\n  context 2 waits at B\n",
    ] {
        assert!(
            std::panic::catch_unwind(|| assert_report_waits(report, &expected)).is_err(),
            "accepted an incorrect report: {report}"
        );
    }
}

/// The routes and driver counts a program runs under: the kernel ring on
/// one driver and on four, and the shared file adapter, where one driver
/// runs. A host with no ring runs every one of them on the adapter.
const ROUTES: [&[(&str, &str)]; 3] = [
    &[("WF_DRIVERS", "1")],
    &[("WF_DRIVERS", "4")],
    &[("WF_IO_NO_NATIVE_RING", "1")],
];

/// R1: two contexts joined by one pipe. The reader starts first, and the
/// writer asks for four times what a pipe holds in one request, so the
/// write finishes only while the reader's context runs. Before operations
/// the ring does not carry went to helper threads once contexts run, the
/// writer's call blocked the thread every context shared, on every route.
#[test]
fn a_pipe_between_two_contexts_drains_on_every_route() {
    let program = build_program(&compile_program("pipe_contexts.wf"));
    for settings in ROUTES {
        for round in 0..2 {
            let output = program.run_with_own_pipe(settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{settings:?}, round {round}: {output:?}"
            );
        }
    }
}

/// R2: the entry polls an object for the write of a context it spawned.
/// Every poll is an atomic statement the object answers at once, so the
/// entry never suspends; before a run of such waits yielded to a ready
/// context, one driver never ran the producer.
#[test]
fn a_context_polling_an_object_lets_the_producer_run_on_one_driver() {
    let program = build_program(&compile_program("poll_contexts.wf"));
    for drivers in ["1", "4"] {
        for round in 0..3 {
            let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
            assert_eq!(
                output.status.code(),
                Some(0),
                "drivers {drivers}, round {round}: {output:?}"
            );
        }
    }
}

/// A reader sleeps 1 ms sixteen times and then reads a byte that arrives 20 ms
/// after it starts reading, beside a writer that loops on atomic statements and
/// reaches no other wait. The exit status is the largest lateness in
/// milliseconds, and each run holds it within two handoff cycles (4 ms) plus a
/// 40 ms allowance for a hosted runner, in three configurations (io_uring at
/// one driver, the adapter route at one driver, and io_uring at two drivers,
/// where the placement is whatever the run takes). At one driver the monitor
/// asks the writer to yield after 1 ms, its next atomic statement suspends,
/// and the driver serves its timers and its ring before it resumes anyone. A
/// driver that served nothing after a yield would make every sleep about 64
/// yields late, so eight runs a configuration find it;
/// `driver_service_test.c` isolates that service pass. A run over the limit by
/// no more than the host withheld does not count among the eight (`timing`);
/// the byte's delay is part of that, and since the status is the larger of
/// the sleeps' and the read's lateness it may also account for a late sleep.
///
/// On macOS the runtime has one driver and no ring whatever the settings say,
/// so the three configurations are one, and the host delays timers and waits
/// enough that single runs exceed the limit even with a precise harness
/// (`research/investigations/macos-gate`). There the median of all 24 runs is
/// held to the limit, and every run's lateness is printed; a driver that
/// served nothing after a yield makes every run late.
#[test]
fn a_periodic_sleeping_reader_progresses_beside_one_busy_writer() {
    const LIMIT_MS: i32 = 4 + 40;
    let program = build_program(&compile_program("lone_timer_writer.wf"));
    let each_run = !cfg!(target_os = "macos");
    let mut latenesses = Vec::new();
    for (native_ring, drivers) in [(true, "1"), (false, "1"), (true, "2")] {
        let run = || {
            program.run_with_input_after_output(
                b"z",
                1,
                std::time::Duration::from_millis(20),
                native_ring,
                &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")],
            )
        };
        if each_run {
            let name = format!("lone writer, native ring {native_ring}, drivers {drivers}");
            let case = Case {
                name: &name,
                wanted: 8,
                limit: LIMIT_MS,
                judged: Judged::Every,
                not_begun: None,
            };
            if let Some(failure) = require(&case, run, |_| true) {
                panic!("{failure}");
            }
            continue;
        }
        for round in 0..8 {
            let output = run().0;
            // The status is a lateness up to 250; 251 to 253, or no status,
            // is a wrong outcome on every host.
            let late = output.status.code().filter(|late| (0..=250).contains(late));
            assert!(
                late.is_some(),
                "native ring {native_ring}, drivers {drivers}, round {round}: {output:?}"
            );
            latenesses.extend(late);
        }
    }
    if !each_run {
        // Written past libtest's capture, so that a passing run shows them.
        writeln!(
            std::io::stderr(),
            "lone timer writer latenesses, ms: {latenesses:?}"
        )
        .expect("report the latenesses");
        let mut sorted = latenesses.clone();
        sorted.sort_unstable();
        assert!(
            sorted[sorted.len() / 2] <= LIMIT_MS,
            "the median lateness exceeds {LIMIT_MS} ms: {latenesses:?}"
        );
    }
}

/// R3: two contexts hand a guard back and forth and stop only after a third
/// context's read completes. The two are never both waiting, so a driver
/// that looked for host completions only when nothing was ready never
/// reaped that read, on every route.
#[test]
fn a_host_completion_reaches_its_context_while_others_stay_ready() {
    let program = build_program(&compile_program("busy_contexts.wf"));
    for settings in ROUTES {
        for round in 0..2 {
            let output = program.run_with_file_input_and_settings(b"ready\n", settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{settings:?}, round {round}: {output:?}"
            );
        }
    }
}

const GUARD_CYCLE: &[u8] = b"struct Flags {
  left: u64;
  right: u64;
}

fn left_side(flags: Shared<Flags>) -> result: unit pure waits {
  atomic state = &flags when state^.right != 0_u64 {
    set state^.left = 1_u64;
  }
  return unit;
}

fn right_side(flags: Shared<Flags>) -> result: unit pure waits {
  atomic state = &flags when state^.left != 0_u64 {
    set state^.right = 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let start = Flags(left: 0_u64, right: 0_u64);
  let flags = shared_new::<Flags>(value: start);
  let first = shared_share::<Flags>(shared: &flags);
  let second = shared_share::<Flags>(shared: &flags);
  spawn left_side(flags: move first);
  spawn right_side(flags: move second);
  return std::process::exit_status(code: 0_u8);
}
";

const OWN_GUARD: &[u8] = b"fn wait_then_set(cell: Shared<u64>) -> result: unit pure waits {
  atomic value = &cell when value^ != 0_u64 {
    set value^ = 2_u64;
  }
  atomic value = &cell {
    set value^ = 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 0_u64);
  let handle = shared_share::<u64>(shared: &cell);
  spawn wait_then_set(cell: move handle);
  return std::process::exit_status(code: 0_u8);
}
";

/// R4: a program in which every context waits for a guard or for another
/// context, with no host operation outstanding, can take no further step,
/// and the runtime stops it with its report on one driver and on four.
/// Before the stop was found on every driver, the entry's driver reported it
/// only while it ran alone, and four drivers waited without end.
#[test]
fn a_program_that_can_take_no_step_stops_with_a_report_on_every_driver_count() {
    for (name, source) in [("guard_cycle.wf", GUARD_CYCLE), ("own_guard.wf", OWN_GUARD)] {
        let program = build_program(&compile_sources(&[(name, source)]));
        for drivers in ["1", "4"] {
            let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
            assert_ne!(
                output.status.code(),
                Some(0),
                "{name}, drivers {drivers}: {output:?}"
            );
            let report = String::from_utf8_lossy(&output.stderr);
            assert!(
                report.contains("every context waits for a guard or for another context"),
                "{name}, drivers {drivers}: {report}"
            );
            let expected = if name == "guard_cycle.wf" {
                &[
                    (
                        None,
                        "waits for the guard of the atomic statement at guard_cycle.wf:7:3",
                    ),
                    (
                        None,
                        "waits for the guard of the atomic statement at guard_cycle.wf:14:3",
                    ),
                    (
                        Some(0),
                        "waits at guard_cycle.wf:27:3 to join contexts (implicit join before leaving this activation; spawn sites in this activation: context spawned at guard_cycle.wf:25:3, context spawned at guard_cycle.wf:26:3)",
                    ),
                ][..]
            } else {
                &[
                    (
                        None,
                        "waits for the guard of the atomic statement at own_guard.wf:2:3",
                    ),
                    (
                        Some(0),
                        "waits at own_guard.wf:15:3 to join contexts (implicit join before leaving this activation; spawn sites in this activation: context spawned at own_guard.wf:14:3)",
                    ),
                ][..]
            };
            assert_report_waits(&report, expected);
        }
    }
}

/// The first producer fills eight slots and parks on its ninth put. Its
/// named spawn joins at the end of the loop iteration, so the consumer
/// after the loop cannot start. Both sides of that wait must be reported.
#[test]
fn a_deadlock_report_names_the_guard_and_the_implicit_loop_join() {
    let program = build_program(&compile_program("deadlock_loop_join.wf"));
    for drivers in ["1", "4"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_ne!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(
            report.lines().any(|line| line == "whitefoot completion: every context waits for a guard or for another context, and no host operation is outstanding"),
            "drivers {drivers}: {report}"
        );
        assert_report_waits(
            &report,
            &[
                (
                    None,
                    "waits for the guard of the atomic statement at deadlock_loop_join.wf:3:5",
                ),
                (
                    Some(0),
                    "waits at deadlock_loop_join.wf:25:3 to join the context spawned at deadlock_loop_join.wf:24:5 (implicit join at the end of this loop iteration)",
                ),
            ],
        );
    }
}

const WAITING_RESULT: &str = "fn wait_for_value(cell: Shared<u64>) -> result: u8 pure waits {
  atomic value = &cell when value^ != 0_u64 {
    set value^ = 2_u64;
  }
  return 0_u8;
}

";

/// These joins have different source causes: a later statement names the
/// binding, or an ordinary conditional block ends without naming it. The
/// condition reads a parameter because [OP-5] refuses a condition the checker
/// decides.
#[test]
fn a_deadlock_report_distinguishes_binding_use_from_ordinary_block_end() {
    let cases = [
        (
            "deadlock_binding_use.wf",
            "fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 0_u64);
  let handle = shared_share::<u64>(shared: &cell);
  let pending = spawn wait_for_value(cell: move handle);
  let code = pending;
  return std::process::exit_status(code: code);
}
",
            "waits at deadlock_binding_use.wf:12:3 to join the context spawned at deadlock_binding_use.wf:11:3 (explicit use of the binding)",
        ),
        (
            "deadlock_block_end.wf",
            "fn run(go: u64) -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 0_u64);
  if go == 0_u64 {
    let handle = shared_share::<u64>(shared: &cell);
    let pending = spawn wait_for_value(cell: move handle);
  }
  return std::process::exit_status(code: 0_u8);
}

fn main() -> status: std::process::ExitStatus pure waits {
  return run(go: 0_u64);
}
",
            "waits at deadlock_block_end.wf:13:3 to join the context spawned at deadlock_block_end.wf:12:5 (implicit join at the end of this block)",
        ),
    ];
    for (name, main, expected_join) in cases {
        let source = format!("{WAITING_RESULT}{main}");
        let program = build_program(&compile_sources(&[(name, source.as_bytes())]));
        for drivers in ["1", "4"] {
            let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
            assert_ne!(
                output.status.code(),
                Some(0),
                "{name}, drivers {drivers}: {output:?}"
            );
            let report = String::from_utf8_lossy(&output.stderr);
            let expected_guard =
                format!("waits for the guard of the atomic statement at {name}:2:3");
            assert_report_waits(
                &report,
                &[(None, expected_guard.as_str()), (Some(0), expected_join)],
            );
        }
    }
}

/// Immediate named joins and repeated batches release contexts for reuse;
/// the sums detect a lost, repeated or prematurely completed child. Passing on
/// a runtime without a roster as well, it is the deadlock-sites cost fixture
/// kept runnable; the roster's own invariants are checked by the C runtime
/// fixtures.
#[test]
fn named_and_unnamed_context_batches_finish_and_reuse_their_storage() {
    let program = build_program(&compile_program("context_starts.wf"));
    for drivers in ["1", "4"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
    }
}

/// Sixteen contexts pass one startup guard and independently start and join
/// tiny children. Each publishes only its final sum and completion count. Like
/// the fixture above, it is the concurrent cost fixture kept runnable.
#[test]
fn concurrent_context_starts_preserve_every_workers_sum_and_completion() {
    let program = build_program(&compile_program("context_starts_concurrent.wf"));
    for drivers in ["1", "4"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
    }
}

const HANDLE_RESULT: &[u8] = b"fn keep(directory: std::fs::DirectoryRead) -> result: std::fs::DirectoryRead pure waits {
  return move directory;
}

fn close(handles: &std::io::HandleFactory, directory: std::fs::DirectoryRead) -> result: unit writes(handles) waits {
  std::fs::close_directory(factory: handles, directory: move directory);
  return unit;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);
  let back = spawn keep(directory: move cwd);
  close(handles: &handles, directory: move back);
  return std::process::exit_status(code: 0_u8);
}
";

/// A bound spawn whose result is a host handle, which returns through a
/// destination, is moved on after its join [WAIT-3]. The join once stored
/// the handle into the binding's slot without defining the value the
/// binding's own store then read, which the host compiler refused.
#[test]
fn a_bound_spawn_moves_its_host_handle_on_after_the_join() {
    let program = build_program(&compile_sources(&[("handle_result.wf", HANDLE_RESULT)]));
    for drivers in ["1", "4"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
    }
}

/// A bound spawn unused in its loop body joins at the body's end [WAIT-3].
/// Joining before the next statement waits for the guarded context before
/// the starter makes its guard true, so the runtime reports a deadlock.
#[test]
fn an_unused_bound_spawn_joins_after_the_statement_that_enables_its_guard() {
    let program = build_program(&compile_program("bound_context_block_end.wf"));
    for drivers in ["1", "4"] {
        let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
        assert_eq!(
            output.status.code(),
            Some(0),
            "drivers {drivers}: {output:?}"
        );
    }
}
