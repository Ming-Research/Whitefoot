//! A context that computes without waiting must not hold back the other
//! contexts of its driver [WAIT-2]: a read whose byte has arrived returns, a
//! read whose deadline has passed or whose watch has fired ends, and a ready
//! context starts, while the computation goes on, as long as no more contexts
//! compute than there are drivers.
//!
//! Each witness measures its own lateness inside the program and exits with it
//! in milliseconds (250 for 250 ms or more, 251 and above for an outcome other
//! than the expected one), so a context held until the computation ends reads
//! as 250 and one served on time as a small number. The runtime hands a
//! driver over within two handoff cycles of a monitor period and the time a
//! run may go on before it is asked to yield (1 ms each), so the limit is
//! those 4 ms plus an allowance for a shared hosted runner, unless a case
//! states its own.
//!
//! With two drivers the computation runs beside the waiting context on one
//! driver only if the idle driver did not take it; the scheduler report
//! (`WF_SCHED_REPORT=2`) names what driver 1 stole or borrowed. A case needs a
//! stated number of runs in which the contexts were placed as it intends,
//! makes at most twice that many attempts, and fails with fewer or with any
//! such run over its limit.

use std::process::Output;
use std::time::Duration;

use super::support::{CompiledProgram, build_program, compile_program};

/// Two handoff cycles of 2 ms, and 40 ms for a shared hosted runner.
const HANDOFF_LIMIT_MS: i32 = 4 + 40;

/// One runtime configuration: the I/O route and the driver count.
#[derive(Clone, Copy)]
struct Configuration {
    native_ring: bool,
    drivers: &'static str,
}

/// The io_uring route at one and two drivers, and the readiness route, which
/// runs one driver.
const CONFIGURATIONS: [Configuration; 3] = [
    Configuration {
        native_ring: true,
        drivers: "1",
    },
    Configuration {
        native_ring: true,
        drivers: "2",
    },
    Configuration {
        native_ring: false,
        drivers: "1",
    },
];

/// How many placed runs a case needs in a one-driver configuration and in
/// the two-driver one.
#[derive(Clone, Copy)]
struct Wanted {
    one_driver: usize,
    two_drivers: usize,
}

impl Wanted {
    fn of(self, configuration: Configuration) -> usize {
        if configuration.drivers == "1" {
            self.one_driver
        } else {
            self.two_drivers
        }
    }
}

impl Configuration {
    fn describe(self) -> String {
        format!(
            "{} at {} driver(s)",
            if self.native_ring {
                "io_uring"
            } else {
                "no ring"
            },
            self.drivers
        )
    }
}

/// The sum over every driver line of the scheduler report of one counter.
fn driver_total(stderr: &[u8], counter: &str) -> u64 {
    let prefix = format!("{counter}=");
    String::from_utf8_lossy(stderr)
        .lines()
        .filter(|line| line.starts_with("driver: "))
        .filter_map(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix(prefix.as_str()))
                .map(|count| count.parse::<u64>().expect("a driver counter"))
        })
        .sum()
}

/// A counter of driver 1 in the scheduler report, or zero when the report has
/// no driver 1.
fn second_driver_count(stderr: &[u8], counter: &str) -> u64 {
    let prefix = format!("{counter}=");
    String::from_utf8_lossy(stderr)
        .lines()
        .filter(|line| line.starts_with("driver: index=1 "))
        .find_map(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix(prefix.as_str()))
                .map(|count| count.parse::<u64>().expect("a driver counter"))
        })
        .unwrap_or(0)
}

/// Whether the computing context stayed on the waiting context's driver:
/// driver 1 neither stole it while it was ready nor completed its first sleep
/// by a borrow, which queues the sleeper on the borrowing driver.
fn computation_stayed(stderr: &[u8]) -> bool {
    second_driver_count(stderr, "stolen_contexts") == 0
        && second_driver_count(stderr, "borrowed_sleeps") == 0
}

/// Which runs a case compares with its limit: only the runs that qualify, or
/// every run, when a run that does not qualify promises the same.
#[derive(Clone, Copy, PartialEq)]
enum Judged {
    Qualifying,
    Every,
}

/// Makes runs until `wanted` of them qualify, at most twice that many, and
/// answers a failure when a judged run's status is not within `0..=limit` or
/// too few runs qualified.
fn require(
    case: &str,
    wanted: usize,
    limit: i32,
    judged: Judged,
    mut run: impl FnMut() -> Output,
    qualifies: impl Fn(&Output) -> bool,
) -> Option<String> {
    let mut seen = Vec::new();
    let mut qualified = 0;
    for _ in 0..2 * wanted {
        let output = run();
        let counts = qualifies(&output);
        let code = output.status.code();
        let drivers = String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| line.starts_with("driver: "))
            .collect::<Vec<_>>()
            .join(" | ");
        seen.push(format!(
            "{code:?}{} [{drivers}]",
            if counts { "" } else { " (not placed)" }
        ));
        let within = matches!(code, Some(value) if (0..=limit).contains(&value));
        if (counts || judged == Judged::Every) && !within {
            return Some(format!(
                "{case}: a run ended with {code:?}, limit {limit}:\n  {}\n{}",
                seen.join("\n  "),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        if counts {
            qualified += 1;
            if qualified == wanted {
                eprintln!(
                    "{case}: {wanted} runs within {limit}:\n  {}",
                    seen.join("\n  ")
                );
                return None;
            }
        }
    }
    Some(format!(
        "{case}: {qualified} of {} runs placed as intended, {wanted} needed:\n  {}",
        seen.len(),
        seen.join("\n  ")
    ))
}

/// When a witness's byte is written: `delay` after the program has written
/// `reported` bytes to its standard output.
#[derive(Clone, Copy)]
struct ByteAfter {
    reported: usize,
    delay: Duration,
}

/// Requires the wanted runs of a standard-input witness in every
/// configuration, its byte written as `byte` says; a two-driver run qualifies
/// when the computation stayed beside the reader.
fn require_beside_reader(
    program: &CompiledProgram,
    name: &str,
    wanted: Wanted,
    limit: i32,
    byte: ByteAfter,
) {
    let failures = CONFIGURATIONS
        .iter()
        .filter_map(|configuration| {
            require(
                &format!("{name}, {}", configuration.describe()),
                wanted.of(*configuration),
                limit,
                Judged::Qualifying,
                || {
                    program.run_with_input_after_output(
                        b"z",
                        byte.reported,
                        byte.delay,
                        configuration.native_ring,
                        &[
                            ("WF_DRIVERS", configuration.drivers),
                            ("WF_SCHED_REPORT", "2"),
                        ],
                    )
                },
                |output| configuration.drivers == "1" || computation_stayed(&output.stderr),
            )
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The byte comes 40 ms after the program reports it is about to read, when
/// the other context has computed for about 20 ms, past the 1 ms after which
/// the runtime acts; the read's own duration, its exit status, is 40 ms plus
/// its lateness. At one driver only the monitor races the computation, and
/// the race of its request with the run's own end is the ready case's, which
/// makes it 64 times; what this case adds there is the pass that finds the
/// byte after the yield, which every run takes alike, so eight runs find it.
/// At two drivers the idle driver may borrow the computing driver's word
/// while the monitor asks the run to yield, which no other case makes, so
/// that configuration needs 64 placed runs.
#[test]
fn a_read_whose_byte_arrives_returns_beside_a_computation() {
    let program = build_program(&compile_program("read_beside_computation.wf"));
    let wanted = Wanted {
        one_driver: 8,
        two_drivers: 64,
    };
    let byte = ByteAfter {
        reported: 1,
        delay: Duration::from_millis(40),
    };
    require_beside_reader(&program, "read", wanted, 40 + HANDOFF_LIMIT_MS, byte);
}

/// The byte the program reads after the bounded or watched read has ended:
/// written once it reports that end, its second output byte, so that no byte
/// can reach a read before it ends, and a run lasts as long as its read.
const AFTER_THE_READ: ByteAfter = ByteAfter {
    reported: 2,
    delay: Duration::ZERO,
};

/// The read's deadline is 50 ms away while the other context would compute for
/// 2 s; the read ends within 100 ms after the deadline.
#[test]
fn a_read_whose_deadline_passes_ends_beside_a_computation() {
    let program = build_program(&compile_program("deadline_beside_computation.wf"));
    let wanted = Wanted {
        one_driver: 10,
        two_drivers: 10,
    };
    require_beside_reader(&program, "deadline", wanted, 150, AFTER_THE_READ);
}

/// The computing context fires the read's watch once the read has begun and
/// then computes; the read ends `Cancelled` within 100 ms of the firing.
#[test]
fn a_fired_watch_ends_a_read_beside_a_computation() {
    let program = build_program(&compile_program("cancel_beside_computation.wf"));
    let wanted = Wanted {
        one_driver: 10,
        two_drivers: 10,
    };
    require_beside_reader(&program, "cancel", wanted, 100, AFTER_THE_READ);
}

/// As many contexts compute as there are drivers once a guard is let go, and
/// the context waiting on it must start on any placement: every run is held
/// to the limit. On two drivers a run counts toward the 64 only when the
/// report shows a role handed to a spare, so that the handoff at the edge of
/// the bound is seen 64 times; an idle driver that steals a context first
/// leaves a run that still must meet the limit but does not count.
#[test]
fn a_ready_context_starts_beside_computations_on_every_driver() {
    let program = build_program(&compile_program("ready_beside_computations.wf"));
    let failures = ["1", "2"]
        .into_iter()
        .filter_map(|drivers| {
            require(
                &format!("ready, {drivers} driver(s)"),
                64,
                HANDOFF_LIMIT_MS,
                Judged::Every,
                || {
                    program.run_with_settings(
                        None,
                        &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")],
                    )
                },
                |output| drivers == "1" || driver_total(&output.stderr, "reassignments") > 0,
            )
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// One context computes for up to 2 s inside an atomic statement while four
/// contexts per driver wait at statements that need what it holds, and a
/// sleeper beside them is due. A waiting statement that parks leaves its
/// thread to the sleeper. One that keeps its thread uses up the spare threads,
/// and the sleeper then waits for the whole computation. [WAIT-2] promises the
/// sleeper's next step whether or not the block ends, and no time for it; the
/// limit here is what the runtime aims at.
///
/// `arguments` picks what is held and how the others need it.
fn require_sleeper_beside_held_statements(name: &str, arguments: &[&[u8]]) {
    let program = build_program(&compile_program("sleeper_beside_held_statements.wf"));
    let failures = ["1", "2"]
        .into_iter()
        .filter_map(|drivers| {
            require(
                &format!("{name}, {drivers} driver(s)"),
                4,
                HANDOFF_LIMIT_MS,
                Judged::Every,
                || {
                    program.run_with_settings_and_arguments(
                        None,
                        &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")],
                        arguments,
                    )
                },
                |_| true,
            )
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The statements that wait need the map entry the computing block holds, as
/// clients reading a key do while a script loops over it.
#[test]
fn a_sleeper_wakes_beside_statements_waiting_for_a_held_map_entry() {
    require_sleeper_beside_held_statements("held entry", &[]);
}

/// The statements that wait need the held count beside an entry of a map. Half
/// need an entry of the map declared before it and half one of the map after
/// it, so that whatever order the runtime takes the parts of a state in, some
/// reach the held count second.
#[test]
fn a_sleeper_wakes_beside_statements_waiting_for_a_second_held_part() {
    require_sleeper_beside_held_statements("held second part", &[b"pair"]);
}

/// The statements that wait need the held map entry and another entry
/// together, through a key set.
#[test]
fn a_sleeper_wakes_beside_statements_waiting_for_a_key_set() {
    require_sleeper_beside_held_statements("held key of a set", &[b"a", b"b", b"c"]);
}

/// The statements that wait need the whole map, whose one entry is held.
#[test]
fn a_sleeper_wakes_beside_statements_waiting_for_a_whole_map() {
    require_sleeper_beside_held_statements("whole map", &[b"a", b"b", b"c", b"d"]);
}

/// The statements beside the held entry add other keys to its map, whose table
/// must move to hold them although the held entry's cell cannot be moved.
#[test]
fn a_sleeper_wakes_beside_statements_that_grow_a_map_with_a_held_entry() {
    require_sleeper_beside_held_statements("growing map", &[b"a", b"b", b"c", b"d", b"e"]);
}

/// Each atomic statement is a wait [WAIT-2], one on a map entry too, so
/// contexts that begin such statements without end give their driver to a
/// sleeper that is due.
#[test]
fn a_sleeper_wakes_beside_contexts_that_only_begin_map_statements() {
    let program = build_program(&compile_program("sleeper_beside_map_statements.wf"));
    let failures = ["1", "2"]
        .into_iter()
        .filter_map(|drivers| {
            require(
                &format!("map statements, {drivers} driver(s)"),
                4,
                HANDOFF_LIMIT_MS,
                Judged::Every,
                || {
                    program.run_with_settings(
                        None,
                        &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")],
                    )
                },
                |_| true,
            )
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The statements that wait need the held count alone, and so wait holding
/// nothing.
#[test]
fn a_sleeper_wakes_beside_statements_waiting_for_one_held_count() {
    require_sleeper_beside_held_statements("held count", &[b"count", b"alone"]);
}

/// A driver may pass to another thread while its context computes, and the
/// context then reaches its next wait on a thread that has lost the driver.
/// Six contexts reach a start, a statement on an object, one on a map entry, a
/// guard that waits its turn, a sleep and a join, each after 3 ms of
/// computation. Every statement takes effect at one point [SHARE-3], so the
/// totals are exact on every placement and no context is lost or run twice.
/// The one-driver runs must show a handoff, without which they would test
/// nothing of this.
#[test]
fn contexts_handed_over_at_every_wait_lose_no_statement() {
    let program = build_program(&compile_program("handed_over_at_every_wait.wf"));
    for (drivers, no_ring) in [("1", false), ("1", true), ("2", false), ("4", false)] {
        for _ in 0..2 {
            let mut settings = vec![("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")];
            if no_ring {
                settings.push(("WF_IO_NO_NATIVE_RING", "1"));
            }
            let output = program.run_with_settings(None, &settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{drivers} driver(s), no ring {no_ring}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                drivers != "1" || driver_total(&output.stderr, "reassignments") > 0,
                "no handoff at one driver: {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

/// Statements that reach the parts of one state in crossing orders suspend
/// while they hold an earlier part. Every statement takes the parts in one
/// order [SHARE-3], so none waits for
/// one that waits for it: the program ends, and the totals show that each
/// statement took effect once.
#[test]
fn statements_with_crossed_parts_suspend_and_complete() {
    let program = build_program(&compile_program("crossed_statements.wf"));
    for drivers in ["1", "2", "4"] {
        for _ in 0..4 {
            let output = program
                .run_with_settings(None, &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")]);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{drivers} driver(s): {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}

/// Guards beside statements that wait with a part of the state in hand: a
/// taker whose guard holds waits for the total with its map entry held, a
/// guard over two parts waits for the second and then reads false, and
/// whole-map holds wait for both. A statement has the state to itself and a guard that stays true
/// lets its statement take effect [SHARE-2, WAIT-2], so the program ends and
/// its totals are exact at every driver count.
#[test]
fn guards_beside_statements_that_wait_with_a_part_lose_no_wake() {
    let program = build_program(&compile_program("guards_beside_held_targets.wf"));
    for drivers in ["1", "2", "4"] {
        for _ in 0..3 {
            let output = program
                .run_with_settings(None, &[("WF_DRIVERS", drivers), ("WF_SCHED_REPORT", "2")]);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{drivers} driver(s): {}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }
}
