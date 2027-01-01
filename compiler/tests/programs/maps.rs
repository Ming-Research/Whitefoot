//! Programs that hold concurrent hash maps as ordinary values. Each returns 0, or a status that names what failed, as its `main`
//! describes. A program runs with the sequential lowering and with
//! every permitted overlap handed out, since a map must gain no permission by
//! being a value.

use whitefoot::{CompilerLimits, OverlapLowering, SourceInput, compile};

use super::support::{build_program, build_program_with_guard_counters, compile_program_lowered};
use crate::support::sanitized;

const LOWERINGS: [OverlapLowering; 2] = [OverlapLowering::Off, OverlapLowering::On];

/// The lowerings a program that compares heap readings exactly runs with.
/// With every permitted overlap handed out the readings differ.
const HEAP_LOWERINGS: [OverlapLowering; 2] =
    [OverlapLowering::Off, OverlapLowering::OnWithCallGrain];

/// Runs `name` `rounds` times on each of `drivers`, in both lowerings,
/// and requires status 0 and nothing on standard error.
fn runs(name: &str, drivers: &[&str], rounds: usize) {
    runs_lowered(name, LOWERINGS, drivers, rounds);
}

fn runs_lowered(name: &str, lowerings: [OverlapLowering; 2], drivers: &[&str], rounds: usize) {
    for lowering in lowerings {
        let program = build_program(&compile_program_lowered(name, lowering));
        for &drivers in drivers {
            for round in 0..rounds {
                let output = program.run_with_settings(None, &[("WF_DRIVERS", drivers)]);
                assert_eq!(
                    output.status.code(),
                    Some(0),
                    "{name}: {lowering:?}, drivers {drivers}, round {round}: {output:?}"
                );
                assert!(output.stderr.is_empty(), "{name}: {output:?}");
            }
        }
    }
}

/// [TYPE-12, SHARE-1] a map in every position the rules allow.
#[test]
fn a_map_in_every_position_runs() {
    runs("map_values.wf", &["1"], 1);
}

/// [OP-12, SET-1] maps and states updated in place and assigned to a local
/// that was moved from, beside entry statements of another context.
#[test]
fn maps_are_updated_in_place_beside_entry_statements() {
    runs("map_updated_in_place.wf", &["1", "4"], 1);
}

/// [REF-1, REF-2] references to entries of a map no other context reaches
/// name them while other entries are made and removed.
#[test]
fn references_to_entries_stay_on_them_through_other_writes() {
    runs("map_references_held.wf", &["1"], 1);
}

/// [SHARE-3] a key whose storage one path of the statement releases, and one
/// the block rebinds: each statement holds the map whole.
#[test]
fn keys_the_statement_ends_or_changes_select_no_entry_early() {
    runs("key_released_on_one_path.wf", &["1"], 1);
    runs("map_key_rebound.wf", &["1"], 1);
}

/// [SHARE-3] statements on two maps of one object are inside their blocks at
/// once: the first ends well only when the second answers it from inside its
/// own block. Only a host with a native ring runs two drivers.
#[cfg(target_os = "linux")]
#[test]
fn statements_on_two_maps_of_one_object_are_inside_together() {
    runs("two_maps_held_at_once.wf", &["2"], 3);
}

/// [SHARE-3] statements that meet the parts of one state in opposite orders,
/// and one that reaches a part only on one path, end and keep every count.
#[test]
fn parts_met_in_any_order_are_taken_in_field_order() {
    runs("map_lock_order.wf", &["1", "4"], 2);
}

/// [SHARE-2, SHARE-3, WAIT-2] a statement that names a cancellation state
/// beside an object with a map and other fields holds each part it reaches
/// and the flag through its end, and its guard wakes on the firing.
#[test]
fn a_cancellation_beside_a_state_with_maps_is_held_with_its_parts() {
    runs("cancellation_beside_maps.wf", &["1", "4"], 2);
}

/// [SHARE-2, SHARE-3, WAIT-2] beside a cancellation state, a write to each part
/// of an object wakes the guard that reads it, every way out of a statement
/// gives up what it took, and a loop in a statement, split or not, reads the
/// maps and the flag as they are at its one point.
#[test]
fn a_statement_beside_a_cancellation_keeps_every_part_on_every_way_out() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered(
            "cancellation_beside_parts.wf",
            lowering,
        ));
        for drivers in ["1", "4"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{lowering:?}, drivers {drivers}: {output:?}"
            );
            assert!(
                output.stderr.is_empty(),
                "{lowering:?}, drivers {drivers}: {output:?}"
            );
        }
    }
}

/// [SHARE-1, SHARE-2, SHARE-3] eight contexts adding to the entries under
/// eight keys of a state's map, and to the state's total in the same
/// statement, while two others hold all eight entries through a key set and
/// compare their sum with the total, reach the counts every order of their
/// statements gives, on one driver and on four. An entry not locked alone
/// loses increments (status 2), a statement that took its entries and the
/// total apart lets a reader see the sum and the total disagree (status 5),
/// and a count that did not hold the map whole miscounts (status 1).
#[test]
fn a_map_of_a_state_keeps_every_update() {
    runs("shared_maps.wf", &["1", "4"], 2);
}

/// Four contexts cover every logging/timing combination. Only the three
/// held writers advance metadata, while all four preserve their entry updates
/// and publish a sequence exactly on held writes. This checks the program's
/// results; lock timing itself is not observable from these final counts.
#[test]
fn conditional_metadata_keeps_only_held_commits() {
    runs("lock_on_use.wf", &["1", "4"], 2);
}

/// GET-like payload updates keep every increment on hits and never insert misses.
#[test]
fn map_payload_updates_preserve_absence() {
    runs("map_payload_updates.wf", &["1", "4"], 2);
}

/// [SHARE-1, SHARE-2] a shared map whose values are unit serves as a set of
/// byte-string keys: four contexts mark, unmark and test their own rows, then
/// a count, a scan and a clear see exactly the marked keys, on one driver and
/// on four. The entry's presence tag of `Option<unit>` is the only state the
/// runtime keeps, so a tag read at the wrong offset, width or empty value
/// would report a wrong membership (status 1 or 5), count (2), scan length
/// (3), scanned keys (4) or clear (6, 7).
#[test]
fn a_map_of_unit_values_holds_a_set_of_keys() {
    runs("unit_set.wf", &["1", "4"], 2);
}

/// A value read under a read-only whole-map hold must not lock its cell:
/// that hold's release only opens the map gate. The old lowering left the
/// first read's cell locked and the second read spun forever, so the shared
/// program harness's deadline fails this case even with one context/driver.
#[test]
fn whole_map_value_reads_release_before_the_next_statement() {
    runs("map_value_reads.wf", &["1"], 1);
}

/// [SHARE-3] guards that read entries of a map: four pairs pass values
/// through one entry each, a sender waiting for its entry to be empty and a
/// taker for it to hold a value, and two contexts wait on a guard reading an
/// entry and the state's closed flag together, on one driver and on four. A
/// guard that missed a write to the map it read would wait for ever, and a
/// value passed twice or lost leaves the total wrong (status 1).
#[test]
fn guards_on_map_entries_wake_on_every_write() {
    runs("map_watch.wf", &["1", "4"], 2);
}

/// [SHARE-2, REP-1] a guard that counts a map whose entries hold a clock is
/// false on the empty map, waits, and is woken by the insertion. On one
/// driver the first-in first-out launch queue runs the waiter before the
/// inserter, so the waiter registers its false guard and parks before the
/// write; the monitor's clock stands still, so no context yields first. The
/// one counted wake shows that wait: a guard first judged after the write
/// would register nothing and count none, and a write that woke no guard
/// would leave the program waiting until the harness's deadline.
#[test]
fn a_guard_that_counts_a_map_of_clocks_waits_for_the_insertion() {
    let source: &[u8] = include_bytes!(
        "../../../tests/conformance/cases/share2-run-guard-counts-entries-that-hold-a-clock.wf"
    );
    let llvm = sanitized(
        compile(
            &[SourceInput::new("clock_map_guard.wf", source)],
            CompilerLimits::default(),
        )
        .expect("the guard only counts the map's entries"),
    );
    let clock = "#include <stdint.h>\nuint64_t wf__monitor_clock_ns(void) { return 1; }\n";
    let program = build_program_with_guard_counters(&llvm, clock);
    let output = program.run_with_settings(None, &[("WF_DRIVERS", "1")]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    let woken = stderr
        .lines()
        .find_map(|line| line.strip_prefix("guard_counters,"))
        .and_then(|counters| counters.split(',').next());
    assert_eq!(
        woken,
        Some("1"),
        "the insertion wakes the parked guard once: {stderr}"
    );
}

/// [SHARE-3, WAIT-2] a statement that holds a map whole and writes only below
/// an entry's payload, or in a map that lies in an entry, wakes the guards on
/// the map as one that writes an entry does.
#[test]
fn guards_wake_on_writes_below_an_entry_of_a_map_held_whole() {
    runs("map_payload_wakes.wf", &["1", "4"], 2);
}

/// [SHARE-1, SHARE-3] a shared map exchanged with
/// another while other statements lock its entries one key at a time keeps
/// its entries' sum equal to the state's total, on one driver and on four. A
/// statement that locked the table it read before the replacement would add
/// to entries detached from the held map (status 1 or 3), and a hold whose
/// entries an exchange moved away still locked would leave the next
/// statement on those keys waiting for ever
/// (compiler/waiting-contexts/state-locks).
#[test]
fn a_map_swapped_whole_keeps_its_identity() {
    runs("map_resets.wf", &["1", "4"], 2);
}

/// [SHARE-1, PRE-2] a map's nodes, cells and drained storage are in the heap
/// reading, as are boxes, grown cells and key set storage.
#[test]
fn the_heap_reading_tracks_boxes_grown_cells_maps_and_key_sets() {
    // PRE-1: release returns a nonempty boxed window and its boxed element,
    // an empty window (whose header STOR-1 does not count), and a struct
    // owning two cells to the baseline.
    // STOR-1: status 15 catches counted empty headers, zero growth or
    // wrong growth extents (48 bytes for u64, 16 for zero-byte elements);
    // status 16 catches release imbalance after those owners leave scope.
    // PRE-2: the map's two waves distinguish newly carved and reused nodes.
    // A presized table avoids moves masking node deltas: on the unfixed
    // runtime insertion contributes zero bytes and exits with status 8.
    // Status 9 independently catches missing host-mapped cell accounting;
    // 11 catches retained free nodes, and 14 catches drain/drop imbalance.
    // SHARE-1: key_set_bytes includes unused capacity, insertion and scan
    // growth, and answers exactly the bytes explicit release returns. The
    // prior compiler refuses that operation; omitting growth from its answer
    // yields 29 or 33, and retaining a released grant yields 40 or 42.
    runs_lowered("memory_statistics.wf", HEAP_LOWERINGS, &["1"], 1);
}

/// A steady map's reserve goes on request: the release answers the bytes
/// the heap reading falls by, exactly, for a small map whose reserve is a
/// pool block larger than its cells, for a larger pooled one, and for one
/// whose cells are mapped from the host; a second release answers nothing,
/// and every entry stays [SHARE-1, PRE-2]. Exit codes 11 to 15, 21 to 25
/// and 31 to 35 name the failing check of each map.
#[test]
fn releasing_a_map_reserve_lowers_the_heap_reading_by_its_bytes() {
    runs_lowered("map_release_reserve.wf", HEAP_LOWERINGS, &["1"], 1);
}

/// [SHARE-1] a map whose values hold a meter gives back what it took.
#[test]
fn a_map_of_meters_leaves_the_heap_reading_as_it_was() {
    runs_lowered("map_meter_values.wf", HEAP_LOWERINGS, &["1"], 1);
}

/// [SHARE-3] the values a clear takes out of a map of a shared state are
/// released once the statement has given up every lock: an array's map,
/// directly and by a callee, a map inside an entry, locked alone and under a
/// whole hold, and two maps whose clears may run at the same time.
#[test]
fn cleared_values_are_released_after_the_statement() {
    runs("map_clears_late.wf", &["1", "4"], 2);
}

/// Values of the largest alignment, of three bytes beside a one-byte tag, and
/// enums whose representation a handler word may widen, in a map's entries.
#[test]
fn entries_keep_values_of_every_layout() {
    runs("map_narrow_values.wf", &["1"], 1);
    runs("map_handler_values.wf", &["1"], 1);
    runs("map_scan_handlers.wf", &["1"], 1);
}

/// [PAR-2] a loop that only reads entries of a map its statement holds is
/// split, and its fold is the sequential one on every worker count.
#[test]
fn a_split_read_fold_over_a_map_keeps_its_sum() {
    let program = build_program(&compile_program_lowered(
        "map_read_fold.wf",
        OverlapLowering::On,
    ));
    for workers in ["1", "4"] {
        let output = program.run_with_workers(Some(workers));
        assert_eq!(
            output.status.code(),
            Some(0),
            "workers {workers}: {output:?}"
        );
    }
}

/// [REF-2] a reference to an absent entry stays valid while other entries of
/// its map are written, also where the map lies in an entry that a parameter
/// reaches through a key set's entries.
#[test]
fn a_reference_into_a_map_below_entries_stays_on_its_entry() {
    runs("map_entries_inner_references.wf", &["1"], 1);
}

/// [REF-1, REF-2] a reference a loop rebinds to an entry names that entry in
/// the next round, whatever it named when the loop began.
#[test]
fn a_reference_rebound_to_an_entry_stays_on_it_in_the_next_round() {
    runs("map_references_rebound.wf", &["1"], 1);
}

/// [SHARE-2, SHARE-3] a named reference that only reads makes no entry where
/// the map may not be written, and a write below a payload leaves a later
/// write of the same absent entry its effect.
#[test]
fn absent_entries_are_read_without_a_write() {
    runs("map_absent_reads.wf", &["1"], 1);
}

/// [OP-11, OP-12, SET-1] the maps of a struct inside a state follow the
/// struct through an exchange, an in-place update and an assignment.
#[test]
fn maps_of_a_struct_inside_a_state_follow_its_value() {
    runs("map_nested_fields.wf", &["1"], 1);
}

/// [OP-11, SHARE-2] the library's hash map is the value of an entry of a map
/// field, changed in place there and released with it.
#[test]
fn a_library_hash_map_is_changed_inside_an_entry_of_a_map_field() {
    runs("map_hash_map_values.wf", &["1"], 1);
}

/// [PRE-1] a clear in no statement releases at once, after a statement that
/// cleared left its block early and while others wait for a false guard.
#[test]
fn a_clear_after_a_statement_was_left_releases_at_once() {
    runs_lowered("map_clears_leaving.wf", HEAP_LOWERINGS, &["1"], 2);
}

/// [PAR-1, PAR-2] reads of an owned map's entries, which may run at the same
/// time, see what the sequential program sees.
#[test]
fn reads_of_an_owned_map_agree_on_every_worker_count() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered("map_owned_reads.wf", lowering));
        for workers in ["1", "4"] {
            for round in 0..3 {
                let output = program.run_with_workers(Some(workers));
                assert_eq!(
                    output.status.code(),
                    Some(0),
                    "{lowering:?}, workers {workers}, round {round}: {output:?}"
                );
            }
        }
    }
}

/// [PAR-2, SHARE-2] a loop that forms and reads a key set's entries of an
/// owned map in each round is built by both lowerings and keeps its sum.
#[test]
fn a_fold_over_key_set_entries_of_an_owned_map_keeps_its_sum() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered("map_key_set_fold.wf", lowering));
        for workers in ["1", "4"] {
            let output = program.run_with_workers(Some(workers));
            assert_eq!(
                output.status.code(),
                Some(0),
                "{lowering:?}, workers {workers}: {output:?}"
            );
        }
    }
}

/// [PAR-2] a loop whose every round makes entries of one map keeps them all,
/// in an owned map and in one a statement holds whole. Any loop the lowering
/// splits is split here however little it does.
#[test]
fn a_loop_that_makes_entries_in_each_round_keeps_them_all() {
    let program = build_program(&compile_program_lowered(
        "map_loop_writes.wf",
        OverlapLowering::On,
    ));
    let output = program.run_with_settings(Some("4"), &[("WF_SPLIT_WORK", "1")]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// [SHARE-3] the values two clears take out at the same time, one perhaps on
/// another worker, are all released, and only after the statement.
#[test]
fn values_cleared_by_two_workers_are_released_after_the_statement() {
    let program = build_program(&compile_program_lowered(
        "map_clears_together.wf",
        OverlapLowering::On,
    ));
    for workers in ["1", "4"] {
        for round in 0..3 {
            let output = program.run_with_workers(Some(workers));
            assert_eq!(
                output.status.code(),
                Some(0),
                "workers {workers}, round {round}: {output:?}"
            );
        }
    }
}

/// [REF-4, SHARE-2] an absent entry of a map that is an element of a range is
/// made by every form that writes it.
#[test]
fn entries_of_a_map_in_a_range_are_made_where_they_are_written() {
    runs("map_range_elements.wf", &["1"], 1);
}

/// [PAR-1, SHARE-2] a call that reads all of a map, owned or held whole, never
/// runs beside a selection of its entries that writes, and gives what it gives
/// in source order beside one that reads.
#[test]
fn a_whole_map_read_beside_a_selection_counts_the_entries_before_it() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered(
            "map_reads_beside_selection.wf",
            lowering,
        ));
        let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", "2")];
        let output = program.run_with_settings(Some("4"), &settings);
        assert_eq!(output.status.code(), Some(0), "{lowering:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{lowering:?}: {output:?}");
    }
}

/// [PAR-2, SHARE-3] a loop in a statement that is split and whose rounds are
/// the first to use the maps reads both under the statement's locks: it never
/// sees another statement's writes of the two maps half done.
#[test]
fn split_reads_in_a_statement_see_no_write_half_done() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered(
            "map_split_reads_held.wf",
            lowering,
        ));
        for drivers in ["1", "2"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{lowering:?}, drivers {drivers}: {output:?}"
            );
        }
    }
}

/// [SHARE-3, PAR-2, WAIT-2] a split loop in one branch of a statement writes
/// under the statement's lock, which each way out of the statement gives up,
/// and what it wrote wakes a context that waits for it.
#[test]
fn split_writes_in_a_branch_of_a_statement_wake_what_waits_for_them() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_program_lowered(
            "map_split_writes_held.wf",
            lowering,
        ));
        for drivers in ["1", "2"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(
                output.status.code(),
                Some(0),
                "{lowering:?}, drivers {drivers}: {output:?}"
            );
        }
    }
}

/// [SHARE-2, SHARE-3, WAIT-2] statements that hold several cancellation
/// states beside one object, in several written orders and some of them twice,
/// see every state at one point while the states fire in turn, keep every
/// update and end; guards over several states wake on the last firing.
#[test]
fn several_cancellations_beside_an_object_are_held_at_one_point() {
    runs("cancellation_groups.wf", &["1", "4"], 2);
}
