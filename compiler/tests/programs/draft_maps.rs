//! Programs of the redesigned language that hold concurrent hash maps as
//! ordinary values, `tests/programs/next/`, compiled under the draft's rules.
//! Each returns 0, or a status that names what failed, as its `main`
//! describes. A program runs with the sequential lowering and with
//! every permitted overlap handed out, since a map must gain no permission by
//! being a value.

use whitefoot::OverlapLowering;

use super::support::{build_program, compile_draft_program};

const LOWERINGS: [OverlapLowering; 2] = [OverlapLowering::Off, OverlapLowering::On];

/// The lowerings a program that compares heap readings exactly runs with.
/// With every permitted overlap handed out the readings differ whether or not
/// a map is a value: `tests/programs/memory_statistics.wf` then ends with 1
/// under the active rules too.
const HEAP_LOWERINGS: [OverlapLowering; 2] = [OverlapLowering::Off, OverlapLowering::OnWithCallGrain];

/// Runs `next/<name>` `rounds` times on each of `drivers`, in both lowerings,
/// and requires status 0 and nothing on standard error.
fn runs(name: &str, drivers: &[&str], rounds: usize) {
    runs_lowered(name, LOWERINGS, drivers, rounds);
}

fn runs_lowered(name: &str, lowerings: [OverlapLowering; 2], drivers: &[&str], rounds: usize) {
    for lowering in lowerings {
        let program = build_program(&compile_draft_program(name, lowering));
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

/// [TYPE-12, SHARE-1] a map in every position the draft allows.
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
        let program = build_program(&compile_draft_program("cancellation_beside_parts.wf", lowering));
        for drivers in ["1", "4"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(output.status.code(), Some(0), "{lowering:?}, drivers {drivers}: {output:?}");
            assert!(output.stderr.is_empty(), "{lowering:?}, drivers {drivers}: {output:?}");
        }
    }
}

/// [SHARE-1, SHARE-2, SHARE-3] entry statements, statements over a key set and
/// whole-map counts of one state agree on every sum.
#[test]
fn maps_of_a_state_keep_every_update() {
    runs("shared_maps.wf", &["1", "4"], 2);
    runs("lock_on_use.wf", &["1", "4"], 2);
    runs("map_payload_updates.wf", &["1", "4"], 2);
    runs("unit_set.wf", &["1", "4"], 2);
}

/// A read-only hold of a whole map opens at its release.
#[test]
fn whole_map_value_reads_release_before_the_next_statement() {
    runs("map_value_reads.wf", &["1"], 1);
}

/// [SHARE-3] a guard that missed a write to the map or the flag it reads would
/// wait for ever.
#[test]
fn guards_on_map_entries_wake_on_every_write() {
    runs("map_watch.wf", &["1", "4"], 2);
}

/// [SHARE-3, WAIT-2] a statement that holds a map whole and writes only below
/// an entry's payload, or in a map that lies in an entry, wakes the guards on
/// the map as one that writes an entry does.
#[test]
fn guards_wake_on_writes_below_an_entry_of_a_map_held_whole() {
    runs("map_payload_wakes.wf", &["1", "4"], 2);
}

/// [SHARE-1, SHARE-3] a map swapped or exchanged whole while other statements
/// lock its entries keeps the entries' sum equal to the state's total.
#[test]
fn a_map_swapped_whole_keeps_its_identity() {
    runs("map_resets.wf", &["1", "4"], 2);
}

/// [SHARE-1, PRE-2] a map's nodes, cells and drained storage are in the heap
/// reading, and a release of its reserve lowers the reading by what it gives.
#[test]
fn the_heap_reading_tracks_maps_and_their_reserve() {
    runs_lowered("memory_statistics.wf", HEAP_LOWERINGS, &["1"], 1);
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
    let program = build_program(&compile_draft_program("map_read_fold.wf", OverlapLowering::On));
    for workers in ["1", "4"] {
        let output = program.run_with_workers(Some(workers));
        assert_eq!(output.status.code(), Some(0), "workers {workers}: {output:?}");
    }
}

/// [SHARE-3] `meta_commit_overlap.wf` where the table and the metadata are the
/// parts of one state, by the criterion of the active program's test.
#[test]
fn statements_on_different_keys_compute_together_until_the_metadata_part() {
    let build = |name| build_program(&compile_draft_program(name, OverlapLowering::Off));
    super::parallel::assert_overlap_until_the_meta_commit(
        &build("meta_commit_overlap.wf"),
        &build("meta_commit_held.wf"),
    );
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
        let program = build_program(&compile_draft_program("map_owned_reads.wf", lowering));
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
        let program = build_program(&compile_draft_program("map_key_set_fold.wf", lowering));
        for workers in ["1", "4"] {
            let output = program.run_with_workers(Some(workers));
            assert_eq!(output.status.code(), Some(0), "{lowering:?}, workers {workers}: {output:?}");
        }
    }
}

/// [PAR-2] a loop whose every round makes entries of one map keeps them all,
/// in an owned map and in one a statement holds whole. Any loop the lowering
/// splits is split here however little it does.
#[test]
fn a_loop_that_makes_entries_in_each_round_keeps_them_all() {
    let program = build_program(&compile_draft_program("map_loop_writes.wf", OverlapLowering::On));
    let output = program.run_with_settings(Some("4"), &[("WF_SPLIT_WORK", "1")]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// [SHARE-3] the values two clears take out at the same time, one perhaps on
/// another worker, are all released, and only after the statement.
#[test]
fn values_cleared_by_two_workers_are_released_after_the_statement() {
    let program = build_program(&compile_draft_program("map_clears_together.wf", OverlapLowering::On));
    for workers in ["1", "4"] {
        for round in 0..3 {
            let output = program.run_with_workers(Some(workers));
            assert_eq!(output.status.code(), Some(0), "workers {workers}, round {round}: {output:?}");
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
        let program = build_program(&compile_draft_program("map_reads_beside_selection.wf", lowering));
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
        let program = build_program(&compile_draft_program("map_split_reads_held.wf", lowering));
        for drivers in ["1", "2"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(output.status.code(), Some(0), "{lowering:?}, drivers {drivers}: {output:?}");
        }
    }
}

/// [SHARE-3, PAR-2, WAIT-2] a split loop in one branch of a statement writes
/// under the statement's lock, which each way out of the statement gives up,
/// and what it wrote wakes a context that waits for it.
#[test]
fn split_writes_in_a_branch_of_a_statement_wake_what_waits_for_them() {
    for lowering in LOWERINGS {
        let program = build_program(&compile_draft_program("map_split_writes_held.wf", lowering));
        for drivers in ["1", "2"] {
            let settings = [("WF_SPLIT_WORK", "1"), ("WF_DRIVERS", drivers)];
            let output = program.run_with_settings(Some("4"), &settings);
            assert_eq!(output.status.code(), Some(0), "{lowering:?}, drivers {drivers}: {output:?}");
        }
    }
}
