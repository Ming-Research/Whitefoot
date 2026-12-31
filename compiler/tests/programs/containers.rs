use super::support::{
    build_program, build_program_with_driver_arguments, compile_sources,
    compile_sources_with_cli_parallel_defaults,
};
#[cfg(unix)]
use super::support::{build_program_with_driver, compile_program};

#[cfg(unix)]
fn dense_expected(words: usize, seed: u64, rounds: u64) -> u64 {
    let mut state = seed;
    let mut values = (0..words)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            state
        })
        .collect::<Vec<_>>();
    state = seed;
    for _ in 0..rounds {
        for value in &mut values {
            state = state
                .wrapping_mul(2_862_933_555_777_941_757)
                .wrapping_add(*value);
            *value = state;
        }
    }
    values.into_iter().fold(0_u64, |digest, value| {
        digest.wrapping_mul(1_099_511_628_211).wrapping_add(value)
    })
}

#[cfg(unix)]
#[test]
fn dense_scalar_and_record_updates_match_the_complete_sequence_digest() {
    let mut llvm = compile_program("containers/dense.wf").into_string();
    for name in ["scalar16", "scalar256", "wide16"] {
        let definition = format!("define i64 @wf_dense_{name}(");
        assert_eq!(llvm.matches(&definition).count(), 1);
    }
    for name in ["main", "wf__main_body"] {
        let definition = format!("define i32 @{name}(");
        assert_eq!(llvm.matches(&definition).count(), 1);
        llvm = llvm.replacen(&definition, &format!("define i32 @unused_{name}("), 1);
    }
    llvm.push_str("\ndeclare i32 @wf__main_body(i32, ptr)\n");
    let driver = r#"
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
extern uint64_t wf_dense_scalar16(uint64_t, uint64_t);
extern uint64_t wf_dense_scalar256(uint64_t, uint64_t);
extern uint64_t wf_dense_wide16(uint64_t, uint64_t);
extern int wf__floor_run(int, char **);
int wf__main_body(int argc, char **argv) {
    (void)argc; (void)argv;
    uint64_t (*kernels[])(uint64_t, uint64_t) = {
        wf_dense_scalar16, wf_dense_scalar256, wf_dense_wide16
    };
    const uint64_t rounds[] = {0, 1, 3, 4, 8};
    for (unsigned kernel = 0; kernel < 3; ++kernel)
        for (unsigned round = 0; round < 5; ++round)
            for (uint64_t at = 0; at < 12; ++at) {
                uint64_t seed = UINT64_C(7640891576956012809)
                    + at * UINT64_C(11400714819323198485);
                printf("%" PRIu64 "\n", kernels[kernel](seed, rounds[round]));
            }
    return 0;
}
int main(int argc, char **argv) { return wf__floor_run(argc, argv); }
"#;
    let program = build_program_with_driver(&llvm, Some(driver));
    let output = program.run_with_workers(Some("1"));
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let mut expected = String::new();
    for words in [16, 256, 64] {
        for rounds in [0, 1, 3, 4, 8] {
            for at in 0..12_u64 {
                let seed = 7_640_891_576_956_012_809_u64
                    .wrapping_add(at.wrapping_mul(11_400_714_819_323_198_485));
                expected.push_str(&format!("{}\n", dense_expected(words, seed, rounds)));
            }
        }
    }
    assert_eq!(output.stdout, expected.as_bytes());
}

#[cfg(unix)]
#[test]
fn maps_leaf_splits_pages_and_compact_owner_regressions_execute() {
    for name in [
        "hashmap",
        "ordered",
        "packed-page",
        "priority",
        "ordered-runtime-gap",
        "boxed-helper-gap",
        "shared-option-view",
    ] {
        let module = compile_program(&format!("containers/{name}.wf"));
        let output = super::support::compile_and_run(&module);
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert!(output.stdout.is_empty(), "{name}: {output:?}");
        assert!(output.stderr.is_empty(), "{name}: {output:?}");
    }
}

fn execute_container_program(
    name: &str,
    sources: &[(&str, &[u8])],
    expected_allocations: usize,
    expected_status: i32,
    check_observer_controls: bool,
) {
    let modes = [
        ("sequential", compile_sources(sources)),
        (
            "parallel",
            compile_sources_with_cli_parallel_defaults(sources),
        ),
    ];

    for (mode, llvm) in modes {
        execute_container_mode(
            name,
            mode,
            &llvm,
            expected_allocations,
            expected_status,
            check_observer_controls,
        );
    }
}

fn execute_container_mode(
    name: &str,
    mode: &str,
    llvm: &whitefoot::LlvmModule,
    expected_allocations: usize,
    expected_status: i32,
    check_observer_controls: bool,
) {
    let context = format!("{name}/{mode}");
    // Exercise ordinary deallocation as well as the observed image below:
    // the ledger quarantines released allocations to distinguish identities.
    let output = build_program(llvm).run_with_workers(None);
    assert_eq!(
        output.status.code(),
        Some(expected_status),
        "{context}: {output:?}"
    );
    assert!(output.stdout.is_empty(), "{context}: {output:?}");
    assert!(output.stderr.is_empty(), "{context}: {output:?}");

    assert!(
        llvm.contains("@wf__heap_take("),
        "{context}: missing allocator calls"
    );
    assert!(
        llvm.contains("@wf__heap_give("),
        "{context}: missing release calls"
    );
    assert_eq!(llvm.matches("define i32 @main(").count(), 1, "{context}");
    let observed = llvm
        .replace("@wf__heap_take(", "@wf_observe_allocate(")
        .replace("@wf__heap_give(", "@wf_observe_release(")
        // `grow` reallocates its block; the observer books it as a new allocation plus a release.
        .replace("@wf__heap_retake(", "@wf_observe_reallocate(")
        .replace("@main(", "@wf_fixture_main(");
    let observer =
        include_str!("../../../tests/programs/containers/container-allocation-observer.c");
    let observed_program = build_program_with_driver_arguments(
        &observed,
        Some(observer),
        &[
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-override-module",
        ],
    );
    let output = observed_program.run_with_workers(None);
    assert_eq!(
        output.status.code(),
        Some(expected_status),
        "{context}: {output:?}"
    );
    assert!(output.stderr.is_empty(), "{context}: {output:?}");
    assert_eq!(
        output.stdout,
        format!(
            "container allocation observer: {expected_allocations} events, each allocation released exactly once and each shared empty header released or grown\n"
        )
        .as_bytes(),
        "{context}: {output:?}"
    );

    if check_observer_controls && mode == "parallel" {
        // Reuse this native image for observer controls: simultaneous
        // registration and cross-worker release, then three independent
        // wrong ledgers. No extra WF compilation or C build is needed.
        let concurrent = observed_program.run_with_workers_and_arguments(None, &[b"concurrent"]);
        assert_eq!(concurrent.status.code(), Some(0), "{concurrent:?}");
        assert!(concurrent.stderr.is_empty(), "{concurrent:?}");
        assert_eq!(
            concurrent.stdout,
            b"container allocation observer: 32 events, each allocation released exactly once and each shared empty header released or grown\n"
        );
        for (argument, message) in [
            ("double-release", "allocation released twice"),
            ("wrong-size", "release size differs from allocation request"),
            (
                "foreign-release",
                "release did not return an allocated address",
            ),
            (
                "missing-release",
                "every allocation is released exactly once",
            ),
        ] {
            let output =
                observed_program.run_with_workers_and_arguments(None, &[argument.as_bytes()]);
            assert_eq!(output.status.code(), Some(1), "{argument}: {output:?}");
            assert_eq!(
                output.stderr,
                format!("container allocation observer: {message}\n").as_bytes(),
                "{argument}: {output:?}"
            );
        }
    }
}

#[test]
fn grow_vector_executes_and_releases_every_allocation_in_both_lowering_modes() {
    // The caller names std::collections::vector, which the compiler carries.
    let sources: [(&str, &[u8]); 1] = [(
        "containers/grow-vector-program.wf",
        include_bytes!("../../../tests/programs/containers/grow-vector-program.wf"),
    )];
    // 100 plus the lengths 2, 3, 0, 2 and 3 the program reads after its
    // appends, inserts and drain [MSR-1].
    execute_container_program("grow-vector", &sources, 25, 110, true);
}

#[test]
fn slab_operations_and_memberships_release_every_owner_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 2] = [
        (
            "containers/slab-membership-program.wf",
            include_bytes!("../../../tests/programs/containers/slab-membership-program.wf"),
        ),
        (
            "containers/slab-program.wf",
            include_bytes!("../../../tests/programs/containers/slab-program.wf"),
        ),
    ];
    // Original cases: seven backing/header events, nine operation payloads
    // (four affine and five nodrop), and three membership payloads: 19.
    // Growth adds four nodrop payload Boxes and seven backing/header events:
    // live tickets construct at two and grow to four; the free-list case does
    // the same; ceiling refusal retains one backing; empty-to-three growth
    // consumes one shared header and allocates one backing. Equal, smaller and
    // above-ceiling reserve requests allocate nothing. Total: 19 + 4 + 7 = 30.
    execute_container_program("slab", &sources, 30, 0, false);
}

#[test]
fn deque_wrap_rebase_and_consumption_release_every_owner_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/deque-program.wf",
        include_bytes!("../../../tests/programs/containers/deque-program.wf"),
    )];
    // Six scalar, two affine, three nodrop and two zero-sized backings;
    // three affine and five nodrop payloads. Every rebase creates a new backing.
    execute_container_program("deque", &sources, 21, 0, false);
}

#[test]
fn hash_map_operations_preserve_owned_pairs_sequentially() {
    hash_map_operations_preserve_owned_pairs(false);
}

#[test]
fn hash_map_operations_preserve_owned_pairs_in_parallel() {
    hash_map_operations_preserve_owned_pairs(true);
}

fn hash_map_operations_preserve_owned_pairs(parallel: bool) {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/hash-map-program.wf",
        include_bytes!("../../../tests/programs/containers/hash-map-program.wf"),
    )];
    // The observer counts every Box allocation, at any capacity (a capacity-0
    // Box shares the empty header and is counted at its release or first
    // growth). Each map allocates one backing at creation and one at every
    // rebuild. Map backings per case: scalars 4 (a map and its reserve and
    // rehash, a zero-ceiling map), wrapping 3 (rehash, reserve), cycle 2,
    // edit 1, owned 1 (two buckets already hold its ceiling of two), units 4
    // (zero buckets, then two, then four, and a rehash), growth 12 (capacity
    // 6 doubled and rebuilt at the same count, 3 doubled, two of capacity 12,
    // one doubled and one rebuilt at the same count, and a map at its ceiling
    // that insertion does not rebuild, shrunk 64 -> 32 by a removal and grown
    // back to 64), resumable scan 28 (16 -> 512 buckets under 300 insertions
    // and one rehash, cleared 512 -> 256 -> ... -> 8 -> 0 by removals, then
    // 0 -> 2 -> 4 -> 8 -> 16 under ten insertions; an empty map; 16 -> 1024
    // with insertions after part of a pass; a colliding map; a wrapping map).
    // With ten payload/query child Boxes and the Box returned by the borrowed
    // edit callback: 66. The shrink cases add 88: a million pairs 31 (an empty
    // header, 21 doublings 0 -> 2^21, nine halvings to 4096 buckets),
    // oscillation 2 (64, one shrink to 32), empty reuse 5 (32 -> 16 -> 8 -> 0,
    // then 0 -> 2), regrowth 7 (64 -> 32 -> 16 -> 8, then 16, 32, 64), the
    // owned shrink 32 (an empty header, its reserve to 64, shrinks to 32, 16
    // and 8, eighteen stored child Boxes and nine query Boxes) and the scan
    // shrink 11 (16 -> 1024 under 400 insertions, 1024 -> 64 by removals):
    // 154.
    let (mode, llvm) = if parallel {
        (
            "parallel",
            compile_sources_with_cli_parallel_defaults(&sources),
        )
    } else {
        ("sequential", compile_sources(&sources))
    };
    execute_container_mode("hash-map", mode, &llvm, 154, 0, false);
}

#[test]
fn hash_map_random_traces_match_the_model_and_the_shrink_policy_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/hash-map-model-program.wf",
        include_bytes!("../../../tests/programs/containers/hash-map-model-program.wf"),
    )];
    // Six seeded traces of puts, removals, lookups and one scan call before
    // each operation, checked against an array model and the growth and
    // shrink decisions (`design/decisions/library/containers/hash-map.md`).
    // Each map allocates one backing at creation and one at every rebuild,
    // including a release to zero buckets; the program sums the backings its
    // policy oracle predicts and fails unless the sum is this count.
    execute_container_program("hash-map-model", &sources, 288, 0, false);
}

#[test]
fn hash_map_scan_reports_every_member_of_a_million_under_churn_and_growth() {
    // Firn's witness for the resumable scan; the program checks coverage,
    // completion and mid-pass growth itself and exits nonzero on any miss.
    let sources: [(&str, &[u8]); 1] = [(
        "containers/hash-map-scan-witness.wf",
        include_bytes!("../../../tests/programs/containers/hash-map-scan-witness.wf"),
    )];
    let output = build_program(&compile_sources(&sources)).run_with_workers(None);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn priority_queue_orders_and_preserves_every_owner_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/priority-queue-program.wf",
        include_bytes!("../../../tests/programs/containers/priority-queue-program.wf"),
    )];
    // Twenty-three backings and forty payload Boxes. The independent source
    // oracle sorts a separate array and checks each owner identity. The native
    // ledger additionally observes actual releases, including growth, refused
    // owner retry, zero capacity and zero-sized u64-max logical capacity.
    execute_container_program("priority-queue", &sources, 63, 0, false);
}

#[test]
fn indexed_memberships_match_the_model_and_release_every_owner_sequentially() {
    indexed_memberships_match_the_model_and_release_every_owner(false);
}

#[test]
fn indexed_memberships_match_the_model_and_release_every_owner_in_parallel() {
    indexed_memberships_match_the_model_and_release_every_owner(true);
}

fn indexed_memberships_match_the_model_and_release_every_owner(parallel: bool) {
    let sources: [(&str, &[u8]); 2] = [
        (
            "containers/indexed-store.wf",
            include_bytes!("../../../tests/programs/containers/indexed-store.wf"),
        ),
        (
            "containers/indexed-membership-program.wf",
            include_bytes!("../../../tests/programs/containers/indexed-membership-program.wf"),
        ),
    ];
    // Four policy/payload traces each allocate six initial store backings,
    // eight index growth backings and fifteen payload Boxes: 116 total.
    // Capacity/refusal, retirement and zero capacity add nine backings;
    // direct indexed heapify adds one; the nodrop SlabEdit result adds one
    // backing and two payload Boxes. The source model independently checks
    // dictionary membership, sorted expiration and exact owner identities.
    // Shrinking adds three ID-map backings to each of the four traces: its
    // map holds eight IDs in 16 buckets until the final expiry, whose removals
    // shrink it to eight buckets at one ID and release it at none, and the
    // last attachment grows it again from none to two: 129 + 4 * 3 = 141.
    let (mode, llvm) = if parallel {
        (
            "parallel",
            compile_sources_with_cli_parallel_defaults(&sources),
        )
    } else {
        ("sequential", compile_sources(&sources))
    };
    execute_container_mode("indexed-membership", mode, &llvm, 141, 0, false);
}

#[test]
fn ordered_map_mutations_match_sorted_oracle_and_preserve_every_owner_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/ordered-map-program.wf",
        include_bytes!("../../../tests/programs/containers/ordered-map-program.wf"),
    )];
    // Twenty-two scalar nodes, six owning nodes, and seventy-five payload
    // Boxes. The additional owning map checks leaf and internal replacement
    // below its ceiling: three nodes and thirty-six payloads add 39 to the
    // original 64-allocation public mutation and traversal chain.
    execute_container_program("ordered-map", &sources, 103, 0, false);
}

#[test]
fn ordered_map_cursors_match_the_sorted_oracle_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/ordered-map-cursor-program.wf",
        include_bytes!("../../../tests/programs/containers/ordered-map-cursor-program.wf"),
    )];
    // Status 1 reports a cursor that disagrees with the arithmetic oracle,
    // 2 a pair count consumed at release other than the 656 left in the maps.
    for (mode, llvm) in [
        ("sequential", compile_sources(&sources)),
        (
            "parallel",
            compile_sources_with_cli_parallel_defaults(&sources),
        ),
    ] {
        let output = build_program(&llvm).run_with_workers(None);
        assert_eq!(output.status.code(), Some(0), "{mode}: {output:?}");
        assert!(output.stdout.is_empty(), "{mode}: {output:?}");
        assert!(output.stderr.is_empty(), "{mode}: {output:?}");
    }
}

/// Cursors on maps shaped by interleaved insertions and removals of
/// pseudo-random keys, where splits, borrows from either sibling, merges and
/// root contraction leave nodes of every size side by side, agree with a
/// membership-array oracle: the keys in ascending order, each rank the number
/// of smaller keys, and each seek the first or last key on its side of the
/// split the `ordered_map_seek` contract names, also for a probe that places
/// whole runs of keys at it across node boundaries.
#[test]
fn ordered_map_cursors_match_a_membership_oracle_after_random_churn_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/ordered-map-cursor-churn-program.wf",
        include_bytes!("../../../tests/programs/containers/ordered-map-cursor-churn-program.wf"),
    )];
    // Status 1 reports a cursor or a map report that disagrees with the
    // oracle, 2 a pair count consumed at release other than the oracle's.
    for (mode, llvm) in [
        ("sequential", compile_sources(&sources)),
        (
            "parallel",
            compile_sources_with_cli_parallel_defaults(&sources),
        ),
    ] {
        let output = build_program(&llvm).run_with_workers(None);
        assert_eq!(output.status.code(), Some(0), "{mode}: {output:?}");
        assert!(output.stdout.is_empty(), "{mode}: {output:?}");
        assert!(output.stderr.is_empty(), "{mode}: {output:?}");
    }
}

/// The ordered map's tree is private to `std::collections::ordered_map`
/// [MOD-5, MOD-6]: a client that reads the map's root link is refused, while
/// the same client reading the public length is accepted, so the refusal
/// names the representation and not the program around it.
#[test]
fn a_client_cannot_read_the_ordered_maps_tree() {
    let program = |read: &str| {
        format!(
            "fn main() -> status: std::process::ExitStatus pure {{\n  let map = std::collections::ordered_map::ordered_map_new::<u64, u64, 4>();\n  let observed = {read};\n  std::collections::ordered_map::ordered_map_free::<u64, u64, u64, fn drop_pair, 4>(map: move map, env: &observed);\n  return std::process::exit_status(code: 0_u8);\n}}\n\nfn drop_pair(env: &u64, key: u64, value: u64) -> result: unit pure {{\n  return unit;\n}}\n"
        )
    };
    let public = program("map.length");
    whitefoot::check(
        &[whitefoot::SourceInput::new(
            "ordered-length.wf",
            public.as_bytes(),
        )],
        whitefoot::CompilerLimits::default(),
    )
    .expect("the public length is readable");
    let private = program("map.root.len");
    let failure = whitefoot::check(
        &[whitefoot::SourceInput::new(
            "ordered-root.wf",
            private.as_bytes(),
        )],
        whitefoot::CompilerLimits::default(),
    )
    .expect_err("the root link is private to the library");
    assert_eq!(failure.rule_id(), Some("MOD-5"), "{failure:?}");
}

#[test]
fn clear_reuses_storage_and_releases_every_element_in_both_lowering_modes() {
    let sources: [(&str, &[u8]); 1] = [(
        "containers/clear-program.wf",
        include_bytes!("../../../tests/programs/containers/clear-program.wf"),
    )];
    // [OP-10] clear allocates nothing and refills reuse the kept storage, so
    // the 64 KiB byte buffer is one allocation; a clear that replaced its
    // storage, or a refill that allocated, adds an event. Each element Box is
    // released exactly once: by clear for the elements it ends, by scope
    // release for the refills; a clear that skipped its release walk leaves
    // the first boxes unreleased, and one that released twice is a double
    // release. Boxed Slots: one backing and 32 + 32 boxes. Wrapped boxed
    // Ring: one backing and six boxes. Boxed Paged of an 808-byte element,
    // B = 4 [OP-13]: the cell and three pages, and 10 + 10 boxes. With the
    // byte buffer: 1 + 65 + 7 + 24 = 97.
    execute_container_program("clear", &sources, 97, 0, false);
}
