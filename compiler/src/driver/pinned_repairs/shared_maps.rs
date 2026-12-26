//! Atomic target and map-selection repairs under amendment S.
use super::RepairPair;
pub(super) const SHARED_MAPS: &[RepairPair] = &[
    RepairPair {
        name: "map-placement-field.wf",
        rejected: include_bytes!("../../../../tests/conformance/cases/type9-neg-map-field.wf"),
        rule: "TYPE-9",
        sentences: &[
            "]: InvalidRestrictedTypePlacement\n",
            "\n  mechanical_fix: a `ConcurrentHashMap<V>` is only ever the state of a shared object: write `Shared<ConcurrentHashMap<V>>`, made by `shared_map_new::<V>(capacity: n)`, and reach the map through an atomic target; a callee takes `&ConcurrentHashMap<V>`\n",
        ],
        repaired: &[include_bytes!(
            "../../../../tests/conformance/cases/share-pos-map-entry-beside-an-object.wf"
        )],
    },
    RepairPair {
        name: "map-placement-type-argument.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/type9-neg-map-type-argument-in-a-result.wf"
        ),
        rule: "TYPE-9",
        sentences: &[
            "]: InvalidRestrictedTypePlacement\n",
            "\n  mechanical_fix: this type argument would place `ConcurrentHashMap<u8>` as an inline value; make a shared map with `shared_map_new::<V>(capacity: n)`, and pass its handle `Shared<ConcurrentHashMap<V>>` or a reference `&ConcurrentHashMap<V>` instead\n",
        ],
        repaired: &[include_bytes!(
            "../../../../tests/conformance/cases/type9-pos-map-type-argument-behind-a-handle.wf"
        )],
    },
    RepairPair {
        name: "map-key-set-moved.wf",
        rejected: include_bytes!("../../../../tests/conformance/cases/share-neg-map-key-moved.wf"),
        rule: "SHARE-2",
        sentences: &[
            "\n  mechanical_fix: name the key set without `move`: the statement reads it when it begins and the binding over it stays valid while the set is not written\n",
        ],
        repaired: &[include_bytes!(
            "../../../../tests/conformance/cases/share-pos-map-key-set-entries.wf"
        )],
    },
    RepairPair {
        name: "map-mixed-entry-and-whole.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-target-handle-twice.wf"
        ),
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: hold a handle whole once, or name its entries with entry and key-set targets\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let name = &names[0_u64..1_u64];
  let second = &names[1_u64..2_u64];
  let n = 0_u64;
  atomic t = &store {
    set t^[name] = Some<u8>(value: 1_u8);
    set n = map_count::<u8>(map: t);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            include_bytes!(
                "../../../../tests/conformance/cases/share-pos-map-two-keys-one-entry.wf"
            ),
        ],
    },
    RepairPair {
        name: "indexed-handle-places-possibly-equal.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-indexed-handle-places-possibly-equal.wf"
        ),
        rule: "SHARE-2",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  mechanical_fix: prove before the statement that the positions of the two handle places are distinct, such as by a `requires` clause or an `if` around the statement, or hold the second handle in an atomic statement of its own\n",
        ],
        repaired: &[
            include_bytes!(
                "../../../../tests/conformance/cases/share-pos-indexed-handle-places-proved-apart.wf"
            ),
            br#"fn pour(shards: &Array<Shared<u64>, 4>, from: u64, into: u64) -> result: unit reads(shards) waits contract {
  requires from < 4_u64;
  requires into < 4_u64;
} {
  if from != into {
    atomic source = &shards^[from], target = &shards^[into] {
      set target^ = target^ +wrap source^;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn pour(shards: &Array<Shared<u64>, 4>, from: u64, into: u64) -> result: unit reads(shards) waits contract {
  requires from < 4_u64;
  requires into < 4_u64;
} {
  let poured = 0_u64;
  atomic source = &shards^[from] {
    set poured = source^;
  }
  atomic target = &shards^[into] {
    set target^ = target^ +wrap poured;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "indexed-handle-places-range-reference-possibly-equal.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-indexed-handle-places-range-reference-possibly-equal.wf"
        ),
        rule: "SHARE-2",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  mechanical_fix: prove before the statement that the positions of the two handle places are distinct, such as by a `requires` clause or an `if` around the statement, or hold the second handle in an atomic statement of its own\n",
        ],
        repaired: &[
            include_bytes!(
                "../../../../tests/conformance/cases/share-pos-indexed-handle-places-range-reference-proved-apart.wf"
            ),
            br#"fn pour(shards: &[Shared<u64>], from: u64, into: u64) -> result: unit reads(shards) waits contract {
  requires from < shards^.len;
  requires into < shards^.len;
} {
  let poured = 0_u64;
  atomic source = &shards^[from] {
    set poured = source^;
  }
  atomic target = &shards^[into] {
    set target^ = target^ +wrap poured;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "indexed-handle-places-same-index.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-indexed-handle-places-same-index.wf"
        ),
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: hold a handle whole once, or name its entries with entry and key-set targets\n",
        ],
        repaired: &[br#"fn pour(shards: &Array<Shared<u64>, 4>, slot: u64) -> result: unit reads(shards) waits contract {
  requires slot < 4_u64;
} {
  atomic kept = &shards^[slot] {
    set kept^ = kept^ +wrap kept^;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "map-whole-target-unused.wf",
        rejected: include_bytes!("../../../../tests/conformance/cases/share-neg-target-unused.wf"),
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicBindingUnused\n",
            "\n  mechanical_fix: remove the target, or the whole statement when no target is used; a statement holds what its targets name, so a target nothing uses holds a state or entries for nothing\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let tally = shared_new::<u8>(value: 0_u8);
  let name = &names[0_u64..1_u64];
  let second = &names[1_u64..2_u64];
  let n = 0_u64;
  atomic c = &tally {
    set c^ = 1_u8;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "map-subscript-offset-not-a-key.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-map-subscript-offset-not-a-key.wf"
        ),
        rule: "OP-4",
        sentences: &[
            "]: TableOffsetNotKey\n",
            "\n  mechanical_fix: index a map by a key, a `&[u8]` range such as `&bytes[start..end]`, or borrow the entries under a `KeySet` as `&t^[keys]`\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let name = &names[0_u64..1_u64];
  let second = &names[1_u64..2_u64];
  let n = 0_u64;
  atomic t = &store {
    set t^[name] = Some<u8>(value: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            include_bytes!(
                "../../../../tests/conformance/cases/share-pos-map-whole-target-entries-over-set.wf"
            ),
        ],
    },
    RepairPair {
        name: "map-entries-place-not-borrowed.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-map-entries-place-not-borrowed.wf"
        ),
        rule: "OP-4",
        sentences: &[
            "]: TableEntriesNotBorrowed\n",
            "\n  mechanical_fix: write `&t^[keys]`: the entries under a key set are reached only as a reference of kind `&Entries<V>`\n",
        ],
        repaired: &[br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let name = &names[0_u64..1_u64];
  let second = &names[1_u64..2_u64];
  let n = 0_u64;
  let keys = key_set_new(capacity: 0_u64);
  atomic t = &store {
    let x = &t^[keys];
  }
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "atomic-guard-reads-wall-clock.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-guard-reads-wall-clock.wf"
        ),
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicGuardReadsSelfChanging\n",
            "\n  mechanical_fix: wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[
            br#"struct Progress {
  n: u64;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, clock: clock, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let start = std::time::now(clock: &clock);
  let deadline = std::time::instant_after(instant: start, nanoseconds: 1000000_u64);
  let never = std::time::cancel_never();
  std::time::sleep_until(deadline: deadline, cancel: &never);
  std::time::close_cancel_watch(watch: move never);
  let initial = Progress(n: 0_u64);
  let state = shared_new::<Progress>(value: initial);
  atomic g = &state {
    set g^.n = 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            include_bytes!(
                "../../../../tests/conformance/cases/share-run-guard-deadline-through-a-cancel-watch.wf"
            ),
        ],
    },
];
