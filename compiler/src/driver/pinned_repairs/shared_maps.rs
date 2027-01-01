//! Atomic target and map-selection repairs under amendment S.
use super::RepairPair;
pub(super) const SHARED_MAPS: &[RepairPair] = &[
    RepairPair {
        name: "map-subscript-offset-not-a-key.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-map-subscript-offset-not-a-key-one-object.wf"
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
                "../../../../tests/conformance/cases/share-pos-map-whole-target-entries-over-set-one-object.wf"
            ),
        ],
    },
    RepairPair {
        name: "map-entries-place-not-borrowed.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/share-neg-map-entries-place-not-borrowed-one-object.wf"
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
            "]: AtomicGuardNotRepeatable\n",
            "\n  mechanical_fix: declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage; or move the call into the atomic block and test its result there if the statement need not wait for it; or, to wait for a time, wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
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
