//! The repairs the specification's shared-state rules print, pinned with the programs they produce:
//! an atomic statement names one target beside any targets on cancellation states, each a handle
//! place alone, and a map is an ordinary value.

use super::RepairPair;

pub(super) const SHARED_STATE: &[RepairPair] = &[
    RepairPair {
        name: "cancel-state-write.wf",
        rejected: br#"fn main(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    set s^.fired = True();
  }
  return unit;
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: ReadonlyWriteTarget\n",
            "\n  spelling: settling state outside its declaring module\n",
            "\n  mechanical_fix: read this state without writing or consuming it; to fire cancellation, call cancel_fire on the source outside the atomic statement\n",
        ],
        repaired: &[
            br#"fn main(h: Shared<std::time::CancelState>) -> result: unit pure waits {
  atomic s = &h {
    let seen = s^.fired;
  }
  return unit;
}
"#,
            include_bytes!(
                "../../../../tests/conformance/cases/cancel-guard-run-fired-before-entry.wf"
            ),
        ],
    },
    RepairPair {
        name: "atomic-guard-scan.wf",
        rejected: br#"fn finished(table: &ConcurrentHashMap<u8>) -> result: Bool reads(table) {
  let keys = key_set_new(capacity: 1_u64);
  let next = map_scan::<u8>(map: table, cursor: 0_u64, count: 1_u64, keys: &keys);
  return next == 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let empty = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move empty);
  atomic t = &store when finished(table: t) {
    return std::process::exit_status(code: 0_u8);
  }
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicGuardNotRepeatable\n",
            "\n  mechanical_fix: declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage; or move the call into the atomic block and test its result there if the statement need not wait for it; or, to wait for a time, wait for the time outside the guard: call `std::time::sleep_until` with the deadline before the statement, or spawn a context that sleeps until the deadline and then fires a cancellation source, and give the statement a target on that source's `cancel_state` whose `fired` the guard reads\n",
        ],
        repaired: &[br#"fn finished(table: &ConcurrentHashMap<u8>) -> result: Bool reads(table) {
  let keys = key_set_new(capacity: 1_u64);
  let next = map_scan::<u8>(map: table, cursor: 0_u64, count: 1_u64, keys: &keys);
  return next == 0_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let empty = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move empty);
  atomic t = &store {
    if finished(table: t) {
      return std::process::exit_status(code: 0_u8);
    }
    return std::process::exit_status(code: 1_u8);
  }
}
"#],
    },
    RepairPair {
        name: "atomic-second-target.wf",
        rejected: br#"fn main() -> status: std::process::ExitStatus pure waits {
  let first = shared_new::<u8>(value: 0_u8);
  let second = shared_new::<u8>(value: 0_u8);
  atomic a = &first, b = &second {
    set b^ = a^;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: name one target beside any targets on cancellation states: keep the parts that change together in the state of one shared object and reach each through the binding, such as `s^.m[k]` for an entry of a map the state holds in a field, or use the other object in an atomic statement of its own\n",
        ],
        repaired: &[
            br#"struct Pair {
  first: u8;
  second: u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let start = Pair(first: 0_u8, second: 0_u8);
  let state = shared_new::<Pair>(value: start);
  atomic both = &state {
    set both^.second = both^.first;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn main() -> status: std::process::ExitStatus pure waits {
  let first = shared_new::<u8>(value: 0_u8);
  let second = shared_new::<u8>(value: 0_u8);
  let carried = 0_u8;
  atomic a = &first {
    set carried = a^;
  }
  atomic b = &second {
    set b^ = carried;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            // The one target beside a target on a cancellation state.
            include_bytes!("../../../../tests/conformance/cases/cancel-guard-run-readiness.wf"),
        ],
    },
    RepairPair {
        name: "atomic-entry-target.wf",
        rejected: br#"const names: Array<u8, 1> =[97_u8];

fn bump(counts: Shared<ConcurrentHashMap<u8>>) -> result: unit pure waits {
  let name = &names[0_u64..1_u64];
  atomic slot = &counts[name] {
    set slot^ = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: name the handle alone, `s = &h`, and select entries in the guard or the block through the binding: `s^.m[k]` for the entry under a key of a map the state holds in a field, `&s^.m[keys]` for the entries under a key set, and `s^[k]` when the state is the map itself\n",
        ],
        repaired: &[br#"const names: Array<u8, 1> =[97_u8];

fn bump(counts: Shared<ConcurrentHashMap<u8>>) -> result: unit pure waits {
  let name = &names[0_u64..1_u64];
  atomic t = &counts {
    set t^[name] = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "atomic-key-set-target.wf",
        rejected: br#"fn fill(counts: Shared<ConcurrentHashMap<u8>>, keys: KeySet) -> result: unit pure waits {
  atomic entries = &counts[keys] {
    for @put (at in 0_u64..keys.len) {
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: name the handle alone, `s = &h`, and select entries in the guard or the block through the binding: `s^.m[k]` for the entry under a key of a map the state holds in a field, `&s^.m[keys]` for the entries under a key set, and `s^[k]` when the state is the map itself\n",
        ],
        repaired: &[br#"fn fill(counts: Shared<ConcurrentHashMap<u8>>, keys: KeySet) -> result: unit pure waits {
  atomic t = &counts {
    let entries = &t^[keys];
    for @put (at in 0_u64..keys.len) {
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "atomic-target-is-not-a-shared-handle.wf",
        rejected: br#"fn main() -> status: std::process::ExitStatus pure waits {
  let plain = 0_u8;
  atomic value = &plain {
    set value^ = 1_u8;
  }
  return std::process::exit_status(code: plain);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicTargetNotShared\n",
            "\n  mechanical_fix: name a place of type `Shared<T>` or `SharedRead<T>`: create the object with `shared_new` and give each context its own handle made with `shared_share`\n",
        ],
        repaired: &[br#"fn main() -> status: std::process::ExitStatus pure waits {
  let plain = shared_new::<u8>(value: 0_u8);
  let seen = 0_u8;
  atomic value = &plain {
    set value^ = 1_u8;
    set seen = value^;
  }
  return std::process::exit_status(code: seen);
}
"#],
    },
    RepairPair {
        name: "atomic-statement-inside-another.wf",
        rejected: br#"fn main() -> status: std::process::ExitStatus pure waits {
  let first = shared_new::<u8>(value: 0_u8);
  let second = shared_new::<u8>(value: 0_u8);
  atomic outer = &first {
    atomic inner = &second {
      set inner^ = outer^;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: WaitInsideAtomic\n",
            "\n  mechanical_fix: end the outer statement before starting the inner one, or keep both parts in the state of one shared object and update them in one statement\n",
        ],
        repaired: &[
            br#"fn main() -> status: std::process::ExitStatus pure waits {
  let first = shared_new::<u8>(value: 0_u8);
  let second = shared_new::<u8>(value: 0_u8);
  let carried = 0_u8;
  atomic outer = &first {
    set carried = outer^;
  }
  atomic inner = &second {
    set inner^ = carried;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Pair {
  outer: u8;
  inner: u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let start = Pair(outer: 0_u8, inner: 0_u8);
  let state = shared_new::<Pair>(value: start);
  atomic both = &state {
    set both^.inner = both^.outer;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "atomic-binding-unused.wf",
        rejected: br#"fn main() -> status: std::process::ExitStatus pure waits {
  let object = shared_new::<u8>(value: 0_u8);
  let count = 0_u8;
  atomic a = &object {
    set count = 1_u8;
  }
  return std::process::exit_status(code: count);
}
"#,
        rule: "SHARE-2",
        sentences: &[
            "]: AtomicBindingUnused\n",
            "\n  mechanical_fix: name the binding in the guard or the block, or remove its target, and the statement with its only target: a statement holds the state of each object it names, so a binding that nothing names holds one for nothing\n",
        ],
        repaired: &[
            br#"fn main() -> status: std::process::ExitStatus pure waits {
  let object = shared_new::<u8>(value: 0_u8);
  let count = 0_u8;
  atomic a = &object {
    set a^ = 1_u8;
    set count = 1_u8;
  }
  return std::process::exit_status(code: count);
}
"#,
            br#"fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "atomic-block-breaks-its-state-and-rebinds.wf",
        rejected: br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: unit pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  atomic a = &state {
    let top = a^.high;
    set a^.low = top;
    set a = &fresh;
    set a^.low = 0_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let initial = Ordered(low: 0_u64, high: 1_u64);
  let state = shared_new::<Ordered>(value: initial);
  update(state: move state);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  mechanical_fix: change what the block writes to the state it holds, so that `a^.low < a^.high` holds again before the block ends, and before the block rebinds that name, since a later write through it does not reach the state, or change the invariant\n",
        ],
        repaired: &[br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: unit pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  atomic a = &state {
    let top = a^.high;
    set a^.low = top;
    set a^.low = 0_u64;
    set a^.high = 1_u64;
    set a = &fresh;
    set a^.low = 0_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let initial = Ordered(low: 0_u64, high: 1_u64);
  let state = shared_new::<Ordered>(value: initial);
  update(state: move state);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // The state that owes the invariant is the second target's.
    RepairPair {
        name: "atomic-block-breaks-its-second-targets-state.wf",
        rejected: br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>, near: std::time::CancelWatch) -> stopped: Bool pure waits {
  let near_state = std::time::cancel_state(watch: &near);
  let stopped = False();
  atomic stop = &near_state, a = &state {
    set stopped = stop^.fired;
    let top = a^.high;
    set a^.low = top;
  }
  return stopped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  mechanical_fix: change what the block writes to the state it holds, so that `a^.low < a^.high` holds again before the block ends, or change the invariant\n",
        ],
        repaired: &[br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>, near: std::time::CancelWatch) -> stopped: Bool pure waits {
  let near_state = std::time::cancel_state(watch: &near);
  let stopped = False();
  atomic stop = &near_state, a = &state {
    set stopped = stop^.fired;
    let top = a^.high;
    set a^.low = top;
    set a^.low = 0_u64;
    set a^.high = 1_u64;
  }
  return stopped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // The same, its binding rebound.
    RepairPair {
        name: "atomic-block-breaks-its-second-targets-state-and-rebinds.wf",
        rejected: br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>, near: std::time::CancelWatch) -> stopped: Bool pure waits {
  let near_state = std::time::cancel_state(watch: &near);
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  let stopped = False();
  atomic stop = &near_state, a = &state {
    set stopped = stop^.fired;
    let top = a^.high;
    set a^.low = top;
    set a = &fresh;
    set a^.low = 0_u64;
  }
  return stopped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  mechanical_fix: change what the block writes to the state it holds, so that `a^.low < a^.high` holds again before the block ends, and before the block rebinds that name, since a later write through it does not reach the state, or change the invariant\n",
        ],
        repaired: &[br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>, near: std::time::CancelWatch) -> stopped: Bool pure waits {
  let near_state = std::time::cancel_state(watch: &near);
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  let stopped = False();
  atomic stop = &near_state, a = &state {
    set stopped = stop^.fired;
    let top = a^.high;
    set a^.low = top;
    set a^.low = 0_u64;
    set a^.high = 1_u64;
    set a = &fresh;
    set a^.low = 0_u64;
  }
  return stopped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "concurrent-map-constructed.wf",
        rejected: br#"fn make() -> result: ConcurrentHashMap<u8> pure {
  return ConcurrentHashMap<u8>();
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-2",
        sentences: &[
            "\n  mechanical_fix: replace this construction with `map_new::<V>(capacity: n)` [SHARE-1]\n",
        ],
        repaired: &[br#"fn make() -> result: ConcurrentHashMap<u8> pure {
  let made = map_new::<u8>(capacity: 1_u64);
  return move made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-4] the pair `share-neg-map-entries-as-a-range-one-object.wf` with the entries borrowed in the block.
    RepairPair {
        name: "map-entries-as-a-range.wf",
        rejected: br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let name = &names[0_u64..1_u64];
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: name);
  atomic t = &store {
    let entries = &t^[keys];
    let all = &entries^[0_u64..1_u64];
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-4",
        sentences: &[
            "\n  mechanical_fix: keyed entries are entries of a table, not a run of storage; reach them one at a time as `entries^[i]`\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let name = &names[0_u64..1_u64];
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: name);
  atomic t = &store {
    let entries = &t^[keys];
    for @each (i in 0_u64..keys.len) {
      set entries^[i] = Some<u8>(value: 1_u8);
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // [EFF-5] the pair `call-separation-atomic-entries-binder.wf` with the entries borrowed in the block, since a target names no entries.
    RepairPair {
        name: "call-separation-atomic-entries-borrow.wf",
        rejected: br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn run(store: &Shared<ConcurrentHashMap<Pair>>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(store), reads(keys) waits {
  if i == 7_u64 {
    return unit;
  }
  atomic t = &store^ {
    let es = &t^[keys^];
    if i < es^.len {
      if j < es^.len {
        match &es^[i] {
          Some(value: x) => {
            match &es^[j] {
              Some(value: y) => {
                copy_across(source: &x^.a, destination: &y^.a);
              }
              None() => {
              }
            }
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  run(store: &store, keys: &keys, i: 0_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  residual: t^[‹a value the program computes›][i].Some.value.a and t^[‹a value the program computes›][j].Some.value.a require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn run(store: &Shared<ConcurrentHashMap<Pair>>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(store), reads(keys) waits {
  if i == j {
    return unit;
  }
  atomic t = &store^ {
    let es = &t^[keys^];
    if i < es^.len {
      if j < es^.len {
        match &es^[i] {
          Some(value: x) => {
            match &es^[j] {
              Some(value: y) => {
                copy_across(source: &x^.a, destination: &y^.a);
              }
              None() => {
              }
            }
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  run(store: &store, keys: &keys, i: 0_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
