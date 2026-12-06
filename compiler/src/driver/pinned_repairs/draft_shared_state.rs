//! The repairs the draft's shared-state rules print [`crate::RuleSet::Draft`],
//! pinned with the programs they produce and judged under those rules by a
//! run of their own: an atomic statement names one target, a handle place
//! alone, and a map is an ordinary value. The active pairs and their run stay
//! as they are.

use super::RepairPair;

pub(super) const DRAFT_SHARED_STATE: &[RepairPair] = &[
    RepairPair {
        name: "draft-atomic-second-target.wf",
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
            "\n  mechanical_fix: name one target: keep the parts that change together in the state of one shared object and reach each through the binding, such as `s^.m[k]` for an entry of a map the state holds in a field, or change the other object in an atomic statement of its own\n",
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
        ],
    },
    RepairPair {
        name: "draft-atomic-entry-target.wf",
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
        name: "draft-atomic-key-set-target.wf",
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
        name: "draft-atomic-target-is-not-a-shared-handle.wf",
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
        name: "draft-atomic-statement-inside-another.wf",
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
        name: "draft-atomic-binding-unused.wf",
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
            "\n  mechanical_fix: name the binding in the guard or the block, or remove the statement: a statement holds its object's state, so one that names nothing of it holds the state for nothing\n",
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
        name: "draft-atomic-block-rebinds-its-binding.wf",
        rejected: br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: u64 pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  let top = 0_u64;
  atomic a = &state {
    set top = a^.high;
    set a = &fresh;
    set a^.high = top;
  }
  return top;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let initial = Ordered(low: 0_u64, high: 1_u64);
  let state = shared_new::<Ordered>(value: initial);
  let top = update(state: move state);
  let code = cvt.wrap::<u64, u8>(top);
  return std::process::exit_status(code: code);
}
"#,
        rule: "TYPE-11",
        sentences: &[
            "]: UndischargedTypeInvariant\n",
            "\n  mechanical_fix: `a^.low < a^.high` is not proved where the block leaves the object's state, because the `set` on line 12 rebinds `a` and no place names the state after it: keep `a` bound to the state, and name the other value through a reference variable of its own\n",
        ],
        repaired: &[br#"struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: u64 pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  let top = 0_u64;
  atomic a = &state {
    set top = a^.high;
    let other = &fresh;
    set other^.high = top;
  }
  return top;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let initial = Ordered(low: 0_u64, high: 1_u64);
  let state = shared_new::<Ordered>(value: initial);
  let top = update(state: move state);
  let code = cvt.wrap::<u64, u8>(top);
  return std::process::exit_status(code: code);
}
"#],
    },
    RepairPair {
        name: "draft-concurrent-map-constructed.wf",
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
    RepairPair {
        name: "draft-concurrent-map-taken-apart.wf",
        rejected: br#"fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let count = 0_u64;
  atomic state = &store {
    let ConcurrentHashMap() = move state^;
  }
  let code = cvt.wrap::<u64, u8>(count);
  return std::process::exit_status(code: code);
}
"#,
        rule: "TYPE-2",
        sentences: &[
            "\n  mechanical_fix: a map has no fields to take apart: remove this destructuring statement and reach the map's entries through its subscripts `t[k]` [SHARE-1, OP-4]\n",
        ],
        repaired: &[br#"fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 0_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let count = 0_u64;
  atomic state = &store {
    set count = map_count::<u8>(map: state);
  }
  let code = cvt.wrap::<u64, u8>(count);
  return std::process::exit_status(code: code);
}
"#],
    },
];

/// Each draft pair is carried out by its programs under the draft's rules
/// [DIAG-1].
#[test]
fn each_draft_repair_is_carried_out_by_its_programs() {
    super::harness::assert_draft_pairs_carry_out_their_repairs();
}
