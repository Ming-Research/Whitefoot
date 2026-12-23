//! The rejections of a value whose type's invariant is not proved where the
//! value is owed whole [REL-3, REL-6], under the draft's rules: at a call, a
//! formation, an exit of the function and an edge that leaves an atomic
//! block. Each states the invariant over the name the value has at the site,
//! and its repair is pinned with the programs it produces.

use super::RepairPair;

pub(super) const DRAFT_TYPE_INVARIANTS: &[RepairPair] = &[
    // A call owes the invariant of the referent it is passed.
    RepairPair {
        name: "draft-call-hands-on-a-broken-value.wf",
        rejected: br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn look(index: &Index) -> result: u64 reads(index.value) {
  return index^.value;
}

fn pick(idx: Index, at: u64) -> result: u64 pure {
  set idx.value = at;
  let got = look(index: &idx);
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: idx.value < 16_u64\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at <= 15_u64;` to the function, so that each caller establishes it; or guard `look(index: &idx)` with `if at <= 15_u64 { ... }`, so that it is reached only where `idx.value < 16_u64` holds\n",
        ],
        repaired: &[
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn look(index: &Index) -> result: u64 reads(index.value) {
  return index^.value;
}

fn pick(idx: Index, at: u64) -> result: u64 pure {
  set idx.value = at;
  let got = 0_u64;
  if idx.value < 16_u64 {
    set got = look(index: &idx);
  }
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn look(index: &Index) -> result: u64 reads(index.value) {
  return index^.value;
}

fn pick(idx: Index, at: u64) -> result: u64 pure contract {
  requires at < 16_u64;
} {
  set idx.value = at;
  let got = look(index: &idx);
  return got;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // A formation owes the invariant of the value it forms.
    RepairPair {
        name: "draft-formation-breaks-its-invariant.wf",
        rejected: br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn make(at: u64) -> made: Index pure {
  let made = Index(value: at);
  return made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add `requires at <= 15_u64;` to the function, so that each caller establishes it; or guard `Index(value: at)` with `if at <= 15_u64 { ... }`, so that it is reached only where `at <= 15_u64` holds\n",
        ],
        repaired: &[
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn make(at: u64) -> made: Index pure contract {
  requires at <= 15_u64;
} {
  let made = Index(value: at);
  return made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn make(at: u64) -> made: Index pure {
  let made = Index(value: 0_u64);
  if at <= 15_u64 {
    set made = Index(value: at);
  }
  return made;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // An exit owes the invariant of the referent the function writes.
    RepairPair {
        name: "draft-exit-leaves-a-written-referent-broken.wf",
        rejected: br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn store(index: &Index) -> result: unit writes(index.value) {
  set index^.value = 16_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: index^.value < 16_u64\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `return unit;`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `index^.value < 16_u64` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn store(index: &Index) -> result: unit writes(index.value) {
  set index^.value = 15_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // An invariant of an element is stated for each element.
    RepairPair {
        name: "draft-exit-leaves-an-element-broken.wf",
        rejected: br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn store(items: &Slots<Index, 4>) -> result: unit writes(items) contract {
  requires 1_u64 <= items^.len;
} {
  set items^[0_u64].value = 16_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: forall each(k in 0_u64..items^.len): items^[k].value < 16_u64\n",
            "\n  mechanical_fix: change what reaches `return unit;`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `forall each(k in 0_u64..items^.len): items^[k].value < 16_u64` holds there, or change the operation or clause that poses it\n",
        ],
        repaired: &[
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

fn store(items: &Slots<Index, 4>) -> result: unit writes(items) contract {
  requires 1_u64 <= items^.len;
} {
  set items^[0_u64].value = 16_u64;
  set items^[0_u64].value = 15_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // Each edge that leaves an atomic block owes the invariants of the state.
    RepairPair {
        name: "draft-return-leaves-an-atomic-block-broken.wf",
        rejected: br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

struct State {
  first: Index;
  second: Index;
}

fn settle(state: Shared<State>, stop: Bool) -> result: unit pure waits {
  atomic s = &state {
    set s^.second.value = 16_u64;
    if stop {
      return unit;
    }
    set s^.second.value = 0_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: s^.second.value < 16_u64\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what the block writes to the state it holds, so that `s^.second.value < 16_u64` holds again before `return unit;` leaves the block, or change the invariant\n",
        ],
        repaired: &[
            br#"struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

struct State {
  first: Index;
  second: Index;
}

fn settle(state: Shared<State>, stop: Bool) -> result: unit pure waits {
  atomic s = &state {
    set s^.second.value = 16_u64;
    set s^.second.value = 0_u64;
    if stop {
      return unit;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
