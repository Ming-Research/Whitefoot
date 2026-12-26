//! The rejections of a value whose type's invariant is not proved where the
//! value is owed whole [REL-3, REL-6], under the draft's rules: at a call, a
//! formation, a constant's included, an exit of the function and an edge that
//! leaves an atomic block; and of a read of the invariant itself that is not
//! proved at the type's declaration. One owed at a site states the invariant
//! over the name the value has there, or over a constant's own values. Each
//! repair is pinned with the programs it produces.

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
    // A const item holds no guard or step, so its rejection offers its values
    // and its type alone, each carried out here.
    RepairPair {
        name: "draft-constant-breaks-its-invariant.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/inv2-neg-a-constant-owes-an-invariant-over-a-sum.wf"
        ),
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: `2_u64 + 2_u64 == 5_u64` is false for the field values this constant writes: write values that satisfy it, or declare the constant with a struct that states no such invariant\n",
        ],
        repaired: &[
            br#"struct Split {
  whole: u64;
  left: u64;
  right: u64;
  invariant adds(s): s.left + s.right == s.whole;
}

const it: Split = Split(whole: 5_u64, left: 2_u64, right: 3_u64);

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Split {
  whole: u64;
  left: u64;
  right: u64;
}

const it: Split = Split(whole: 5_u64, left: 2_u64, right: 2_u64);

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // The derivation gives a range clause no counterexample, so the sentence
    // says that it is not proved.
    RepairPair {
        name: "draft-constant-breaks-its-range-invariant.wf",
        rejected: br#"struct Filled {
  cells: Array<u64, 3>;
  most: u64;
  invariant(f): forall under(k in 0_u64..f^.cells.len): f^.cells[k] <= f^.most;
}

const it: Filled = Filled(cells:[1_u64, 5_u64, 3_u64], most: 4_u64);

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: forall under(k in 0_u64..‹the argument [1_u64, 5_u64, 3_u64]›.len): ‹the argument [1_u64, 5_u64, 3_u64]›[k] <= 4_u64 is not proved for the field values this constant writes: write values it follows from, or declare the constant with a struct that states no such invariant\n",
        ],
        repaired: &[
            br#"struct Filled {
  cells: Array<u64, 3>;
  most: u64;
  invariant(f): forall under(k in 0_u64..f^.cells.len): f^.cells[k] <= f^.most;
}

const it: Filled = Filled(cells:[1_u64, 5_u64, 3_u64], most: 5_u64);

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Filled {
  cells: Array<u64, 3>;
  most: u64;
}

const it: Filled = Filled(cells:[1_u64, 5_u64, 3_u64], most: 4_u64);

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // A type invariant owes what it reads at the type's declaration [REL-4].
    RepairPair {
        name: "draft-type-invariant-subscript-unbounded.wf",
        rejected: br#"const table: Array<u64, 4> =[2_u64, 5_u64, 7_u64, 9_u64];

struct Low {
  value: u64;
  at: u64;
  invariant low(v): v.value <= table[v.at];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  instance: v.at < table.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add an invariant that states `v.at < table.len` to the type ahead of the invariant that contains `table[v.at]`, so that every value of the type satisfies it\n",
        ],
        repaired: &[
            br#"const table: Array<u64, 4> =[2_u64, 5_u64, 7_u64, 9_u64];

struct Low {
  value: u64;
  at: u64;
  invariant inside(v): v.at < table.len;
  invariant low(v): v.value <= table[v.at];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // The same, where a later invariant gives the bound.
    RepairPair {
        name: "draft-type-invariant-subscript-bounded-later.wf",
        rejected: br#"const table: Array<u64, 4> =[2_u64, 5_u64, 7_u64, 9_u64];

struct Low {
  value: u64;
  at: u64;
  invariant low(v): v.value <= table[v.at];
  invariant inside(v): v.at < table.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  mechanical_fix: move the invariant that states `v.at < table.len` ahead of the invariant that contains `table[v.at]`: it already gives `v.at < table.len`\n",
        ],
        repaired: &[
            br#"const table: Array<u64, 4> =[2_u64, 5_u64, 7_u64, 9_u64];

struct Low {
  value: u64;
  at: u64;
  invariant inside(v): v.at < table.len;
  invariant low(v): v.value <= table[v.at];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // The same of a read in a range invariant's own range.
    RepairPair {
        name: "draft-type-invariant-range-end-unbounded.wf",
        rejected: br#"struct Rows {
  rows: Slots<Slots<u8, 8>, 4>;
  cells: Array<u8, 8>;
  at: u64;
  invariant(f): forall small(k in 0_u64..f^.rows[f^.at].len): f^.cells[k] <= 3_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  place: TypeInvariant\n",
            "\n  atom: f^.at < f^.rows.len\n",
            "\n  disposition: Unproved\n",
            "\n  mechanical_fix: add an invariant that states `f.at < f.rows.len` to the type ahead of the invariant that contains `invariant(f): forall small(k in 0_u64..f^.rows[f^.at].len): f^.cells[k] <= 3_u8;`, so that every value of the type satisfies it\n",
        ],
        repaired: &[
            br#"struct Rows {
  rows: Slots<Slots<u8, 8>, 4>;
  cells: Array<u8, 8>;
  at: u64;
  invariant inside(f): f.at < f.rows.len;
  invariant(f): forall small(k in 0_u64..f^.rows[f^.at].len): f^.cells[k] <= 3_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
