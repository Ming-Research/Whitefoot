//! The repairs of two places the new checker does not prove apart: two
//! arguments of a call [EFF-5], the two places of an exchange [OP-11], and a
//! reference used after a write or a call [REF-2].

use super::RepairPair;

/// The pairs both rule sets give, each by its own checker: the active run and
/// the draft run both judge them.
pub(super) const SEPARATIONS: &[RepairPair] = &[
    // [EFF-5, REF-4] two pages of one window.
    RepairPair {
        name: "two-pages.wf",
        rejected: br#"fn copy_first(from: &[u64], into: &[u64]) -> result: unit reads(from), writes(into) {
  if from^.len > 0_u64 {
    if into^.len > 0_u64 {
      set into^[0_u64] = from^[0_u64];
    }
  }
  return unit;
}

fn edit(p: &Paged<u64>, first: u64, second: u64) -> result: unit writes(p) contract {
  requires first < p^.pages.len;
  requires second < p^.pages.len;
} {
  copy_first(from: &p^.pages[first], into: &p^.pages[second]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  residual: p^.pages[first] and p^.pages[second] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[br#"fn copy_first(from: &[u64], into: &[u64]) -> result: unit reads(from), writes(into) {
  if from^.len > 0_u64 {
    if into^.len > 0_u64 {
      set into^[0_u64] = from^[0_u64];
    }
  }
  return unit;
}

fn edit(p: &Paged<u64>, first: u64, second: u64) -> result: unit writes(p) contract {
  requires first < p^.pages.len;
  requires second < p^.pages.len;
} {
  if first != second {
    copy_first(from: &p^.pages[first], into: &p^.pages[second]);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [OP-11] a place and what may lie below it.
    RepairPair {
        name: "swap-of-a-possible-ancestor.wf",
        rejected: br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 2>, i: u64, j: u64) -> result: unit writes(rows) {
  if i <= j {
    if j < 2_u64 {
      let parent = &rows^[j];
      match parent^.next {
        Some(value: child) => {
          swap(first: &rows^[i], second: &child^.inner);
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-11",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  source:           swap(first: &rows^[i], second: &child^.inner);\n",
            "\n  mechanical_fix: prove before the `swap` that the two positions are distinct, or exchange places that are equal or disjoint without an ancestor relation\n",
        ],
        repaired: &[br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 2>, i: u64, j: u64) -> result: unit writes(rows) {
  if i < j {
    if j < 2_u64 {
      let parent = &rows^[j];
      match parent^.next {
        Some(value: child) => {
          swap(first: &rows^[i], second: &child^.inner);
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-2] a write of an element that may be the reference's.
    RepairPair {
        name: "reference-after-an-element-is-written.wf",
        rejected: br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let kept = &cells^[i].value;
  set cells^[j] = Cell(value: 0_u64);
  return kept^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-2",
        sentences: &[
            "]: InvalidReferenceUse\n",
            "\n  binder: kept\n",
            "\n  event: a proper prefix of the reference's path was written\n",
            "\n  mechanical_fix: form the reference again after that event\n",
        ],
        repaired: &[br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  set cells^[j] = Cell(value: 0_u64);
  let kept = &cells^[i].value;
  return kept^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-2, OP-10] a call after which the reference's element may lie past
    // the window's length.
    RepairPair {
        name: "reference-after-its-window-shrinks.wf",
        rejected: br#"fn cut(window: &Slots<u64, 4>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 1_u64;
  ensures window^.len >= 1_u64;
} {
  let old = take_back(window: window);
  return unit;
}

fn probe(window: &Slots<u64, 4>, at: u64) -> result: u64 writes(window) contract {
  requires window^.len > 1_u64;
  requires at < window^.len;
} {
  let kept = &window^[at];
  cut(window: window);
  return kept^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-2",
        sentences: &[
            "]: InvalidReferenceUse\n",
            "\n  binder: kept\n",
            "\n  event: a call left the reference's captured window bound unproved\n",
            "\n  mechanical_fix: form the reference again after that event\n",
        ],
        repaired: &[br#"fn cut(window: &Slots<u64, 4>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 1_u64;
  ensures window^.len >= 1_u64;
} {
  let old = take_back(window: window);
  return unit;
}

fn probe(window: &Slots<u64, 4>, at: u64) -> result: u64 writes(window) contract {
  requires window^.len > 1_u64;
  requires at < window^.len;
} {
  cut(window: window);
  if at < window^.len {
    let kept = &window^[at];
    return kept^;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-2, SHARE-2] a write of a key set that may select the entries.
    RepairPair {
        name: "entries-after-a-key-set-is-written.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/ref2-neg-entries-after-a-key-set-at-an-unproved-position-is-written.wf"
        ),
        rule: "REF-2",
        sentences: &[
            "]: InvalidReferenceUse\n",
            "\n  event: a key set that selects the entries the reference goes through was written, moved out of or released\n",
            "\n  mechanical_fix: form the reference again after that event\n",
        ],
        repaired: &[br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, i: u64, j: u64) -> result: u64 reads(m), writes(sets) contract {
  requires i < sets^.len;
  requires j < sets^.len;
} {
  key_set_insert(keys: &sets^[j], key: &names[0_u64..1_u64]);
  let chosen = &sets^[i];
  let entries = &m^[chosen^];
  return entries^.len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];

/// The pairs that need places the active rules do not tell apart: those
/// selected by a value read from an element.
pub(super) const DRAFT_SEPARATIONS: &[RepairPair] = &[
    // [EFF-5, OWN-7] two elements selected by values read from elements.
    RepairPair {
        name: "draft-elements-selected-by-elements.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/eff5-neg-elements-selected-by-elements-not-proved-distinct.wf"
        ),
        rule: "EFF-5",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  source:       bump(first: &values^[chosen^[0_u64]], second: &values^[chosen^[1_u64]]);\n",
            "\n  residual: values^[chosen^[0_u64]] and values^[chosen^[1_u64]] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            include_bytes!("../../../../tests/conformance/next/cases/eff5-pos-elements-selected-by-distinct-elements.wf"),
            br#"fn bump(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(values: &Array<u64, 4>, chosen: &Array<u64, 2>) -> result: unit reads(chosen), writes(values) {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[1_u64] < 4_u64 {
      bump(first: &values^[0_u64], second: &values^[1_u64]);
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
    // [EFF-5, OP-11] a reference that names either of two elements, one
    // of them selected by a value read from an element and proved apart: the
    // rejection names the other, whichever is formed first.
    RepairPair {
        name: "draft-joined-argument-with-its-first-element-apart.wf",
        rejected: br#"fn bump(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(values: &Array<u64, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      let first = &values^[chosen^[0_u64]];
      if c {
        set first = &values^[i];
      }
      bump(first: first, second: &values^[j]);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  residual: values^[i] and values^[j] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[br#"fn bump(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(values: &Array<u64, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      if i != j {
        let first = &values^[chosen^[0_u64]];
        if c {
          set first = &values^[i];
        }
        bump(first: first, second: &values^[j]);
      }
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
        name: "draft-joined-argument-with-its-second-element-apart.wf",
        rejected: br#"fn bump(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(values: &Array<u64, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      let first = &values^[i];
      if c {
        set first = &values^[chosen^[0_u64]];
      }
      bump(first: first, second: &values^[j]);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  residual: values^[i] and values^[j] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[br#"fn bump(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(values: &Array<u64, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      if i != j {
        let first = &values^[i];
        if c {
          set first = &values^[chosen^[0_u64]];
        }
        bump(first: first, second: &values^[j]);
      }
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
        name: "draft-swap-of-a-joined-reference-with-its-first-element-apart.wf",
        rejected: br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(rows) contract {
  requires j < 4_u64;
} {
  if i <= j {
    if chosen^[0_u64] < 4_u64 {
      if chosen^[0_u64] != j {
        let parent = &rows^[j];
        match parent^.next {
          Some(value: child) => {
            let first = &rows^[chosen^[0_u64]];
            if c {
              set first = &rows^[i];
            }
            swap(first: first, second: &child^.inner);
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-11",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  residual: rows^[i] and rows^[j].next.Some.value.inner require their captured indices to be distinct\n",
            "\n  mechanical_fix: prove before the `swap` that the two positions are distinct, or exchange places that are equal or disjoint without an ancestor relation\n",
        ],
        repaired: &[br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(rows) contract {
  requires j < 4_u64;
} {
  if i < j {
    if chosen^[0_u64] < 4_u64 {
      if chosen^[0_u64] != j {
        let parent = &rows^[j];
        match parent^.next {
          Some(value: child) => {
            let first = &rows^[chosen^[0_u64]];
            if c {
              set first = &rows^[i];
            }
            swap(first: first, second: &child^.inner);
          }
          None() => {
          }
        }
      }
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
        name: "draft-swap-of-a-joined-reference-with-its-second-element-apart.wf",
        rejected: br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(rows) contract {
  requires j < 4_u64;
} {
  if i <= j {
    if chosen^[0_u64] < 4_u64 {
      if chosen^[0_u64] != j {
        let parent = &rows^[j];
        match parent^.next {
          Some(value: child) => {
            let first = &rows^[i];
            if c {
              set first = &rows^[chosen^[0_u64]];
            }
            swap(first: first, second: &child^.inner);
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "OP-11",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  residual: rows^[i] and rows^[j].next.Some.value.inner require their captured indices to be distinct\n",
            "\n  mechanical_fix: prove before the `swap` that the two positions are distinct, or exchange places that are equal or disjoint without an ancestor relation\n",
        ],
        repaired: &[br#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: unit reads(chosen), writes(rows) contract {
  requires j < 4_u64;
} {
  if i < j {
    if chosen^[0_u64] < 4_u64 {
      if chosen^[0_u64] != j {
        let parent = &rows^[j];
        match parent^.next {
          Some(value: child) => {
            let first = &rows^[i];
            if c {
              set first = &rows^[chosen^[0_u64]];
            }
            swap(first: first, second: &child^.inner);
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-2] a write of an element that may be the one a joined reference
    // names, whichever of its two elements was formed first.
    RepairPair {
        name: "draft-joined-reference-with-its-first-element-apart.wf",
        rejected: br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: u64 reads(chosen), writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      let kept = &cells^[chosen^[0_u64]].value;
      if c {
        set kept = &cells^[i].value;
      }
      set cells^[j] = Cell(value: 0_u64);
      return kept^;
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-2",
        sentences: &[
            "]: InvalidReferenceUse\n",
            "\n  binder: kept\n",
            "\n  event: a proper prefix of the reference's path was written\n",
            "\n  mechanical_fix: form the reference again after that event\n",
        ],
        repaired: &[br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: u64 reads(chosen), writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      set cells^[j] = Cell(value: 0_u64);
      let kept = &cells^[chosen^[0_u64]].value;
      if c {
        set kept = &cells^[i].value;
      }
      return kept^;
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-joined-reference-with-its-second-element-apart.wf",
        rejected: br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: u64 reads(chosen), writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      let kept = &cells^[i].value;
      if c {
        set kept = &cells^[chosen^[0_u64]].value;
      }
      set cells^[j] = Cell(value: 0_u64);
      return kept^;
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REF-2",
        sentences: &[
            "]: InvalidReferenceUse\n",
            "\n  binder: kept\n",
            "\n  event: a proper prefix of the reference's path was written\n",
            "\n  mechanical_fix: form the reference again after that event\n",
        ],
        repaired: &[br#"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, chosen: &Array<u64, 2>, i: u64, j: u64, c: Bool) -> result: u64 reads(chosen), writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  if chosen^[0_u64] < 4_u64 {
    if chosen^[0_u64] != j {
      set cells^[j] = Cell(value: 0_u64);
      let kept = &cells^[i].value;
      if c {
        set kept = &cells^[chosen^[0_u64]].value;
      }
      return kept^;
    }
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
