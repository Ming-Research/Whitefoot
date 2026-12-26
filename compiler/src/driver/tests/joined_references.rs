//! Rejections of references that joined arms formed, where the first arm
//! passes and a later one fails. Each accepted program and its rejected
//! neighbor differ in one place, and the rejection is pinned whole: the
//! judgment reads every arm, and names the arm that fails.

use super::{CompilerLimits, check};
use crate::SourceInput;

struct Joined {
    name: &'static str,
    source: &'static str,
    /// What makes the accepted `source` fail, as the text replaced and its
    /// replacement; `None` where `source` itself is rejected.
    failing: Option<(&'static str, &'static str)>,
    rejection: &'static str,
}

const JOINED: &[Joined] = &[
    // [REF-2] a call writes above the place of the second arm.
    Joined {
        name: "ref2-fields.wf",
        source: r#"struct Cell {
  a: u64;
  b: u64;
}

struct Row {
  left: Cell;
  right: Cell;
  other: Cell;
}

fn reset(cell: &Cell) -> result: unit writes(cell) {
  set cell^.a = 0_u64;
  return unit;
}

fn keep(row: &Row, n: u64) -> result: unit writes(row) {
  let chosen = &row^.left.a;
  let other = &row^.right.a;
  if n > 0_u64 {
    set chosen = other;
  }
  reset(cell: &row^.other);
  set chosen^ = 1_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("&row^.other", "&row^.right")),
        rejection: r#"ref2-fields.wf:24:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = 1_u64;
  marker:       ^^^^^^^
  binder: chosen
  event: a call wrote a proper prefix of the reference's path
  mechanical_fix: form the reference again after that event"#,
    },
    // [REF-2] a call writes an element no proof keeps from the second arm's.
    Joined {
        name: "ref2-indices.wf",
        source: r#"struct Cell {
  a: u64;
  b: u64;
}

fn reset(cell: &Cell) -> result: unit writes(cell) {
  set cell^.a = 0_u64;
  return unit;
}

fn keep(cells: &Array<Cell, 4>, n: u64, i: u64, j: u64, k: u64) -> result: unit writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires k < 4_u64;
  requires i != k;
  requires j != k;
} {
  let chosen = &cells^[i].a;
  let other = &cells^[j].a;
  if n > 0_u64 {
    set chosen = other;
  }
  reset(cell: &cells^[k]);
  set chosen^ = 1_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("  requires j != k;\n", "")),
        rejection: r#"ref2-indices.wf:23:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = 1_u64;
  marker:       ^^^^^^^
  binder: chosen
  event: a call wrote a proper prefix of the reference's path
  mechanical_fix: form the reference again after that event"#,
    },
    // [REF-2] one arm names a loop's own local, and the write is at the loop's index.
    Joined {
        name: "ref2-local.wf",
        source: r#"struct Cell {
  a: u64;
  b: u64;
}

fn reset(cell: &Cell) -> result: unit writes(cell) {
  set cell^.a = 0_u64;
  return unit;
}

fn walk(cells: &Array<Cell, 4>, n: u64, i: u64) -> result: unit writes(cells) contract {
  requires i < 4_u64;
} {
  for (at in 0_u64..4_u64) {
    let spare = Cell(a: 0_u64, b: 0_u64);
    let chosen = &cells^[i].a;
    if at > n {
      set chosen = &spare.a;
    }
    let k = at;
    if k != i {
      reset(cell: &cells^[k]);
      set chosen^ = 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("k != i", "k != n")),
        rejection: r#"ref2-local.wf:23:11: error[REF-2]: InvalidReferenceUse
  source:       set chosen^ = 1_u64;
  marker:           ^^^^^^^
  binder: chosen
  event: a call wrote a proper prefix of the reference's path
  mechanical_fix: form the reference again after that event"#,
    },
    // [OP-10] a call shortens the window, and the second arm's slot may be past its end.
    Joined {
        name: "op10-window.wf",
        source: r#"fn trim(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {
  requires 2_u64 < window^.len;
  ensures window^.len >= 2_u64;
} {
  let last = take_back(window: window);
  return unit;
}

fn shrink(window: &Slots<u64, 8>, n: u64, i: u64, j: u64) -> result: unit writes(window) contract {
  requires 2_u64 < window^.len;
  requires i < 1_u64;
  requires j < 2_u64;
} {
  let chosen = &window^[i];
  let other = &window^[j];
  if n > 0_u64 {
    set chosen = other;
  }
  trim(window: window);
  set chosen^ = 1_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("j < 2_u64", "j < 3_u64")),
        rejection: r#"op10-window.wf:20:7: error[REF-2]: InvalidReferenceUse
  source:   set chosen^ = 1_u64;
  marker:       ^^^^^^^
  binder: chosen
  event: a call left the reference's captured window bound unproved
  mechanical_fix: form the reference again after that event"#,
    },
    // [EFF-2] the row leaves out what the second arm names.
    Joined {
        name: "eff2-row.wf",
        source: r#"struct Cell {
  a: u64;
  b: u64;
}

struct Row {
  left: Cell;
  right: Cell;
  other: Cell;
}

fn bump(value: &u64) -> result: unit writes(value) {
  set value^ = 1_u64;
  return unit;
}

fn store(row: &Row, n: u64) -> result: unit writes(row.left), writes(row.right) {
  let chosen = &row^.left.a;
  let other = &row^.right.a;
  if n > 0_u64 {
    set chosen = other;
  }
  bump(value: chosen);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("writes(row.left), writes(row.right)", "writes(row.left)")),
        rejection: r#"eff2-row.wf:17:45: error[EFF-2]: EffectMismatch
  source: fn store(row: &Row, n: u64) -> result: unit writes(row.left) {
  marker:                                             ^^^^^^^^^^^^^^^^
  expected_row: writes(row.left.a), writes(row.right.a)
  found_row: writes(row.left)
  missing: ["writes(row.right.a)"]
  extra: []
  mechanical_fix: declare the row as `writes(row.left.a), writes(row.right.a)`, which covers every access the body makes and no other"#,
    },
    // [EFF-5] the second arm is the other argument's place.
    Joined {
        name: "eff5-fields.wf",
        source: r#"struct Cell {
  a: u64;
  b: u64;
}

struct Row {
  left: Cell;
  right: Cell;
  other: Cell;
}

fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn both(row: &Row, n: u64) -> result: unit writes(row) {
  let chosen = &row^.left.a;
  let other = &row^.right.a;
  if n > 0_u64 {
    set chosen = other;
  }
  put(first: chosen, second: &row^.other.a);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("&row^.other.a", "&row^.right.a")),
        rejection: r#"eff5-fields.wf:24:3: error[EFF-5]: OverlappingCallEffects
  source:   put(first: chosen, second: &row^.right.a);
  marker:   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  first: row^.right.a
  second: row^.right.a
  mechanical_fix: pass places that do not overlap, or pass the shared place through one argument only"#,
    },
    // [EFF-5] the second arm's element may be the other argument's.
    Joined {
        name: "eff5-indices.wf",
        source: r#"fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn both(cells: &Array<u64, 4>, n: u64, i: u64, j: u64, k: u64) -> result: unit writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires k < 4_u64;
  requires i != k;
  requires j != k;
} {
  let chosen = &cells^[i];
  let other = &cells^[j];
  if n > 0_u64 {
    set chosen = other;
  }
  put(first: chosen, second: &cells^[k]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("  requires j != k;\n", "")),
        rejection: r#"eff5-indices.wf:18:3: error[EFF-5]: UndischargedCallSeparation
  source:   put(first: chosen, second: &cells^[k]);
  marker:   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  residual: cells^[j] and cells^[k] require their captured indices to be distinct
  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap"#,
    },
    // [OP-11] the second arm lies below the exchanged place.
    Joined {
        name: "op11-ancestor.wf",
        source: r#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(root: &Node, spare: &Node, third: &Node) -> result: unit writes(root), writes(spare), writes(third) {
  set third^.value = 0_u64;
  let chosen = spare;
  match root^.next {
    Some(value: child) => {
      set chosen = &child^.inner;
    }
    None() => {
    }
  }
  swap(first: third, second: chosen);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("first: third", "first: root")),
        rejection: r#"op11-ancestor.wf:16:3: error[OP-11]: OverlappingCallEffects
  source:   swap(first: root, second: chosen);
  marker:   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  first: root^
  second: root^.next.Some.value.inner
  mechanical_fix: exchange equal or disjoint places without an ancestor relation"#,
    },
    // [OP-11] the second arm lies below an element that may be the exchanged one.
    Joined {
        name: "op11-indices.wf",
        source: r#"struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 4>, spare: &Node, j: u64, k: u64) -> result: unit writes(rows), writes(spare) contract {
  requires j < 4_u64;
  requires k < 4_u64;
  requires j != k;
} {
  let chosen = spare;
  match rows^[j].next {
    Some(value: child) => {
      set chosen = &child^.inner;
    }
    None() => {
    }
  }
  swap(first: &rows^[k], second: chosen);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("  requires j != k;\n", "")),
        rejection: r#"op11-indices.wf:18:3: error[OP-11]: UndischargedCallSeparation
  source:   swap(first: &rows^[k], second: chosen);
  marker:   ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  residual: rows^[k] and rows^[j].next.Some.value.inner require their captured indices to be distinct
  mechanical_fix: prove before the `swap` that the two positions are distinct, or exchange places that are equal or disjoint without an ancestor relation"#,
    },
    // [REF-2, SHARE-2] a call writes a key set no proof keeps from the one the second arm's entries follow.
    Joined {
        name: "ref2-keys.wf",
        source: r#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn choose(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, n: u64, i: u64, j: u64, k: u64) -> result: unit reads(m), writes(sets) contract {
  requires i < sets^.len;
  requires j < sets^.len;
  requires k < sets^.len;
  requires i != k;
  requires j != k;
} {
  let one = &sets^[i];
  let two = &sets^[j];
  let chosen = &m^[one^];
  let other = &m^[two^];
  if n > 0_u64 {
    set chosen = other;
  }
  key_set_insert(keys: &sets^[k], key: &names[0_u64..1_u64]);
  let seen = chosen^.len;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("  requires j != k;\n", "")),
        rejection: r#"ref2-keys.wf:17:14: error[REF-2]: InvalidReferenceUse
  source:   let seen = chosen^.len;
  marker:              ^^^^^^^^^^^
  binder: chosen
  event: a key set that selects the entries the reference goes through was written, moved out of or released
  mechanical_fix: form the reference again after that event"#,
    },
    // [EFF-5, SHARE-2] a call writes a key set that may be the one the second arm's entries follow.
    Joined {
        name: "eff5-keys.wf",
        source: r#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn choose(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, n: u64, i: u64, j: u64, k: u64) -> result: unit reads(m), writes(sets) contract {
  requires i < sets^.len;
  requires j < sets^.len;
  requires k < sets^.len;
  requires i != k;
  requires j != k;
} {
  let one = &sets^[i];
  let two = &sets^[j];
  let chosen = &m^[one^];
  let other = &m^[two^];
  if n > 0_u64 {
    set chosen = other;
  }
  let seen = fill(entries: chosen, keys: &sets^[k]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        failing: Some(("  requires j != k;\n", "")),
        rejection: r#"eff5-keys.wf:21:14: error[EFF-5]: UndischargedCallSeparation
  source:   let seen = fill(entries: chosen, keys: &sets^[k]);
  marker:              ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  residual: sets^[k] and sets^[j] require their captured indices to be distinct
  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap"#,
    },
];

#[test]
fn a_rejection_of_joined_places_names_the_arm_that_fails() {
    for joined in JOINED {
        let checked = |source: &str| {
            check(
                &[SourceInput::new(joined.name, source.as_bytes())],
                CompilerLimits::default(),
            )
        };
        let rejected = match joined.failing {
            None => joined.source.to_owned(),
            Some((held, failing)) => {
                checked(joined.source)
                    .unwrap_or_else(|failure| panic!("the first program is accepted: {failure}"));
                assert_eq!(joined.source.matches(held).count(), 1, "{}", joined.name);
                joined.source.replace(held, failing)
            }
        };
        let failure = checked(&rejected).expect_err("a later arm fails");
        assert_eq!(failure.to_string(), joined.rejection, "{rejected}");
    }
}
