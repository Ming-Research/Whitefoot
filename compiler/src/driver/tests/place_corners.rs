//! [EFF-5, REF-2, OP-11, OWN-7, OP-10] corners of the questions about places, judged: each program
//! is accepted, and one change that leaves two of its places unproved apart, or a bound unproved,
//! is rejected by the rule that asks. The verdicts are read from the specification.

use super::super::check;
use crate::{CompilerLimits, SourceInput};

/// A program the specification accepts, and the change that makes it one the specification rejects
/// by `rule`.
struct Pair {
    name: &'static str,
    rule: &'static str,
    accepted: &'static str,
    change: (&'static str, &'static str),
}

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Each program of `pairs` whose verdict is not the specification's.
fn wrong(pairs: &[Pair]) -> Vec<String> {
    let mut found = Vec::new();
    for Pair {
        name,
        rule,
        accepted,
        change: (from, to),
    } in pairs
    {
        assert_eq!(
            accepted.matches(from).count(),
            1,
            "{name}: the change is of one place"
        );
        let check = |items: &str| {
            let source = format!("{items}{MAIN}");
            check(
                &[SourceInput::new("corner.wf", source.as_bytes())],
                CompilerLimits::default(),
            )
        };
        if let Err(failure) = check(accepted) {
            found.push(format!("{name}: expected acceptance: {failure}"));
        }
        match check(&accepted.replace(from, to)) {
            Err(failure) if failure.rule_id() == Some(rule) => {}
            Err(failure) => found.push(format!("{name}: rejected by {rule}: {failure}")),
            Ok(()) => found.push(format!(
                "{name}: rejected by {rule}, and the check accepts it"
            )),
        }
    }
    found
}

fn hold(pairs: &[Pair]) {
    let found = wrong(pairs);
    assert!(
        found.is_empty(),
        "{} verdicts are wrong:\n{}",
        found.len(),
        found.join("\n")
    );
}

/// Places that a value captured earlier, a loop, a join, a window or a payload
/// selects.
const CORNERS: &[Pair] = &[
    Pair {
        name: "an element passed by value beside a written one",
        rule: "EFF-5",
        accepted: r"struct Cell {
  value: u64;
}

fn take(cell: &Cell, v: Cell) -> result: unit writes(cell) {
  set cell^ = v;
  return unit;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: unit writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  take(cell: &cells^[i], v: cells^[j]);
  return unit;
}
",
        change: ("requires i != j;", "requires i <= j;"),
    },
    Pair {
        name: "an element whose index was read before",
        rule: "EFF-5",
        accepted: r"fn put(first: &u64, v: u64) -> result: unit writes(first) {
  set first^ = v;
  return unit;
}

fn probe(values: &Array<u64, 4>, i: u64) -> result: unit writes(values) contract {
  requires i < 4_u64;
} {
  let j = values^[0_u64];
  if j < 4_u64 {
    if i != j {
      put(first: &values^[i], v: values^[j]);
    }
  }
  return unit;
}
",
        change: ("if i != j {", "if i <= j {"),
    },
    Pair {
        name: "the element an inline index is read from",
        rule: "EFF-5",
        accepted: r"fn put(first: &u64, v: u64) -> result: unit writes(first) {
  set first^ = v;
  return unit;
}

fn probe(values: &Array<u64, 4>, i: u64) -> result: unit writes(values) contract {
  requires i < 4_u64;
} {
  if values^[0_u64] < 4_u64 {
    if i != values^[0_u64] {
      if i != 0_u64 {
        put(first: &values^[i], v: values^[values^[0_u64]]);
      }
    }
  }
  return unit;
}
",
        change: ("if i != 0_u64 {", "if i <= 2_u64 {"),
    },
    Pair {
        name: "a variable bound again after its value was captured in a round",
        rule: "REF-2",
        accepted: r"struct Cell {
  value: u64;
}

fn reset(cells: &Array<Cell, 4>, at: u64) -> result: unit writes(cells[at]) contract {
  requires at < 4_u64;
} {
  set cells^[at] = Cell(value: 0_u64);
  return unit;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  let k = i;
  let sum = 0_u64;
  for (n in 0_u64..4_u64) {
    if k < 4_u64 {
      if k != j {
        let p = &cells^[k].value;
        set k = n;
        set cells^[j] = Cell(value: 0_u64);
        set sum = sum +wrap p^;
      }
    }
  }
  return sum;
}
",
        change: (
            "      if k != j {\n        let p = &cells^[k].value;\n        set k = n;\n",
            "      let p = &cells^[k].value;\n      set k = n;\n      if k != j {\n",
        ),
    },
    Pair {
        name: "a reference an outer round binds again, used in an inner loop",
        rule: "REF-2",
        accepted: r"struct Cell {
  value: u64;
}

fn reset(cells: &Array<Cell, 4>, at: u64) -> result: unit writes(cells[at]) contract {
  requires at < 4_u64;
} {
  set cells^[at] = Cell(value: 0_u64);
  return unit;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  let p = &cells^[i].value;
  let sum = 0_u64;
  for (a in 0_u64..4_u64) {
    for (b in 0_u64..2_u64) {
      reset(cells: cells, at: j);
      set sum = sum +wrap p^;
    }
    set p = &cells^[i].value;
  }
  return sum;
}
",
        change: (
            "    set p = &cells^[i].value;",
            "    set p = &cells^[a].value;",
        ),
    },
    Pair {
        name: "an element of one of two windows a call shortens",
        rule: "REF-2",
        accepted: r"fn drop_last(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
} {
  let old = take_back(window: window);
  return unit;
}

fn push(window: &Slots<u64, 8>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

fn probe(one: &Slots<u64, 8>, two: &Slots<u64, 8>, c: Bool, k: u64) -> result: u64 writes(one), writes(two) contract {
  requires k + 1_u64 < one^.len;
  requires k + 1_u64 < two^.len;
} {
  let w = one;
  if c {
    set w = two;
  }
  let e = &w^[k];
  drop_last(window: w);
  return e^;
}
",
        change: ("k + 1_u64 < two^.len", "k < two^.len"),
    },
    Pair {
        name: "an element of a window beside another window of the array",
        rule: "REF-2",
        accepted: r"fn drop_last(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
} {
  let old = take_back(window: window);
  return unit;
}

fn push(window: &Slots<u64, 8>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len < window^.cap;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

nocopy struct Held {
  items: Slots<u64, 8>;
}

fn probe(rows: &Array<Held, 4>, i: u64, j: u64, k: u64) -> result: u64 writes(rows) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
  requires k < rows^[i].items.len;
  requires 0_u64 < rows^[j].items.len;
} {
  let e = &rows^[i].items[k];
  drop_last(window: &rows^[j].items);
  return e^;
}
",
        change: ("requires i != j;", "requires i <= j;"),
    },
    Pair {
        name: "an element after two calls that each take one",
        rule: "REF-2",
        accepted: r"fn drop_last(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
} {
  let old = take_back(window: window);
  return unit;
}

fn push(window: &Slots<u64, 8>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

fn probe(window: &Slots<u64, 8>, k: u64) -> result: u64 writes(window) contract {
  requires k + 2_u64 < window^.len;
} {
  let e = &window^[k];
  drop_last(window: window);
  drop_last(window: window);
  return e^;
}
",
        change: ("k + 2_u64", "k + 1_u64"),
    },
    Pair {
        name: "an element whose bound a later call only restores",
        rule: "REF-2",
        accepted: r"fn drop_last(window: &Slots<u64, 8>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
} {
  let old = take_back(window: window);
  return unit;
}

fn push(window: &Slots<u64, 8>) -> result: unit writes(window.len), writes(window.next) contract {
  requires window^.len < window^.cap;
  ensures window^.len == entry(window)^.len + 1_u64;
} {
  place_back(window: window, value: 7_u64);
  return unit;
}

fn probe(window: &Slots<u64, 8>, k: u64) -> result: u64 writes(window) contract {
  requires k + 1_u64 < window^.len;
  requires window^.len < 8_u64;
} {
  let e = &window^[k];
  drop_last(window: window);
  push(window: window);
  return e^;
}
",
        change: ("k + 1_u64 <", "k <"),
    },
    Pair {
        name: "a page after the window is as long as at its formation",
        rule: "REF-2",
        accepted: r"fn drop_last(window: &Paged<u64>) -> result: unit writes(window.last), writes(window.len) contract {
  requires window^.len > 0_u64;
  ensures window^.len + 1_u64 == entry(window)^.len;
} {
  let old = take_back(window: window);
  return unit;
}

fn fill(from: &[u64], into: &Paged<u64>) -> result: unit reads(from), writes(into.len), writes(into.next) contract {
  requires into^.len < into^.cap;
  requires 0_u64 < from^.len;
} {
  place_back(window: into, value: from^[0_u64]);
  return unit;
}

fn probe(window: &Paged<u64>) -> result: u64 writes(window) contract {
  requires 2_u64 <= window^.len;
  requires window^.len < window^.cap;
  requires window^.pages.len > 0_u64;
} {
  let page = &window^.pages[0_u64];
  place_back(window: window, value: 3_u64);
  drop_last(window: window);
  return page^.len;
}
",
        change: ("  place_back(window: window, value: 3_u64);\n", ""),
    },
    Pair {
        name: "elements of two ranges exchanged",
        rule: "OP-11",
        accepted: r"nocopy struct Leaf {
  value: u64;
}

fn probe(cells: &Array<Leaf, 8>, i: u64, j: u64, m: u64) -> result: unit writes(cells) contract {
  requires i < 2_u64;
  requires j < 2_u64;
  requires m <= 6_u64;
  requires m >= 4_u64;
} {
  let end = m + 2_u64;
  let part = &cells^[m..end];
  let rest = &cells^[2_u64..4_u64];
  swap(first: &part^[i], second: &rest^[j]);
  return unit;
}
",
        change: ("m >= 4_u64", "m >= 3_u64"),
    },
    Pair {
        name: "an element of a range exchanged with one of its array",
        rule: "OP-11",
        accepted: r"nocopy struct Leaf {
  value: u64;
}

fn probe(cells: &Array<Leaf, 8>, i: u64, j: u64) -> result: unit writes(cells) contract {
  requires i < 4_u64;
  requires j < 2_u64;
} {
  let part = &cells^[2_u64..6_u64];
  swap(first: &part^[i], second: &cells^[j]);
  return unit;
}
",
        change: ("j < 2_u64", "j < 3_u64"),
    },
    Pair {
        name: "a payload of an element of a window",
        rule: "REF-2",
        accepted: r"struct Item {
  link: Option<Box<u64>>;
}

fn probe(items: &Slots<Item, 4>, i: u64, j: u64) -> result: u64 writes(items) contract {
  requires i < items^.len;
  requires j < items^.len;
  requires i != j;
} {
  match items^[i].link {
    Some(value: found) => {
      set items^[j].link = None<Box<u64>>();
      return found^.inner;
    }
    None() => {
    }
  }
  return 0_u64;
}
",
        change: ("requires i != j;", "requires i <= j;"),
    },
    Pair {
        name: "a payload of an element of a run",
        rule: "REF-2",
        accepted: r"struct Item {
  link: Option<Box<u64>>;
}

fn probe(items: &Run<Item>, i: u64, j: u64) -> result: u64 writes(items) contract {
  requires i < items^.len;
  requires j < items^.len;
  requires i != j;
} {
  match items^[i].link {
    Some(value: found) => {
      set items^[j].link = None<Box<u64>>();
      return found^.inner;
    }
    None() => {
    }
  }
  return 0_u64;
}
",
        change: ("requires i != j;", "requires i <= j;"),
    },
    Pair {
        name: "an element after another is updated in place",
        rule: "REF-2",
        accepted: r"fn bumped(current: Box<u64>) -> result: Box<u64> pure {
  set current.inner = current.inner +wrap 1_u64;
  return move current;
}

fn probe(cells: &Array<Box<u64>, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  let p = &cells^[i].inner;
  set cells^[j] = bumped(current: move cells^[j]);
  return p^;
}
",
        change: ("requires i != j;", "requires i <= j;"),
    },
    Pair {
        name: "a reference selected by an index read from an element",
        rule: "REF-2",
        accepted: r"struct Cell {
  value: u64;
}

fn probe(cells: &Array<Cell, 4>, at: &Array<u64, 2>) -> result: u64 reads(at), writes(cells) {
  if at^[0_u64] < 4_u64 {
    if at^[1_u64] < 4_u64 {
      if at^[0_u64] != at^[1_u64] {
        let p = &cells^[at^[0_u64]].value;
        set cells^[at^[1_u64]] = Cell(value: 0_u64);
        return p^;
      }
    }
  }
  return 0_u64;
}
",
        change: (
            "if at^[0_u64] != at^[1_u64] {",
            "if at^[0_u64] <= at^[1_u64] {",
        ),
    },
    Pair {
        name: "ranges whose ends are read from elements",
        rule: "EFF-5",
        accepted: r"fn copy_run(from: &[u64], into: &[u64]) -> result: unit reads(from), writes(into) {
  if 0_u64 < from^.len {
    if 0_u64 < into^.len {
      set into^[0_u64] = from^[0_u64];
    }
  }
  return unit;
}

fn probe(cells: &Array<u64, 4>, at: &Array<u64, 2>) -> result: unit reads(at), writes(cells) {
  if at^[0_u64] <= 4_u64 {
    if at^[1_u64] <= 4_u64 {
      if at^[0_u64] <= at^[1_u64] {
        copy_run(from: &cells^[0_u64..at^[0_u64]], into: &cells^[at^[1_u64]..4_u64]);
      }
    }
  }
  return unit;
}
",
        change: (
            "if at^[0_u64] <= at^[1_u64] {",
            "if at^[0_u64] != at^[1_u64] {",
        ),
    },
    Pair {
        name: "a contract position less than a parameter",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define at = i - 1_u64;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires i > j + 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: i, j: j);
  return unit;
}
",
        change: ("i > j + 1_u64", "i >= j + 1_u64"),
    },
];

#[test]
fn each_corner_of_the_questions_about_places_gets_the_specifications_verdict() {
    hold(CORNERS);
}

/// Positions a contract states by arithmetic on a whole by-value parameter,
/// which are kept with their value at the call [EFF-5].
const AFFINE: &[Pair] = &[
    Pair {
        name: "twice a parameter",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define at = 2_u64 * i;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires j == 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: i, j: j);
  return unit;
}
",
        change: ("requires j == 1_u64;", "requires j == 2_u64;"),
    },
    Pair {
        name: "a parameter taken from a constant",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define at = 3_u64 - i;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires i <= 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires i <= 3_u64;
  requires i + j > 3_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: i, j: j);
  return unit;
}
",
        change: ("i + j > 3_u64", "i + j >= 3_u64"),
    },
    Pair {
        name: "a parameter scaled by a named constant",
        rule: "EFF-5",
        accepted: r"const two: u64 = 2_u64;

fn helper(source: &[u64], target: &[u64], i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define at = two * i;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires j == 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: i, j: j);
  return unit;
}
",
        change: ("requires j == 1_u64;", "requires j == 2_u64;"),
    },
    Pair {
        name: "a sum whose first part passes the largest integer",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], a: u64, b: u64, c: u64, j: u64) -> result: unit writes(target[j]) contract {
  define both = a + b;
  define at = both - c;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires j == 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], a: 18446744073709551615_u64, b: 2_u64, c: 18446744073709551615_u64, j: j);
  return unit;
}
",
        change: ("requires j == 1_u64;", "requires j == 2_u64;"),
    },
    Pair {
        name: "an element at twice a parameter",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], index: &Array<u64, 4>, i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define twice = 2_u64 * i;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires i < 2_u64;
  requires forall small(k in 0_u64..4_u64): index^[k] < 1_u64;
  requires forall named(k in 0_u64..1_u64): source^[index^[twice]] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, index: &Array<u64, 4>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires i < 2_u64;
  requires forall small(k in 0_u64..4_u64): index^[k] < 1_u64;
  requires j == 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], index: index, i: i, j: j);
  return unit;
}
",
        change: ("requires j == 1_u64;", "requires j == 0_u64;"),
    },
    Pair {
        name: "a position a length gives",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], j: u64) -> result: unit writes(target[j]) contract {
  define length = source^.len;
  define at = length - 1_u64;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires j == 1_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], j: j);
  return unit;
}
",
        change: ("requires j == 1_u64;", "requires j == 2_u64;"),
    },
    Pair {
        name: "a sum its parameter cancels from",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, j: u64) -> result: unit writes(target[j]) contract {
  define above = i + 1_u64;
  define at = above - i;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires forall named(k in 0_u64..1_u64): source^[at] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires j == 2_u64;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: i, j: j);
  return unit;
}
",
        change: ("requires j == 2_u64;", "requires j == 1_u64;"),
    },
];

#[test]
fn a_contract_position_of_any_affine_form_is_compared() {
    hold(AFFINE);
}

/// A clause whose read is undefined at the call holds for want of the read
/// [REL-1], and says nothing of the position another clause reads.
const UNDEFINED: &[Pair] = &[
    Pair {
        name: "an offset below zero",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, m: u64, j: u64) -> result: unit writes(target[j]) contract {
  define away = i - 1_u64;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires m < 3_u64;
  requires forall early(k in 0_u64..1_u64): source^[away] == 0_u64;
  requires forall named(k in 0_u64..1_u64): source^[m] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, m: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires m < 3_u64;
  requires m != j;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: 0_u64, m: m, j: j);
  return unit;
}
",
        change: ("requires m != j;", "requires m <= j;"),
    },
    Pair {
        name: "an offset past the largest one",
        rule: "EFF-5",
        accepted: r"fn helper(source: &[u64], target: &[u64], i: u64, m: u64, j: u64) -> result: unit writes(target[j]) contract {
  define away = i + 1_u64;
  requires source^.len == 3_u64;
  requires target^.len == 3_u64;
  requires j < 3_u64;
  requires m < 3_u64;
  requires forall early(k in 0_u64..1_u64): source^[away] == 0_u64;
  requires forall named(k in 0_u64..1_u64): source^[m] == 0_u64;
} {
  set target^[j] = 1_u64;
  return unit;
}

fn caller(values: &Array<u64, 3>, m: u64, j: u64) -> result: unit writes(values) contract {
  requires j < 3_u64;
  requires m < 3_u64;
  requires m != j;
  requires forall zero(k in 0_u64..3_u64): values^[k] == 0_u64;
} {
  helper(source: &values^[0_u64..3_u64], target: &values^[0_u64..3_u64], i: 18446744073709551615_u64, m: m, j: j);
  return unit;
}
",
        change: ("requires m != j;", "requires m <= j;"),
    },
];

#[test]
fn an_undefined_contract_read_separates_no_other_read() {
    hold(UNDEFINED);
}

/// Windows in two fields, a row at each between the placement and the take of
/// the other.
const TWO_WINDOWS: &str = "struct Halves {
  p: Slots<u8, 1>;
  q: Slots<u8, 1>;
}

fn both() -> result: unit pure {
  let a = slots_new::<u8, 1>();
  let b = slots_new::<u8, 1>();
  let h = Halves(p: move a, q: move b);
  place_back(window: &h.p, value: 7_u8);
  place_back(window: &h.q, value: 9_u8);
  let x = take_back(window: &h.p);
  let y = take_back(window: &h.q);
  invariant first: x == 7_u8;
  invariant second: y == 9_u8;
  return unit;
}
";

/// [STATE-3, OWN-7, OP-17] A row at a window in one field changes no element
/// of the window in the other.
#[test]
fn a_row_at_one_field_keeps_the_element_in_the_other() {
    let found = wrong(&[
        Pair {
            name: "the element of the first field's window",
            rule: "REL-6",
            accepted: TWO_WINDOWS,
            change: ("x == 7_u8", "x == 9_u8"),
        },
        Pair {
            name: "the element of the second field's window",
            rule: "REL-6",
            accepted: TWO_WINDOWS,
            change: ("y == 9_u8", "y == 7_u8"),
        },
    ]);
    assert!(found.is_empty(), "{}", found.join("\n"));
}
