//! [REF-1, EFF-1, EFF-2] rows of functions that form ring element references
//! through a chosen, rebound, boxed, nested or generic ring, in a loop, or as
//! the argument of a window row. The expected rows are read off the draft's
//! sentences: the formation reads the place the reference names, for each
//! place it may name, attributed after resolution to the nearest place a row
//! can name, and nothing where that place is local.

use super::{MAIN, assert_accepted, judge};
use crate::RuleSet;

struct Case {
    name: &'static str,
    /// The items before the function, and the function with its row left open.
    source: &'static str,
    /// The draft's row.
    row: &'static str,
    /// Rows that leave out one read a formation makes.
    short: &'static [&'static str],
    /// The active rules' row, which states no read of a formation and which
    /// the draft refuses.
    active: &'static str,
}

const CASES: [Case; 12] = [
    Case {
        name: "through a chosen ring",
        source: "fn probe(a: &Ring<u64, 4>, b: &Ring<u64, 4>, flag: Bool, i: u64) -> result: unit ROW {\n  let p = a;\n  if flag {\n    set p = b;\n  }\n  if i < p^.len {\n    let e = &p^[i];\n  }\n  return unit;\n}\n",
        row: "reads(a.len), reads(a[i]), reads(b.len), reads(b[i])",
        short: &["reads(a.len), reads(a[i]), reads(b.len)", "reads(a.len), reads(b.len), reads(b[i])"],
        active: "reads(a.len), reads(b.len)",
    },
    Case {
        name: "given by each arm",
        source: "fn probe(a: &Ring<u64, 4>, b: &Ring<u64, 4>, flag: Bool, i: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires i < b^.len;\n} {\n  let e = if flag {\n    give &a^[i];\n  } else {\n    give &b^[i];\n  }\n  return unit;\n}\n",
        row: "reads(a[i]), reads(b[i])",
        short: &["reads(a[i])", "reads(b[i])"],
        active: "pure",
    },
    Case {
        name: "rebound to another element",
        source: "fn probe(a: &Ring<u64, 4>, i: u64, j: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires j < a^.len;\n} {\n  let e = &a^[i];\n  set e = &a^[j];\n  return unit;\n}\n",
        row: "reads(a[i]), reads(a[j])",
        short: &["reads(a[i])", "reads(a[j])"],
        active: "pure",
    },
    Case {
        name: "at a loop's binder",
        source: "fn probe(a: &Ring<u64, 4>) -> result: unit ROW {\n  let count = a^.len;\n  for (k in 0_u64..count) {\n    let e = &a^[k];\n  }\n  return unit;\n}\n",
        row: "reads(a)",
        short: &[],
        active: "reads(a.len)",
    },
    Case {
        name: "in a boxed ring of run-time capacity",
        source: "fn probe(a: &Box<Ring<u64>>, i: u64) -> result: unit ROW contract {\n  requires i < a^.inner.len;\n} {\n  let e = &a^.inner[i];\n  return unit;\n}\n",
        row: "reads(a.inner[i])",
        short: &[],
        active: "pure",
    },
    Case {
        name: "in a ring a reference names",
        source: "struct Held {\n  ring: Ring<u64, 4>;\n}\n\nfn probe(a: &Slots<Held, 4>, i: u64, j: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires j < a^[i].ring.len;\n} {\n  let ring = &a^[i].ring;\n  let e = &ring^[j];\n  return unit;\n}\n",
        row: "reads(a[i].ring[j])",
        short: &[],
        active: "pure",
    },
    Case {
        name: "in a ring of rings",
        source: "fn probe(a: &Ring<Ring<u64, 4>, 4>, i: u64, j: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires j < a^[i].len;\n} {\n  let e = &a^[i][j];\n  return unit;\n}\n",
        row: "reads(a[i][j])",
        short: &[],
        active: "pure",
    },
    Case {
        name: "in a ring of rings one step at a time",
        source: "fn probe(a: &Ring<Ring<u64, 4>, 4>, i: u64, j: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires j < a^[i].len;\n} {\n  let ring = &a^[i];\n  let e = &ring^[j];\n  return unit;\n}\n",
        row: "reads(a[i])",
        short: &["reads(a[i][j])"],
        active: "pure",
    },
    Case {
        name: "below an element of a segment",
        source: "struct Held {\n  ring: Ring<u64, 4>;\n}\n\nfn probe(a: &Box<Segments<Held>>, i: u64, j: u64, k: u64) -> result: unit ROW contract {\n  requires i < a^.inner.len;\n  requires j < a^.inner[i].len;\n  requires k < a^.inner[i][j].ring.len;\n} {\n  let e = &a^.inner[i][j].ring[k];\n  return unit;\n}\n",
        row: "reads(a.inner[i][j].ring[k])",
        short: &[],
        active: "pure",
    },
    Case {
        name: "a range between two arguments",
        source: "fn probe(a: &Ring<Array<u8, 8>, 4>, i: u64, lo: u64, hi: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires lo <= hi;\n  requires hi <= 8_u64;\n} {\n  let e = &a^[i][lo..hi];\n  return unit;\n}\n",
        row: "reads(a[i][lo..hi])",
        short: &[],
        active: "pure",
    },
    Case {
        name: "in a generic function",
        source: "fn probe<T, const n: u64>(a: &Ring<T, n>, i: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n} {\n  let e = &a^[i];\n  return unit;\n}\n",
        row: "reads(a[i])",
        short: &[],
        active: "pure",
    },
    // The row's writes reach the window's length and append slot alone, so
    // they leave the read of the window the argument names.
    Case {
        name: "as the window of an append",
        source: "fn probe(a: &Ring<Slots<u64, 4>, 4>, i: u64) -> result: unit ROW contract {\n  requires i < a^.len;\n  requires a^[i].len < a^[i].cap;\n} {\n  place_back(window: &a^[i], value: 1_u64);\n  return unit;\n}\n",
        row: "reads(a[i]), writes(a[i].len), writes(a[i].next)",
        short: &[],
        active: "writes(a[i].len), writes(a[i].next)",
    },
];

#[test]
fn a_row_states_the_read_of_every_ring_element_a_formation_may_name() {
    let mut wrong = Vec::new();
    for case in &CASES {
        let with = |row: &str| format!("{}{MAIN}", case.source.replace("ROW", row));
        if let Err(failure) = judge(&with(case.row), RuleSet::Draft) {
            wrong.push(format!("{}, {}: {failure}", case.name, case.row));
        }
        if let Err(failure) = judge(&with(case.active), RuleSet::Active) {
            wrong.push(format!("{}, {} under the active rules: {failure}", case.name, case.active));
        }
        for row in case.short.iter().chain([&case.active]) {
            match judge(&with(row), RuleSet::Draft) {
                Err(failure) if failure.rule_id() == Some("EFF-2") => {}
                other => wrong.push(format!("{}, {row}: {other:?}", case.name)),
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// [EFF-2] an access rooted only in local storage contributes no path, and a
/// whole-element write covers the reads of the formations it is made through.
#[test]
fn a_formation_in_a_local_ring_or_under_a_write_asks_for_no_entry() {
    let local = "fn probe() -> result: unit pure {\n  let ring = ring_new::<u64, 4>();\n  place_front(window: &ring, value: 1_u64);\n  let e = &ring[0_u64];\n  let boxed = box_ring_new::<u64>(capacity: 4_u64);\n  place_front(window: &boxed.inner, value: 1_u64);\n  let f = &boxed.inner[0_u64];\n  return unit;\n}\n";
    let swapped = "fn probe(a: &Ring<Box<u64>, 4>, i: u64, j: u64) -> result: unit writes(a[i]), writes(a[j]) contract {\n  requires i < a^.len;\n  requires j < a^.len;\n  requires i < j;\n} {\n  swap(first: &a^[i], second: &a^[j]);\n  return unit;\n}\n";
    for source in [local, swapped] {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            assert_accepted(&format!("{source}{MAIN}"), rules);
        }
    }
}

/// [PAR-3, PRF-1, REF-1] the read a formation makes is of the element its
/// iteration writes, so a certificate over distinct elements holds, by its step
/// or by the one derivation alone. The step is not redundant: the writes
/// accumulate, but the reads must be separated.
#[test]
fn a_certificate_over_distinct_ring_elements_covers_their_formations() {
    let scatter = |steps: &str| {
        format!(
            "fn scatter(hist: &Ring<u64, 4>, keys: &[u64]) -> result: unit reads(keys), writes(hist) contract {{\n  requires forall distinct(p in 0_u64..keys^.len, q in 0_u64..keys^.len) when keys^[p] == keys^[q]: p == q;\n}} {{\n  let count = keys^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n{steps}    }}\n  ) {{\n    let at = keys^[k];\n    if at < hist^.len {{\n      let cell = &hist^[at];\n      set cell^ = cell^ +wrap 1_u64;\n    }}\n  }}\n  return unit;\n}}\n{MAIN}"
        )
    };
    for steps in ["      use distinct(i, j);\n", ""] {
        assert_accepted(&scatter(steps), RuleSet::Draft);
    }
}
