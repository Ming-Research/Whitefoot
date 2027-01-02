//! [FN-4, EFF-5] the repairs of a contract that reads a place the boundary
//! above it does not name: the formal a supplied function stands for, or the
//! function that makes the call. Each alternative of a repair is carried out
//! by one accepted program. The pair form and the harness that compiles every
//! pair are `driver::pinned_repairs`'s.

use super::RepairPair;

const SUPPLIED: &str = "\n  mechanical_fix: state the clause that reads this place in the formal's contract, or remove it from the supplied function's contract\n";
const STATED: &str = "\n  mechanical_fix: state the callee's clause that reads the unnamed place in this function's contract, over that place or one that contains it: a requirement when each caller of this function can prove it, a postcondition when this function can\n";
const KEPT: &str = "\n  mechanical_fix: add to this function's contract an `ensures` that the unnamed place equals its entry value, or state there the callee's clause that reads the place: a requirement when each caller of this function can prove it, a postcondition when this function can\n";
const WIDENED_WRITES: &str = "\n  mechanical_fix: replace this function's row entries below the unnamed place with one `writes` entry of that place\n";
const WIDENED_READS: &str = "\n  mechanical_fix: replace this function's row entries below the unnamed place with one `reads` entry of that place\n";

pub(super) const CONTRACT_PLACES: &[RepairPair] = &[
    RepairPair {
        name: "supplied-postcondition-reads-an-unnamed-place.wf",
        rejected: br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn apply<fn touch(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q)>(t: &Pair, u: &u64) -> result: unit writes(t), writes(u) {
  touch(p: t, q: u);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  apply::<fn act>(t: &w, u: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FN-4",
        sentences: &["]: UnnamedSuppliedRead\n", "\n  place: p^.right\n", SUPPLIED],
        repaired: &[
            br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn apply<fn touch(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
}>(t: &Pair, u: &u64) -> result: unit writes(t), writes(u) {
  touch(p: t, q: u);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  apply::<fn act>(t: &w, u: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn apply<fn touch(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q)>(t: &Pair, u: &u64) -> result: unit writes(t), writes(u) {
  touch(p: t, q: u);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  apply::<fn act>(t: &w, u: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "supplied-requirement-reads-an-unnamed-place.wf",
        rejected: br#"fn bump(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> result: unit writes(p)>(x: &u64) -> result: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = 1_u64;
  apply::<fn bump>(x: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FN-4",
        sentences: &["]: UnnamedSuppliedRead\n", "\n  place: r^\n", SUPPLIED],
        repaired: &[
            br#"fn bump(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
} {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> result: unit writes(p) contract {
  requires r^ <= 18446744073709551615_u64;
}>(x: &u64) -> result: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = 1_u64;
  apply::<fn bump>(x: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn bump(p: &u64, r: &u64) -> result: unit writes(p) {
  set p^ = 9_u64;
  return unit;
}

fn apply<fn act(p: &u64, r: &u64) -> result: unit writes(p)>(x: &u64) -> result: unit writes(x) {
  let bound = 2_u64;
  act(p: x, r: &bound);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = 1_u64;
  apply::<fn bump>(x: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "call-reads-an-unnamed-place-in-a-postcondition.wf",
        rejected: br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn outer(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) {
  act(p: p, q: q);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  outer(p: &w, q: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: p^.right\n  callee: act\n", KEPT],
        repaired: &[
            br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn outer(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  act(p: p, q: q);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  outer(p: &w, q: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "call-reads-an-unnamed-place-in-a-requirement.wf",
        rejected: br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  requires p^.right <= 18446744073709551615_u64;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn outer(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) {
  act(p: p, q: q);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  outer(p: &w, q: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: p^.right\n  callee: act\n", KEPT],
        repaired: &[
            br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  requires p^.right <= 18446744073709551615_u64;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn outer(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  requires p^.right <= 18446744073709551615_u64;
} {
  act(p: p, q: q);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  outer(p: &w, q: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"struct Pair {
  left: u64;
  right: u64;
}

fn act(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  requires p^.right <= 18446744073709551615_u64;
} {
  set p^.left = 0_u64;
  set q^ = 1_u64;
  return unit;
}

fn outer(p: &Pair, q: &u64) -> result: unit writes(p.left), writes(q) contract {
  ensures p^.right == entry(p)^.right;
} {
  act(p: p, q: q);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = Pair(left: 5_u64, right: 9_u64);
  let other = 7_u64;
  outer(p: &w, q: &other);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // No write stands beside the read in its call, and `r` has no exit
        // state an `ensures` could compare [MSR-3].
        name: "call-reads-an-unnamed-place-of-a-parameter-the-row-does-not-write.wf",
        rejected: br#"fn bounded(x: &u8) -> result: unit pure contract {
  requires x^ <= 255_u8;
} {
  return unit;
}

fn clear_then_ask(r: &u8, y: &Option<u8>) -> result: unit writes(y) {
  set y^ = None<u8>();
  bounded(x: r);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let n = 7_u8;
  let o = Some<u8>(value: 8_u8);
  clear_then_ask(r: &n, y: &o);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: r^\n  callee: bounded\n", STATED],
        repaired: &[
            br#"fn bounded(x: &u8) -> result: unit pure contract {
  requires x^ <= 255_u8;
} {
  return unit;
}

fn clear_then_ask(r: &u8, y: &Option<u8>) -> result: unit writes(y) contract {
  requires r^ <= 255_u8;
} {
  set y^ = None<u8>();
  bounded(x: r);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let n = 7_u8;
  let o = Some<u8>(value: 8_u8);
  clear_then_ask(r: &n, y: &o);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // Naming a window's length names nothing of its capacity.
        name: "call-reads-a-capacity-beside-a-named-length.wf",
        rejected: br#"fn refill(w: &Slots<u64, 4>) -> result: unit writes(w.len), writes(w.next) contract {
  requires w^.len == 0_u64;
} {
  place_back(window: w, value: 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = slots_new::<u64, 4>();
  refill(w: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: w^.cap\n  callee: place_back\n", KEPT],
        repaired: &[
            br#"fn refill(w: &Slots<u64, 4>) -> result: unit writes(w.len), writes(w.next) contract {
  requires w^.len == 0_u64;
  ensures w^.cap == entry(w)^.cap;
} {
  place_back(window: w, value: 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = slots_new::<u64, 4>();
  refill(w: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn refill(w: &Slots<u64, 4>) -> result: unit writes(w.len), writes(w.next) contract {
  requires w^.len == 0_u64;
  requires w^.len < w^.cap;
} {
  place_back(window: w, value: 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let w = slots_new::<u64, 4>();
  refill(w: &w);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The row writes below the place, so the place need not keep its entry
        // value.
        name: "call-reads-a-place-the-row-writes-a-part-of.wf",
        rejected: br#"struct Outer {
  cells: Array<u8, 4>;
  n: u8;
}

fn count(x: &Outer) -> result: unit writes(x.n) contract {
  requires forall held(k in 0_u64..0_u64): x^.cells[k] <= 255_u8;
} {
  set x^.n = 1_u8;
  return unit;
}

fn step(x: &Outer, i: u64) -> result: unit writes(x.cells[i]), writes(x.n) contract {
  requires i < 4_u64;
} {
  set x^.cells[i] = 1_u8;
  count(x: x);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u8, 4>(value: 1_u8);
  let x = Outer(cells: cells, n: 0_u8);
  step(x: &x, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: x^.cells\n  callee: count\n", WIDENED_WRITES],
        repaired: &[
            br#"struct Outer {
  cells: Array<u8, 4>;
  n: u8;
}

fn count(x: &Outer) -> result: unit writes(x.n) contract {
  requires forall held(k in 0_u64..0_u64): x^.cells[k] <= 255_u8;
} {
  set x^.n = 1_u8;
  return unit;
}

fn step(x: &Outer, i: u64) -> result: unit writes(x.cells), writes(x.n) contract {
  requires i < 4_u64;
} {
  set x^.cells[i] = 1_u8;
  count(x: x);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u8, 4>(value: 1_u8);
  let x = Outer(cells: cells, n: 0_u8);
  step(x: &x, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The row reads below the place, and one entry may name both.
        name: "call-reads-a-place-the-row-reads-a-part-of.wf",
        rejected: br#"struct Outer {
  cells: Array<u8, 4>;
  n: u8;
}

fn count(x: &Outer) -> result: unit writes(x.n) contract {
  requires forall held(k in 0_u64..0_u64): x^.cells[k] <= 255_u8;
} {
  set x^.n = 1_u8;
  return unit;
}

fn step(x: &Outer, i: u64) -> result: u8 reads(x.cells[i]), writes(x.n) contract {
  requires i < 4_u64;
} {
  count(x: x);
  return x^.cells[i];
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u8, 4>(value: 1_u8);
  let x = Outer(cells: cells, n: 0_u8);
  let a = step(x: &x, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: x^.cells\n  callee: count\n", WIDENED_READS],
        repaired: &[
            br#"struct Outer {
  cells: Array<u8, 4>;
  n: u8;
}

fn count(x: &Outer) -> result: unit writes(x.n) contract {
  requires forall held(k in 0_u64..0_u64): x^.cells[k] <= 255_u8;
} {
  set x^.n = 1_u8;
  return unit;
}

fn step(x: &Outer, i: u64) -> result: u8 reads(x.cells), writes(x.n) contract {
  requires i < 4_u64;
} {
  count(x: x);
  return x^.cells[i];
}

fn main() -> status: std::process::ExitStatus pure {
  let cells = array_filled::<u8, 4>(value: 1_u8);
  let x = Outer(cells: cells, n: 0_u8);
  let a = step(x: &x, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // `r[i]` may be the element, which then need not keep its entry value.
        name: "call-reads-an-element-the-row-may-write.wf",
        rejected: br#"fn bounded(x: &u64) -> result: unit pure contract {
  requires x^ <= 18446744073709551615_u64;
} {
  return unit;
}

fn store(r: &Array<u64, 4>, i: u64) -> result: unit writes(r[i]) contract {
  requires i < 4_u64;
} {
  set r^[i] = 1_u64;
  bounded(x: &r^[0_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let r = array_filled::<u64, 4>(value: 0_u64);
  store(r: &r, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: r^[0_u64]\n  callee: bounded\n", STATED],
        repaired: &[
            br#"fn bounded(x: &u64) -> result: unit pure contract {
  requires x^ <= 18446744073709551615_u64;
} {
  return unit;
}

fn store(r: &Array<u64, 4>, i: u64) -> result: unit writes(r[i]) contract {
  requires i < 4_u64;
  requires r^[0_u64] <= 18446744073709551615_u64;
} {
  set r^[i] = 1_u64;
  bounded(x: &r^[0_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let r = array_filled::<u64, 4>(value: 0_u64);
  store(r: &r, i: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
