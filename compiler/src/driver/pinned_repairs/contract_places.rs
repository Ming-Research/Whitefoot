//! [FN-4, EFF-5] the repairs of a contract that reads a place the boundary
//! above it does not name: the formal a supplied function stands for, or the
//! function that makes the call. Each alternative of a repair is carried out
//! by one accepted program. The pair form and the harness that compiles every
//! pair are `driver::pinned_repairs`'s.

use super::RepairPair;

const SUPPLIED: &str = "\n  mechanical_fix: state the clause that reads this place in the formal's contract, or remove it from the supplied function's contract\n";
const PASSED_ON: &str = "\n  mechanical_fix: state the callee's clause that reads the unnamed place in the enclosing function's contract, so that each of its callers compares the two places\n";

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
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: p^.right\n  written: q^\n", PASSED_ON],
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
        sentences: &["]: UnpassedContractRead\n", "\n  unnamed: p^.right\n  written: q^\n", PASSED_ON],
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
        ],
    },
];
