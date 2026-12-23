//! The repairs of a type that carries a declared invariant on more paths than
//! the limit allows [INV-2], pinned with the program each one produces under
//! the draft's rules [`crate::RuleSet::Draft`].

use super::RepairPair;

pub(super) const DRAFT_CARRIED_LIMIT: &[RepairPair] = &[RepairPair {
    name: "draft-carried-invariant-over-limit.wf",
    rejected: br#"struct Leaf {
  v: u64;
  invariant small(leaf): leaf.v <= 9_u64;
}

struct Fork1 {
  left: Leaf;
  right: Leaf;
}

struct Fork2 {
  left: Fork1;
  right: Fork1;
}

struct Fork3 {
  left: Fork2;
  right: Fork2;
}

struct Fork4 {
  left: Fork3;
  right: Fork3;
}

struct Fork5 {
  left: Fork4;
  right: Fork4;
}

struct Fork6 {
  left: Fork5;
  right: Fork5;
}

struct Fork7 {
  left: Fork6;
  right: Fork6;
}

struct Fork8 {
  left: Fork7;
  right: Fork7;
}

struct Fork9 {
  left: Fork8;
  right: Fork8;
}

fn keep(tree: &Fork9) -> r: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    rule: "INV-2",
    sentences: &[
        "]: CarriedInvariantOverLimit\n",
        "\n  mechanical_fix: pass and return the parts of `Fork9` as values of their own and form no `Fork9`, so that no one type holds so many of `Leaf`; or hold the values of `Leaf`, or of a type that holds them, in one array in place of repeated fields, since an array's elements are on one path; or remove the invariant from `Leaf` and state its relation in the `requires` and `ensures` clauses of the functions that rely on it\n",
    ],
    repaired: &[
        // The parts as parameters of their own.
        br#"struct Leaf {
  v: u64;
  invariant small(leaf): leaf.v <= 9_u64;
}

struct Fork1 {
  left: Leaf;
  right: Leaf;
}

struct Fork2 {
  left: Fork1;
  right: Fork1;
}

struct Fork3 {
  left: Fork2;
  right: Fork2;
}

struct Fork4 {
  left: Fork3;
  right: Fork3;
}

struct Fork5 {
  left: Fork4;
  right: Fork4;
}

struct Fork6 {
  left: Fork5;
  right: Fork5;
}

struct Fork7 {
  left: Fork6;
  right: Fork6;
}

struct Fork8 {
  left: Fork7;
  right: Fork7;
}

fn keep(left: &Fork8, right: &Fork8) -> r: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        // The leaves of the first level in one array.
        br#"struct Leaf {
  v: u64;
  invariant small(leaf): leaf.v <= 9_u64;
}

struct Fork1 {
  both: Array<Leaf, 2>;
}

struct Fork2 {
  left: Fork1;
  right: Fork1;
}

struct Fork3 {
  left: Fork2;
  right: Fork2;
}

struct Fork4 {
  left: Fork3;
  right: Fork3;
}

struct Fork5 {
  left: Fork4;
  right: Fork4;
}

struct Fork6 {
  left: Fork5;
  right: Fork5;
}

struct Fork7 {
  left: Fork6;
  right: Fork6;
}

struct Fork8 {
  left: Fork7;
  right: Fork7;
}

struct Fork9 {
  left: Fork8;
  right: Fork8;
}

fn keep(tree: &Fork9) -> r: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        // The relation in the contract of the function that reads it.
        br#"struct Leaf {
  v: u64;
}

struct Fork1 {
  left: Leaf;
  right: Leaf;
}

struct Fork2 {
  left: Fork1;
  right: Fork1;
}

struct Fork3 {
  left: Fork2;
  right: Fork2;
}

struct Fork4 {
  left: Fork3;
  right: Fork3;
}

struct Fork5 {
  left: Fork4;
  right: Fork4;
}

struct Fork6 {
  left: Fork5;
  right: Fork5;
}

struct Fork7 {
  left: Fork6;
  right: Fork6;
}

struct Fork8 {
  left: Fork7;
  right: Fork7;
}

struct Fork9 {
  left: Fork8;
  right: Fork8;
}

fn read(leaf: &Leaf) -> v: u64 reads(leaf) contract {
  requires leaf^.v <= 9_u64;
  ensures v <= 9_u64;
} {
  return leaf^.v;
}

fn keep(tree: &Fork9) -> r: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    ],
}];
