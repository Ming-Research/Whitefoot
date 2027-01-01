//! The repairs of a type that carries a declared invariant on more paths than the limit allows
//! [INV-2], pinned with the program each one produces.

use super::RepairPair;

/// A program of nine levels, each of two fields of the one before it: the
/// leaf's invariant, the first level's fields, and the functions given.
macro_rules! forks {
    ($invariant:literal, $first:literal, $functions:literal) => {
        concat!(
            "struct Leaf {\n  v: u64;\n",
            $invariant,
            "}\n\nstruct Fork1 {\n",
            $first,
            "}\n\n",
            "struct Fork2 {\n  left: Fork1;\n  right: Fork1;\n}\n\n",
            "struct Fork3 {\n  left: Fork2;\n  right: Fork2;\n}\n\n",
            "struct Fork4 {\n  left: Fork3;\n  right: Fork3;\n}\n\n",
            "struct Fork5 {\n  left: Fork4;\n  right: Fork4;\n}\n\n",
            "struct Fork6 {\n  left: Fork5;\n  right: Fork5;\n}\n\n",
            "struct Fork7 {\n  left: Fork6;\n  right: Fork6;\n}\n\n",
            "struct Fork8 {\n  left: Fork7;\n  right: Fork7;\n}\n\n",
            "struct Fork9 {\n  left: Fork8;\n  right: Fork8;\n}\n\n",
            $functions,
            "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        )
        .as_bytes()
    };
}

/// The run a range reference names, counted as a type of its own.
const OVER_LIMIT_RANGE: RepairPair = RepairPair {
    name: "carried-invariant-over-limit-in-a-range.wf",
    rejected: forks!(
        "  invariant small(leaf): leaf.v <= 9_u64;\n",
        "  left: Leaf;\n  right: Leaf;\n",
        "fn keep(trees: &[Fork9]) -> r: unit pure {\n  return unit;\n}\n"
    ),
    rule: "INV-2",
    sentences: &[
        "]: CarriedInvariantOverLimit\n",
        "\n  carrying: &[Fork9]\n",
        "\n  declaring: Leaf\n",
        "\n  path: [_].left.left.left.left.left.left.left.left.left\n",
        "\n  steps: 19\n",
        "\n  allowed_paths: 304\n",
        "\n  mechanical_fix: pass the parts of an element as values of their own in place of `&[Fork9]`, so that no one parameter holds so many of `Leaf`; or hold the values of `Leaf`, or of a type that holds them, in one array in place of repeated fields, since an array's elements are on one path; or remove the invariant from `Leaf` and state its relation in the `requires` and `ensures` clauses of the functions that rely on it\n",
    ],
    repaired: &[
        // The parts of one element as parameters of their own.
        forks!(
            "  invariant small(leaf): leaf.v <= 9_u64;\n",
            "  left: Leaf;\n  right: Leaf;\n",
            "fn keep(left: &Fork8, right: &Fork8) -> r: unit pure {\n  return unit;\n}\n"
        ),
        // The leaves of the first level in one array.
        forks!(
            "  invariant small(leaf): leaf.v <= 9_u64;\n",
            "  both: Array<Leaf, 2>;\n",
            "fn keep(trees: &[Fork9]) -> r: unit pure {\n  return unit;\n}\n"
        ),
        // The relation in the contract of the function that reads it.
        forks!(
            "",
            "  left: Leaf;\n  right: Leaf;\n",
            "fn read(leaf: &Leaf) -> v: u64 reads(leaf) contract {\n  requires leaf^.v <= 9_u64;\n  ensures v <= 9_u64;\n} {\n  return leaf^.v;\n}\n\nfn keep(trees: &[Fork9]) -> r: unit pure {\n  return unit;\n}\n"
        ),
    ],
};

pub(super) const CARRIED_LIMIT: &[RepairPair] = &[
    OVER_LIMIT_RANGE,
    RepairPair {
        name: "carried-invariant-over-limit.wf",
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
    },
];
