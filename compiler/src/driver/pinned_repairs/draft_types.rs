//! The repair of a nominal type that contains itself [TYPE-2], printed under
//! the draft's rules [`crate::RuleSet::Draft`] and judged under those rules
//! by the draft run: at a direct cycle, at one of two structs, at one a generic
//! argument closes, whose reported field is not the first on the cycle, and at
//! payload fields. The ledger pins the location of each, but it passes a stop
//! as unsupported, so these pairs are what hold each shape to a rejection.

use super::RepairPair;

pub(super) const DRAFT_TYPES: &[RepairPair] = &[
    RepairPair {
        name: "draft-struct-holds-itself.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/type2-neg-a-struct-holds-itself.wf"
        ),
        rule: "TYPE-2",
        sentences: &[
            "]: NominalContainsItself\n",
            "\n  cycle: [\"Node\"]\n",
            "\n  mechanical_fix: hold the field through a `Box`: write its type as `next: Box<Node>`\n",
        ],
        repaired: &[br#"struct Node {
  weight: u64;
  next: Box<Node>;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-generic-argument-closes-the-cycle.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/type2-neg-a-generic-field-closes-the-cycle.wf"
        ),
        rule: "TYPE-2",
        sentences: &[
            "]: NominalContainsItself\n",
            "\n  cycle: [\"S\", \"P<S>\"]\n",
            "\n  mechanical_fix: hold the field through a `Box`: write its type as `p: Box<P<S>>`\n",
        ],
        repaired: &[br#"struct P<T: drop> {
  x: T;
}

struct S {
  p: Box<P<S>>;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-two-structs-hold-each-other.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/type2-neg-two-structs-hold-each-other.wf"
        ),
        rule: "TYPE-2",
        sentences: &[
            "]: NominalContainsItself\n",
            "\n  cycle: [\"Left\", \"Right\"]\n",
            "\n  mechanical_fix: hold the field through a `Box`: write its type as `next: Box<Right>`\n",
        ],
        repaired: &[br#"struct Left {
  next: Box<Right>;
}

struct Right {
  back: Left;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // The second payload field closes a cycle of its own, which the same
    // repair breaks once the first is held through a `Box`.
    RepairPair {
        name: "draft-enum-payload-holds-its-enum.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/next/cases/type2-neg-an-enum-payload-holds-its-enum.wf"
        ),
        rule: "TYPE-2",
        sentences: &[
            "]: NominalContainsItself\n",
            "\n  cycle: [\"Tree\"]\n",
            "\n  mechanical_fix: hold the field through a `Box`: write its type as `left: Box<Tree>`\n",
        ],
        repaired: &[br#"enum Tree {
  Leaf(value: u64);
  Branch(left: Box<Tree>, right: Box<Tree>);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
