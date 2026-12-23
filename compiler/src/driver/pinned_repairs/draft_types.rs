//! The repair of a nominal type that contains itself [TYPE-2], printed under
//! the draft's rules [`crate::RuleSet::Draft`] and judged under those rules
//! by the draft run: at a direct cycle, and at one a generic argument closes,
//! whose reported field is not the first on the cycle.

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
];
