//! A postcondition over a result no relation compares, and a header
//! invariant named after its loop.

use super::RepairPair;

pub(super) const SELECTOR_SCOPE: &[RepairPair] = &[
    RepairPair {
        name: "unit-postcondition-remove-define-only-contract.wf",
        rejected: br#"fn invalid() -> result: unit pure contract {
  define zero = 0_i32;
  ensures result == zero;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  mechanical_fix: compare with `==` or `!=` only two values of one equality type, whose parts are integers and variant tags, and compare an integer field of other values on its own\n",
        ],
        repaired: &[br#"fn invalid() -> result: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "counted-header-out-of-scope-auto.wf",
        rejected: include_bytes!("../../../../tests/conformance/cases/inv1-neg-loop-range-invariant-name-after-loop.wf"),
        rule: "PRF-2",
        sentences: &[
            "]: InvisibleUse\n",
            "\n  mechanical_fix: header invariant `kept` can be named only inside its loop body [PRF-2]; its conclusion survives only under the ordinary fact rules [STATE-2]: if AUTO proves this target, remove its proof block; otherwise, if an available relation with in-scope terms supplies the same premise as `kept`, replace `kept` in this use with `(relation)`, keeping `use` and any `k times` coefficient [PRF-1]\n",
        ],
        repaired: &[br#"fn main() -> status: std::process::ExitStatus pure {
  let cursor = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant bounded: cursor <= i
  ) {
    set cursor = cursor + 1_u64;
  }
  invariant after_loop: cursor <= 4_u64;
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
