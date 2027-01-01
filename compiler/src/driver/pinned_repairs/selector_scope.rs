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
        name: "loop-invariant-named-after-its-loop.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/inv1-neg-loop-range-invariant-name-after-loop.wf"
        ),
        rule: "PRF-2",
        sentences: &[
            "]: RejectedCertificate\n",
            "\n  mechanical_fix: in place of `kept`, name a range requirement of the function, a range invariant of a loop whose body encloses the step, or an invariant the first value's type declares\n",
        ],
        repaired: &[
            br#"fn probe(cells: &Array<u64, 4>, i: u64) -> result: unit pure contract {
  requires i < 4_u64;
  requires forall small(j in 0_u64..4_u64): cells^[j] < 10_u64;
} {
  let count = 0_u64;
  loop @l (
    invariant forall kept(j in 0_u64..4_u64): cells^[j] < 10_u64
  ) {
    set count = count +wrap 1_u64;
    if count < 4_u64 {
    } else {
      break @l;
    }
  }
  invariant bounded: cells^[i] < 10_u64 {
    use small(i);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
