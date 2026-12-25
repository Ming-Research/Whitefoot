//! The rejections of a loop's separation certificate the new checker's
//! answers print under the draft's rules [`crate::RuleSet::Draft`] [PAR-3,
//! PRF-1]: a pair of accesses refuted, with its one repair carried out as
//! written; one not proved apart, which offers none (decision
//! `separation-repairs-only-for-refuted-pairs`); and steps the target does not
//! need. PAR-3 is cited by its active id.

use super::RepairPair;

pub(super) const DRAFT_CERTIFICATES: &[RepairPair] = &[
    RepairPair {
        name: "draft-certificate-refuted.wf",
        rejected: br#"fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {
  if 4_u64 <= cells^.inner.len {
    for (
      k in 0_u64..4_u64,
      apart(i, j) {
      }
    ) {
      set cells^.inner[0_u64] = k;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "RANGE-5",
        sentences: &[
            "]: UndischargedApart\n",
            "\n  pair: the write `set cells^.inner[0_u64] = k;` (line 8) and the write `set cells^.inner[0_u64] = k;` (line 8) of another iteration\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: two iterations reach the same place at `set cells^.inner[0_u64] = k;` (line 8) and `set cells^.inner[0_u64] = k;` (line 8): change one of the two accesses so that each iteration reaches places no other iteration reaches, such as an element at the loop's own index\n",
        ],
        repaired: &[br#"fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {
  if 4_u64 <= cells^.inner.len {
    for (
      k in 0_u64..4_u64,
      apart(i, j) {
      }
    ) {
      set cells^.inner[k] = k;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-certificate-not-proved-apart.wf",
        rejected: br#"fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {
  if 4_u64 <= cells^.inner.len {
    for (
      k in 0_u64..4_u64,
      apart(i, j) {
      }
    ) {
      set cells^.inner[k] = cells^.inner[0_u64];
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "RANGE-5",
        sentences: &[
            "]: UndischargedApart\n",
            "\n  pair: the read `cells^.inner[0_u64]` (line 8) and the write `set cells^.inner[k] = cells^.inner[0_u64];` (line 8) of another iteration\n",
            "\n  disposition: Unproved\n",
        ],
        // A control: the same loop reading its own element.
        repaired: &[br#"fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {
  if 4_u64 <= cells^.inner.len {
    for (
      k in 0_u64..4_u64,
      apart(i, j) {
      }
    ) {
      set cells^.inner[k] = cells^.inner[k];
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "draft-certificate-redundant.wf",
        rejected: br#"fn fill(out: &[u64]) -> result: unit writes(out) contract {
  requires forall same(q in 0_u64..out^.len): out^[q] == out^[q];
} {
  let count = out^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
      use same(i);
    }
  ) {
    set out^[k] = k;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "PRF-1",
        sentences: &[
            "]: RejectedCertificate\n",
            "\n  condition: the certificate is redundant\n  goal: the separation of the accesses of two iterations\n  disposition: Redundant\n",
            "\n  mechanical_fix: delete the certificate's steps, and a local invariant's braces with them, ending the invariant with `;`: the entering state decides the target without them\n",
        ],
        repaired: &[br#"fn fill(out: &[u64]) -> result: unit writes(out) contract {
  requires forall same(q in 0_u64..out^.len): out^[q] == out^[q];
} {
  let count = out^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    set out^[k] = k;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
