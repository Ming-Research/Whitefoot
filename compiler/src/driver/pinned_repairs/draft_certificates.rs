//! The rejections of a loop's separation certificate the new checker's
//! answers print under the draft's rules [`crate::RuleSet::Draft`] [PAR-3,
//! PRF-1]: a pair of accesses refuted, with its one repair carried out as
//! written; one not proved apart, which offers none (decision
//! `separation-repairs-only-for-refuted-pairs`); steps the target does not
//! need; and a step whose product with an iteration's number the loop's body
//! does not form where it begins. PAR-3 is cited by its active id.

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
            // The first access is the lower iteration's: a read of element 0
            // there is apart from each later write, a write there is not
            // from a later read.
            "\n  pair: the write `set cells^.inner[k] = cells^.inner[0_u64];` (line 8) and the read `cells^.inner[0_u64]` (line 8) of another iteration\n",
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
    RepairPair {
        name: "draft-certificate-product-of-an-iteration.wf",
        rejected: br#"fn mark(bits: &[u64], words: u64, count: u64) -> result: unit writes(bits) contract {
  requires 1_u64 <= words;
} {
  for (
    i in 0_u64..count,
    apart(a, b) {
      use words times (a + 1_u64 <= b);
    }
  ) {
    if words <= 1000_u64 {
      if i <= 1000_u64 {
        let start = words * i;
        if start < bits^.len {
          set bits^[start] = i;
        }
      }
    }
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
            "\n  condition: the product of the multiplicity with the step's term 1 is the result of no exact multiplication of the multiplicity and the loop's binder in the loop's body with its domain derived where the body begins\n",
            "\n  mechanical_fix: compute the product of `words` with the loop's binder in a `let` of the loop's body, with both bounded before the loop or in its header so that the product is proved within its type where the body begins\n",
        ],
        repaired: &[br#"fn mark(bits: &[u64], words: u64, count: u64) -> result: unit writes(bits) contract {
  requires 1_u64 <= words;
  requires words <= 1000_u64;
  requires count <= 1000_u64;
} {
  for (
    i in 0_u64..count,
    apart(a, b) {
      use words times (a + 1_u64 <= b);
    }
  ) {
    let start = words * i;
    if start < bits^.len {
      set bits^[start] = i;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
