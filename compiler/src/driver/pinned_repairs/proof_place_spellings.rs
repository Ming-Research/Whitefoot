//! Source names retained by proof goals and their repair instances.

use super::RepairPair;

pub(super) const PENDING: RepairPair = RepairPair {
        name: "pending-spawn-result.wf",
        rejected: br#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: pending >= 0_u8;
  let other = 1_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
"#,
        rule: "INV-1",
        sentences: &[
            "\n  mechanical_fix: a proof does not join a spawned call. Use its result in the proof only where executable code has joined it, moving a local invariant immediately before that statement if its other operands are available there\n",
        ],
        repaired: &[br#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  let other = 1_u8;
  invariant ready: pending >= 0_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
"#],
    };

pub(super) const PROOF_PLACE_SPELLINGS: &[RepairPair] = &[
    PENDING,
    RepairPair {
        // [ENT-2, INV-1] a measure's subscript read below a subscript is no term.
        name: "nested-measure-offset-in-an-invariant.wf",
        rejected: br#"fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 reads(b) contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
} {
  invariant low: 0_u64 <= a^[b^[i].len].len;
  return b^[i].len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "INV-1",
        sentences: &["\n  mechanical_fix: bind the subscript's value with one `let` before the invariant, and before the loop when the invariant is in a loop header, and write that local as the subscript\n"],
        repaired: &[br#"fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 reads(b) contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
} {
  let row = b^[i].len;
  invariant low: 0_u64 <= a^[row].len;
  return b^[i].len;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // [ENT-2, PRF-1] the same factor in a relation a certificate step writes.
        name: "nested-measure-offset-in-a-step.wf",
        rejected: br#"fn fitted(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64, p: u64, k: u64, j: u64, n: u64, most: u64) -> at: u64 reads(a), reads(b) contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
  requires n <= 1000_u64;
  requires k <= 1000_u64;
  requires p < k;
  requires j < n;
} {
  let row = b^[i].len;
  let span = n * k;
  let base = n * p;
  let at = base + j;
  if a^[row].len <= most {
    invariant fits: base + j + a^[row].len < span + most {
      use n times (p < k);
      use (j < n);
      use (a^[b^[i].len].len <= most);
    }
    return at;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "PRF-1",
        sentences: &["\n  mechanical_fix: bind the subscript's value with one `let` before the invariant, and before the loop when the invariant is in a loop header, and write that local as the subscript\n"],
        repaired: &[br#"fn fitted(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64, p: u64, k: u64, j: u64, n: u64, most: u64) -> at: u64 reads(a), reads(b) contract {
  requires i < b^.len;
  requires b^[i].len < a^.len;
  requires n <= 1000_u64;
  requires k <= 1000_u64;
  requires p < k;
  requires j < n;
} {
  let row = b^[i].len;
  let span = n * k;
  let base = n * p;
  let at = base + j;
  if a^[row].len <= most {
    invariant fits: base + j + a^[row].len < span + most {
      use n times (p < k);
      use (j < n);
      use (a^[row].len <= most);
    }
    return at;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "proof-range-literal-repair-source-spellings.wf",
        rejected: br#"fn need(out: &[u8], src: &[u8]) -> result: unit pure contract {
  requires out^.len >= src^.len;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let buffer = array_filled::<u8, 5>(value: 0_u8);
  let text = array_filled::<u8, 6>(value: 0_u8);
  need(out: &buffer[0_u64..5_u64], src: &text[0_u64..6_u64]);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "FN-8",
        sentences: &[
            "\n  instantiated_goal: buffer[0_u64..5_u64].len >= text[0_u64..6_u64].len\n",
            "\n  mechanical_fix: `buffer[0_u64..5_u64].len >= text[0_u64..6_u64].len` is false for the values that reach this call, so no fact can establish it here: pass arguments that satisfy it, or change the statements or requirements that fix those values\n",
        ],
        repaired: &[
            br#"fn need(out: &[u8], src: &[u8]) -> result: unit pure contract {
  requires out^.len >= src^.len;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let buffer = array_filled::<u8, 5>(value: 0_u8);
  let text = array_filled::<u8, 6>(value: 0_u8);
  need(out: &buffer[0_u64..5_u64], src: &text[0_u64..5_u64]);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn need(out: &[u8], src: &[u8]) -> result: unit pure contract {
  requires out^.len >= src^.len;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let buffer = array_filled::<u8, 6>(value: 0_u8);
  let text = array_filled::<u8, 6>(value: 0_u8);
  need(out: &buffer[0_u64..6_u64], src: &text[0_u64..6_u64]);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
