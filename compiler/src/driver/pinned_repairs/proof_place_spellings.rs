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
