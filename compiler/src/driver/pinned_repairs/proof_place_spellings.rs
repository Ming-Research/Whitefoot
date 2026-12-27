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
        rule: "REL-5",
        sentences: &[
            "]: RelationNotFormed\n",
            "\n  condition: 1\n",
            "\n  reason: PendingSpawnResult\n",
            "\n  binding: pending\n",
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
        name: "pending-spawn-result-in-a-step.wf",
        rejected: br#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: 1_u8 >= 0_u8 {
    use (pending >= 0_u8);
  }
  let other = 1_u8;
  let seen = pending;
  return std::process::exit_status(code: seen);
}
"#,
        rule: "PRF-1",
        sentences: &[
            "]: RejectedCertificate\n",
            "\n  mechanical_fix: a proof does not join a spawned call. Use its result in the proof only where executable code has joined it, moving a local invariant immediately before that statement if its other operands are available there\n",
        ],
        repaired: &[br#"fn worker() -> out: u8 pure waits {
  return 3_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  let other = 1_u8;
  let seen = pending;
  invariant ready: seen >= 0_u8;
  return std::process::exit_status(code: seen);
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
        rule: "REL-6",
        sentences: &[
            "]: UndischargedRelation\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: change what reaches `need(out: &buffer[0_u64..5_u64], src: &text[0_u64..6_u64])`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `6_u64 <= 5_u64` holds there, or change the operation or clause that poses it\n",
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
