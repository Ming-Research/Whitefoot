//! Certificates whose body reads what an earlier iteration left [PAR-3]: a
//! position only the header's invariant places, which two iterations need not
//! keep apart, and a value one iteration reads and another writes.

use super::RepairPair;

pub(super) const APART_FACTS: &[RepairPair] = &[
    // The writes are apart, and `small` says so only through `counted`, which
    // holds because the iterations before this one completed.
    RepairPair {
        name: "apart-inner-invariant-through-the-header.wf",
        rejected: br#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y + k <= r + done
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = r + 1_u64;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "PAR-3",
        sentences: &[
            "]: UndischargedApart\n",
            "\n  disposition: Unproved\n",
        ],
        repaired: &[
            br#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y <= r
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = r + 1_u64;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y + k <= r + done
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = r + 1_u64;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    // `done` is read as an argument, so it is no accumulator, and every
    // iteration writes it.
    RepairPair {
        name: "apart-call-requirement-through-the-header.wf",
        rejected: br#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let at = same(k: k, done: done);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "PAR-3",
        sentences: &[
            "]: UndischargedApart\n",
            "\n  disposition: Refuted\n",
            "\n  mechanical_fix: two iterations reach the same place at `done` (line 16) and `set done = done +wrap 1_u64;` (line 21): change one of the two accesses so that each iteration reaches places no other iteration reaches, such as an element at the loop's own index\n",
        ],
        repaired: &[
            br#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let at = same(k: k, done: k);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k
  ) {
    let at = same(k: k, done: done);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
