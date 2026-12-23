//! Certificates that lack a fact of the body [RANGE-5]: one iteration by
//! itself does not prove an invariant the body states or what an operation or
//! a call in it requires, or a proof there reaches a structural ceiling.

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
        rule: "RANGE-5",
        sentences: &[
            "\n  mechanical_fix: state each invariant one iteration by itself does not prove so that it does, from the iteration's own values, or remove `apart` to leave the loop sequential\n",
            "; one iteration by itself does not prove `",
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
    // `here` rests on what `same` ensures, and only `counted` gives what
    // `same` requires.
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
        rule: "RANGE-5",
        sentences: &[
            "\n  mechanical_fix: give each operation and call whose requirements one iteration by itself does not prove operands for which it proves them, and state each invariant so that it proves it, from the iteration's own values, or remove `apart` to leave the loop sequential\n",
            ", nor what `same(k: k, done: done)` (line 16) requires\n",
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
    // The writes are apart, and only `counted` keeps `done - k` in its domain.
    RepairPair {
        name: "apart-operation-domain-through-the-header.wf",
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
    let spare = done - k;
    let at = spare + k;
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
        rule: "RANGE-5",
        sentences: &[
            "\n  mechanical_fix: give each operation and call whose requirements one iteration by itself does not prove operands for which it proves them, and state each invariant so that it proves it, from the iteration's own values, or remove `apart` to leave the loop sequential\n",
            "; one iteration by itself does not prove what `done - k` (line 11) requires",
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
    let spare = k - k;
    let at = spare + k;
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
            br#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k
  ) {
    let spare = done - k;
    let at = spare + k;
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
    // Seventeen reads select 289 instances of `level`.
    RepairPair {
        name: "apart-body-fact-past-the-instance-ceiling.wf",
        rejected: br#"fn trail(count: u64, cells: &[u64], out: &[u64]) -> result: u64 reads(cells), writes(out) contract {
  requires cells^.len == 40_u64;
  requires count <= out^.len;
  requires forall level(x in 0_u64..cells^.len, y in 0_u64..cells^.len): cells^[x] == cells^[y];
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let next = k + 1_u64;
    set out^[k] = 1_u64;
    if cells^[0_u64] > 5_u64 {
      return done;
    }
    if cells^[1_u64] > 5_u64 {
      return done;
    }
    if cells^[2_u64] > 5_u64 {
      return done;
    }
    if cells^[3_u64] > 5_u64 {
      return done;
    }
    if cells^[4_u64] > 5_u64 {
      return done;
    }
    if cells^[5_u64] > 5_u64 {
      return done;
    }
    if cells^[6_u64] > 5_u64 {
      return done;
    }
    if cells^[7_u64] > 5_u64 {
      return done;
    }
    if cells^[8_u64] > 5_u64 {
      return done;
    }
    if cells^[9_u64] > 5_u64 {
      return done;
    }
    if cells^[10_u64] > 5_u64 {
      return done;
    }
    if cells^[11_u64] > 5_u64 {
      return done;
    }
    if cells^[12_u64] > 5_u64 {
      return done;
    }
    if cells^[13_u64] > 5_u64 {
      return done;
    }
    if cells^[14_u64] > 5_u64 {
      return done;
    }
    if cells^[15_u64] > 5_u64 {
      return done;
    }
    if cells^[16_u64] > 5_u64 {
      return done;
    }
    invariant follows: done <= k;
    set done = next;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "RANGE-5",
        sentences: &[
            "\n  mechanical_fix: remove `apart` to leave the loop sequential, or move the invariant or statement whose proof reached the ceiling ahead of the reads that proof does not need\n",
            " in one iteration by itself reached the 256 instances of one fact one problem holds\n",
        ],
        repaired: &[
            br#"fn trail(count: u64, cells: &[u64], out: &[u64]) -> result: u64 reads(cells), writes(out) contract {
  requires cells^.len == 40_u64;
  requires count <= out^.len;
  requires forall level(x in 0_u64..cells^.len, y in 0_u64..cells^.len): cells^[x] == cells^[y];
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k
  ) {
    let next = k + 1_u64;
    set out^[k] = 1_u64;
    if cells^[0_u64] > 5_u64 {
      return done;
    }
    if cells^[1_u64] > 5_u64 {
      return done;
    }
    if cells^[2_u64] > 5_u64 {
      return done;
    }
    if cells^[3_u64] > 5_u64 {
      return done;
    }
    if cells^[4_u64] > 5_u64 {
      return done;
    }
    if cells^[5_u64] > 5_u64 {
      return done;
    }
    if cells^[6_u64] > 5_u64 {
      return done;
    }
    if cells^[7_u64] > 5_u64 {
      return done;
    }
    if cells^[8_u64] > 5_u64 {
      return done;
    }
    if cells^[9_u64] > 5_u64 {
      return done;
    }
    if cells^[10_u64] > 5_u64 {
      return done;
    }
    if cells^[11_u64] > 5_u64 {
      return done;
    }
    if cells^[12_u64] > 5_u64 {
      return done;
    }
    if cells^[13_u64] > 5_u64 {
      return done;
    }
    if cells^[14_u64] > 5_u64 {
      return done;
    }
    if cells^[15_u64] > 5_u64 {
      return done;
    }
    if cells^[16_u64] > 5_u64 {
      return done;
    }
    invariant follows: done <= k;
    set done = next;
  }
  return done;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn trail(count: u64, cells: &[u64], out: &[u64]) -> result: u64 reads(cells), writes(out) contract {
  requires cells^.len == 40_u64;
  requires count <= out^.len;
  requires forall level(x in 0_u64..cells^.len, y in 0_u64..cells^.len): cells^[x] == cells^[y];
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let next = k + 1_u64;
    set out^[k] = 1_u64;
    invariant follows: done <= k;
    if cells^[0_u64] > 5_u64 {
      return done;
    }
    if cells^[1_u64] > 5_u64 {
      return done;
    }
    if cells^[2_u64] > 5_u64 {
      return done;
    }
    if cells^[3_u64] > 5_u64 {
      return done;
    }
    if cells^[4_u64] > 5_u64 {
      return done;
    }
    if cells^[5_u64] > 5_u64 {
      return done;
    }
    if cells^[6_u64] > 5_u64 {
      return done;
    }
    if cells^[7_u64] > 5_u64 {
      return done;
    }
    if cells^[8_u64] > 5_u64 {
      return done;
    }
    if cells^[9_u64] > 5_u64 {
      return done;
    }
    if cells^[10_u64] > 5_u64 {
      return done;
    }
    if cells^[11_u64] > 5_u64 {
      return done;
    }
    if cells^[12_u64] > 5_u64 {
      return done;
    }
    if cells^[13_u64] > 5_u64 {
      return done;
    }
    if cells^[14_u64] > 5_u64 {
      return done;
    }
    if cells^[15_u64] > 5_u64 {
      return done;
    }
    if cells^[16_u64] > 5_u64 {
      return done;
    }
    set done = next;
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
