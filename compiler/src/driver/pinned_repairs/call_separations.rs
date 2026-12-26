//! [EFF-5] the repairs of a call whose substituted entries no admitted
//! family separates, pinned with the programs they produce. The pair form
//! and the harness that compiles every pair are `driver::pinned_repairs`'s;
//! the family lives apart only to keep each file readable.

use super::RepairPair;

pub(super) const CALL_SEPARATIONS: &[RepairPair] = &[
    RepairPair {
        name: "call-separation-computed-argument-source.wf",
        rejected: br#"interface Stage {
  fn write_two(window: &Array<u64, 2>, first: u64, second: u64) -> result: unit writes(window[first]), writes(window[second]);
}

fn outer<interface Stage>(window: &Array<u64, 2>) -> result: unit writes(window) {
  let indices = array_filled::<u64, 2>(value: 0_u64);
  Stage::write_two(window: window, first: indices[0_u64], second: indices[1_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  first: window^[indices[0_u64]]\n  second: window^[indices[1_u64]]\n",
            "\n  mechanical_fix: these two entries of the callee's row may reach overlapping places through one argument, and no fact names the positions this call passes for them: replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[br#"interface Stage {
  fn write_two(window: &Array<u64, 2>, first: u64, second: u64) -> result: unit writes(window);
}

fn outer<interface Stage>(window: &Array<u64, 2>) -> result: unit writes(window) {
  let indices = array_filled::<u64, 2>(value: 0_u64);
  Stage::write_two(window: window, first: indices[0_u64], second: indices[1_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "call-passes-one-place-to-two-arguments.wf",
        rejected: br#"struct Cell {
  value: u64;
}

fn copy_across(source: &Cell, destination: &Cell) -> result: unit reads(source.value), writes(destination.value) {
  let v = source^.value;
  set destination^.value = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = Cell(value: 4_u64);
  copy_across(source: &a, destination: &a);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: pass places that do not overlap, or pass the shared place through one argument only\n",
        ],
        repaired: &[br#"struct Cell {
  value: u64;
}

fn copy_across(source: &Cell, destination: &Cell) -> result: unit reads(source.value), writes(destination.value) {
  let v = source^.value;
  set destination^.value = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = Cell(value: 4_u64);
  let b = Cell(value: 0_u64);
  copy_across(source: &a, destination: &b);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // [EFF-5] compares two entries one argument supplies when their
        // declared positions can tell them apart, and this call gives those
        // positions one value, so the repair is at the call's positions or at
        // the callee's row.
        name: "row-positions-one-call-makes-equal.wf",
        rejected: br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_within(values: &values, i: 1_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: this call gives these two entries of the callee's row the same positions: pass positions this call proves do not overlap, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_within(values: &values, i: 1_u64, j: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  copy_within(values: &values, i: 1_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5] one argument supplies both entries and the two positions
        // are left to the entailment fragment, which cannot prove `a` and `b`
        // distinct here; passing one of the places removes neither entry.
        name: "call-separation-one-argument.wf",
        rejected: br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
} {
  copy_within(values: values, i: a, j: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass positions this call proves distinct, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
  requires a < b;
} {
  copy_within(values: values, i: a, j: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit reads(values[i]), writes(values[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
} {
  copy_within(values: values, i: 0_u64, j: 1_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn copy_within(values: &Array<u8, 4>, i: u64, j: u64) -> result: unit writes(values) contract {
  requires i < 4_u64;
  requires j < 4_u64;
} {
  let observed = values^[i];
  set values^[j] = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
} {
  copy_within(values: values, i: a, j: b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [OWN-7] two ranges one argument supplies are separated when one is
        // proved to end at or before the other starts, or one empty, which the
        // call does not prove of `0..x` and `2..4` [EFF-5].
        name: "call-separation-two-ranges.wf",
        rejected: br#"fn move_run(values: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(values[lo..hi]), writes(values[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &values^[lo..hi];
  let count = run^.len;
  let out = &values^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 4_u64;
} {
  move_run(values: values, lo: 0_u64, hi: x, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn move_run(values: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(values[lo..hi]), writes(values[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &values^[lo..hi];
  let count = run^.len;
  let out = &values^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 2_u64;
} {
  move_run(values: values, lo: 0_u64, hi: x, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn move_run(values: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(values[lo..hi]), writes(values[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &values^[lo..hi];
  let count = run^.len;
  let out = &values^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 4_u64;
} {
  move_run(values: values, lo: 0_u64, hi: 2_u64, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn move_run(values: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit writes(values) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &values^[lo..hi];
  let count = run^.len;
  let out = &values^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 4_u64;
} {
  move_run(values: values, lo: 0_u64, hi: x, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [OWN-7] the same two ranges, supplied by two arguments over one
        // place, so merging the callee's row is no alternative [EFF-5].
        name: "call-separation-two-ranges-two-arguments.wf",
        rejected: br#"fn move_run(source: &Array<u64, 4>, target: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(source[lo..hi]), writes(target[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &source^[lo..hi];
  let count = run^.len;
  let out = &target^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 4_u64;
} {
  move_run(source: values, target: values, lo: 0_u64, hi: x, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart\n",
        ],
        repaired: &[
            br#"fn move_run(source: &Array<u64, 4>, target: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(source[lo..hi]), writes(target[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &source^[lo..hi];
  let count = run^.len;
  let out = &target^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 2_u64;
} {
  move_run(source: values, target: values, lo: 0_u64, hi: x, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn move_run(source: &Array<u64, 4>, target: &Array<u64, 4>, lo: u64, hi: u64, a: u64, b: u64) -> result: unit reads(source[lo..hi]), writes(target[a..b]) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires a <= b;
  requires b <= 4_u64;
} {
  let run = &source^[lo..hi];
  let count = run^.len;
  let out = &target^[a..b];
  if 0_u64 < out^.len {
    set out^[0_u64] = count;
  }
  return unit;
}

fn shift(values: &Array<u64, 4>, x: u64) -> result: unit writes(values) contract {
  requires x <= 4_u64;
} {
  move_run(source: values, target: values, lo: 0_u64, hi: 2_u64, a: 2_u64, b: 4_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  shift(values: &values, x: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [WIN-2] an index beside a window's `next` is separated from it by
        // being below the window's length, which the call does not prove;
        // one argument supplies both entries [EFF-5].
        name: "call-separation-index-beside-next.wf",
        rejected: br#"fn read_then_append(r: &Slots<u64, 4>, i: u64) -> result: u64 reads(r[i]), writes(r.len), writes(r.next) contract {
  requires r^.len < 4_u64;
} {
  let seen = if i < r^.len {
    give r^[i];
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires r^.len < 4_u64;
} {
  let x = read_then_append(r: r, i: k);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  let x = caller(r: &window, k: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the index can be below the window's length here, prove that before this call; otherwise pass an index this call proves below it, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn read_then_append(r: &Slots<u64, 4>, i: u64) -> result: u64 reads(r[i]), writes(r.len), writes(r.next) contract {
  requires r^.len < 4_u64;
} {
  let seen = if i < r^.len {
    give r^[i];
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires r^.len < 4_u64;
} {
  if k < r^.len {
    let x = read_then_append(r: r, i: k);
    return x;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  let x = caller(r: &window, k: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn read_then_append(r: &Slots<u64, 4>, i: u64) -> result: u64 reads(r[i]), writes(r.len), writes(r.next) contract {
  requires r^.len < 4_u64;
} {
  let seen = if i < r^.len {
    give r^[i];
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires r^.len < 4_u64;
  requires 0_u64 < r^.len;
} {
  let x = read_then_append(r: r, i: 0_u64);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  let x = caller(r: &window, k: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn read_then_append(r: &Slots<u64, 4>, i: u64) -> result: u64 writes(r) contract {
  requires r^.len < 4_u64;
} {
  let seen = if i < r^.len {
    give r^[i];
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires r^.len < 4_u64;
} {
  let x = read_then_append(r: r, i: k);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  let x = caller(r: &window, k: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The same [WIN-2] question from two arguments: an interface member's
        // row is declared without a body, so nothing before the call bounds
        // `i` and neither argument writes the window's length.
        name: "call-separation-index-beside-next-two-arguments.wf",
        rejected: br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, i: u64) -> result: u64 reads(x[i]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) {
  let y = Stage::step(x: r, w: r, i: k);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the index can be below the window's length here, prove that before this call; otherwise pass an index this call proves below it\n",
        ],
        repaired: &[
            br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, i: u64) -> result: u64 reads(x[i]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires k < r^.len;
} {
  let y = Stage::step(x: r, w: r, i: k);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, i: u64) -> result: u64 reads(x[i]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, k: u64) -> result: u64 writes(r) contract {
  requires 0_u64 < r^.len;
} {
  let y = Stage::step(x: r, w: r, i: 0_u64);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [OWN-7] an index beside a range one argument supplies is separated
        // from it once proved outside it, which this call does not prove
        // [EFF-5].
        name: "call-separation-index-beside-range.wf",
        rejected: br#"fn record_run(values: &Array<u64, 4>, start: u64, end: u64, slot: u64) -> result: unit reads(values[start..end]), writes(values[slot]) contract {
  requires start <= end;
  requires end <= 4_u64;
  requires slot < 4_u64;
} {
  let run = &values^[start..end];
  let length = run^.len;
  set values^[slot] = length;
  return unit;
}

fn outer(values: &Array<u64, 4>, lo: u64, hi: u64, at: u64) -> result: unit writes(values) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires at < 4_u64;
} {
  record_run(values: values, start: lo, end: hi, slot: at);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  outer(values: &values, lo: 0_u64, hi: 2_u64, at: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the index can lie outside the range here, prove before this call that it is below the range's start or at or after its end; otherwise pass positions this call proves apart, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn record_run(values: &Array<u64, 4>, start: u64, end: u64, slot: u64) -> result: unit reads(values[start..end]), writes(values[slot]) contract {
  requires start <= end;
  requires end <= 4_u64;
  requires slot < 4_u64;
} {
  let run = &values^[start..end];
  let length = run^.len;
  set values^[slot] = length;
  return unit;
}

fn outer(values: &Array<u64, 4>, lo: u64, hi: u64, at: u64) -> result: unit writes(values) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires at < 4_u64;
} {
  if hi <= at {
    record_run(values: values, start: lo, end: hi, slot: at);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  outer(values: &values, lo: 0_u64, hi: 2_u64, at: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn record_run(values: &Array<u64, 4>, start: u64, end: u64, slot: u64) -> result: unit reads(values[start..end]), writes(values[slot]) contract {
  requires start <= end;
  requires end <= 4_u64;
  requires slot < 4_u64;
} {
  let run = &values^[start..end];
  let length = run^.len;
  set values^[slot] = length;
  return unit;
}

fn outer(values: &Array<u64, 4>, lo: u64, hi: u64, at: u64) -> result: unit writes(values) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires at < 4_u64;
} {
  record_run(values: values, start: 0_u64, end: 2_u64, slot: 3_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  outer(values: &values, lo: 0_u64, hi: 2_u64, at: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn record_run(values: &Array<u64, 4>, start: u64, end: u64, slot: u64) -> result: unit writes(values) contract {
  requires start <= end;
  requires end <= 4_u64;
  requires slot < 4_u64;
} {
  let run = &values^[start..end];
  let length = run^.len;
  set values^[slot] = length;
  return unit;
}

fn outer(values: &Array<u64, 4>, lo: u64, hi: u64, at: u64) -> result: unit writes(values) contract {
  requires lo <= hi;
  requires hi <= 4_u64;
  requires at < 4_u64;
} {
  record_run(values: values, start: lo, end: hi, slot: at);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 0_u64);
  outer(values: &values, lo: 0_u64, hi: 2_u64, at: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [WIN-2] a range beside a window's `next` is separated from it once
        // proved to end at or below the window's length.
        name: "call-separation-range-beside-next.wf",
        rejected: br#"fn count_then_push(r: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(r[lo..hi]), writes(r.len), writes(r.next) contract {
  requires lo <= hi;
  requires r^.len < 4_u64;
} {
  let seen = if hi <= r^.len {
    let run = &r^[lo..hi];
    give run^.len;
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) contract {
  requires a <= b;
  requires r^.len < 4_u64;
} {
  let x = count_then_push(r: r, lo: a, hi: b);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  place_back(window: &window, value: 6_u64);
  let x = caller(r: &window, a: 0_u64, b: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the range can end at or below the window's length here, prove that before this call; otherwise pass a range this call proves ends there, or replace the callee's row entries at or below their common path with one `writes` entry of that path\n",
        ],
        repaired: &[
            br#"fn count_then_push(r: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(r[lo..hi]), writes(r.len), writes(r.next) contract {
  requires lo <= hi;
  requires r^.len < 4_u64;
} {
  let seen = if hi <= r^.len {
    let run = &r^[lo..hi];
    give run^.len;
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) contract {
  requires a <= b;
  requires r^.len < 4_u64;
} {
  if b <= r^.len {
    let x = count_then_push(r: r, lo: a, hi: b);
    return x;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  place_back(window: &window, value: 6_u64);
  let x = caller(r: &window, a: 0_u64, b: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn count_then_push(r: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(r[lo..hi]), writes(r.len), writes(r.next) contract {
  requires lo <= hi;
  requires r^.len < 4_u64;
} {
  let seen = if hi <= r^.len {
    let run = &r^[lo..hi];
    give run^.len;
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) contract {
  requires a <= b;
  requires r^.len < 4_u64;
} {
  let x = count_then_push(r: r, lo: 0_u64, hi: 0_u64);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  place_back(window: &window, value: 6_u64);
  let x = caller(r: &window, a: 0_u64, b: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn count_then_push(r: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 writes(r) contract {
  requires lo <= hi;
  requires r^.len < 4_u64;
} {
  let seen = if hi <= r^.len {
    let run = &r^[lo..hi];
    give run^.len;
  } else {
    give 0_u64;
  }
  place_back(window: r, value: seen);
  return seen;
}

fn caller(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) contract {
  requires a <= b;
  requires r^.len < 4_u64;
} {
  let x = count_then_push(r: r, lo: a, hi: b);
  return x;
}

fn main() -> status: std::process::ExitStatus pure {
  let window = slots_new::<u64, 4>();
  place_back(window: &window, value: 5_u64);
  place_back(window: &window, value: 6_u64);
  let x = caller(r: &window, a: 0_u64, b: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The index-beside-range question from two arguments of an interface
        // member's row, whose declaration bounds none of its positions.
        name: "call-separation-index-beside-range-two-arguments.wf",
        rejected: br#"interface Stage {
  fn step(x: &Array<u64, 4>, y: &Array<u64, 4>, lo: u64, hi: u64, i: u64) -> result: u64 reads(x[lo..hi]), writes(y[i]);
}

fn outer<interface Stage>(r: &Array<u64, 4>, a: u64, b: u64, k: u64) -> result: u64 writes(r) {
  let y = Stage::step(x: r, y: r, lo: a, hi: b, i: k);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the index can lie outside the range here, prove before this call that it is below the range's start or at or after its end; otherwise pass positions this call proves apart\n",
        ],
        repaired: &[
            br#"interface Stage {
  fn step(x: &Array<u64, 4>, y: &Array<u64, 4>, lo: u64, hi: u64, i: u64) -> result: u64 reads(x[lo..hi]), writes(y[i]);
}

fn outer<interface Stage>(r: &Array<u64, 4>, a: u64, b: u64, k: u64) -> result: u64 writes(r) {
  if b <= k {
    let y = Stage::step(x: r, y: r, lo: a, hi: b, i: k);
    return y;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"interface Stage {
  fn step(x: &Array<u64, 4>, y: &Array<u64, 4>, lo: u64, hi: u64, i: u64) -> result: u64 reads(x[lo..hi]), writes(y[i]);
}

fn outer<interface Stage>(r: &Array<u64, 4>, a: u64, b: u64, k: u64) -> result: u64 writes(r) {
  let y = Stage::step(x: r, y: r, lo: 0_u64, hi: 2_u64, i: 3_u64);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // The range-beside-`next` question from two arguments.
        name: "call-separation-range-beside-next-two-arguments.wf",
        rejected: br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(x[lo..hi]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) {
  let y = Stage::step(x: r, w: r, lo: a, hi: b);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the range can end at or below the window's length here, prove that before this call; otherwise pass a range this call proves ends there\n",
        ],
        repaired: &[
            br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(x[lo..hi]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) {
  if b <= r^.len {
    let y = Stage::step(x: r, w: r, lo: a, hi: b);
    return y;
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"interface Stage {
  fn step(x: &Slots<u64, 4>, w: &Slots<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(x[lo..hi]), reads(w.len), writes(w.next);
}

fn outer<interface Stage>(r: &Slots<u64, 4>, a: u64, b: u64) -> result: u64 writes(r) {
  let y = Stage::step(x: r, w: r, lo: 0_u64, hi: 0_u64);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5] two arguments name elements of one array at positions the
        // entailment fragment cannot prove distinct.
        name: "call-separation-two-arguments.wf",
        rejected: br#"fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let observed = source^;
  set destination^ = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
} {
  copy_across(source: &values^[a], destination: &values^[b]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let observed = source^;
  set destination^ = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
  requires a < b;
} {
  copy_across(source: &values^[a], destination: &values^[b]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let observed = source^;
  set destination^ = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, a: u64, b: u64) -> result: unit writes(values) contract {
  requires a < 4_u64;
  requires b < 4_u64;
} {
  copy_across(source: &values^[0_u64], destination: &values^[1_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  shift(values: &values, a: 1_u64, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "call-separation-below-different-range-frames.wf",
        rejected: include_bytes!("../../../../tests/conformance/cases/eff5-neg-ranges-below-different-range-frames-overlap.wf"),
        rule: "EFF-5",
        sentences: &[
            "\n  residual: values^[a..b] and values^[c..d] select different storage (one ends before the other starts, or one is empty)\n",
            "\n  mechanical_fix: when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart\n",
        ],
        repaired: &[br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn copy_len(src: &[u64], dst: &[u64]) -> result: unit reads(src), writes(dst) {
  let n = src^.len;
  if 0_u64 < dst^.len {
    set dst^[0_u64] = n;
  }
  return unit;
}

fn copy_between(values: &Array<u64, 8>, a: u64, b: u64, c: u64, d: u64) -> result: unit writes(values) contract {
  requires a <= b;
  requires b <= 8_u64;
  requires c <= d;
  requires d <= 8_u64;
  requires b <= c;
} {
  let left = &values^[a..b];
  let right = &values^[c..d];
  if 2_u64 <= left^.len {
    if 4_u64 <= right^.len {
      copy_len(src: &left^[0_u64..2_u64], dst: &right^[2_u64..4_u64]);
    }
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 8>(value: 1_u64);
  copy_between(values: &values, a: 0_u64, b: 2_u64, c: 2_u64, d: 6_u64);
  return exit_status(code: 0_u8);
}
"#, br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn copy_len(src: &[u64], dst: &[u64]) -> result: unit reads(src), writes(dst) {
  let n = src^.len;
  if 0_u64 < dst^.len {
    set dst^[0_u64] = n;
  }
  return unit;
}

fn copy_between(values: &Array<u64, 8>, a: u64, b: u64, c: u64, d: u64) -> result: unit writes(values) contract {
  requires a <= b;
  requires b <= 8_u64;
  requires c <= d;
  requires d <= 8_u64;
} {
  let left = &values^[a..b];
  let right = &values^[c..d];
  if 4_u64 <= left^.len {
    if 4_u64 <= right^.len {
      copy_len(src: &left^[0_u64..2_u64], dst: &left^[2_u64..4_u64]);
    }
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 8>(value: 1_u64);
  copy_between(values: &values, a: 2_u64, b: 6_u64, c: 0_u64, d: 4_u64);
  return exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // Equal endpoint spellings do not make two formation steps one.
        // Use one frame for both adjacent runs instead of trying to prove
        // their already ordered inner endpoints again.
        name: "call-separation-below-separately-formed-same-endpoint-frames.wf",
        rejected: br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn copy_len(src: &[u64], dst: &[u64]) -> result: unit reads(src), writes(dst) {
  let n = src^.len;
  if 0_u64 < dst^.len {
    set dst^[0_u64] = n;
  }
  return unit;
}

fn copy_between(values: &Array<u64, 8>, a: u64, b: u64, c: u64, d: u64) -> result: unit writes(values) contract {
  requires a <= b;
  requires b <= 8_u64;
  requires c <= d;
  requires d <= 8_u64;
} {
  let left = &values^[a..b];
  let right = &values^[a..b];
  if 2_u64 <= left^.len {
    if 4_u64 <= right^.len {
      copy_len(src: &left^[0_u64..2_u64], dst: &right^[2_u64..4_u64]);
    }
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 8>(value: 1_u64);
  copy_between(values: &values, a: 2_u64, b: 6_u64, c: 0_u64, d: 4_u64);
  return exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  residual: values^[a..b] and values^[a..b] select different storage (one ends before the other starts, or one is empty)\n",
            "\n  mechanical_fix: when the two ranges can lie apart here, prove before this call that one ends at or before the other starts, or that one is empty; otherwise pass ranges this call proves apart\n",
        ],
        repaired: &[br#"alias ExitStatus = std::process::ExitStatus;
alias exit_status = std::process::exit_status;

fn copy_len(src: &[u64], dst: &[u64]) -> result: unit reads(src), writes(dst) {
  let n = src^.len;
  if 0_u64 < dst^.len {
    set dst^[0_u64] = n;
  }
  return unit;
}

fn copy_between(values: &Array<u64, 8>, a: u64, b: u64, c: u64, d: u64) -> result: unit writes(values) contract {
  requires a <= b;
  requires b <= 8_u64;
  requires c <= d;
  requires d <= 8_u64;
} {
  let left = &values^[a..b];
  if 4_u64 <= left^.len {
    copy_len(src: &left^[0_u64..2_u64], dst: &left^[2_u64..4_u64]);
  }
  return unit;
}

fn main() -> status: ExitStatus pure {
  let values = array_filled::<u64, 8>(value: 1_u64);
  copy_between(values: &values, a: 2_u64, b: 6_u64, c: 0_u64, d: 4_u64);
  return exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        // [EFF-5, WIN-2] a struct field below a window part keeps the declared name in both places the rejection prints, whose type the part leaves as the element type.
        name: "call-separation-struct-field-below-window-part.wf",
        rejected: br#"struct Pair {
  a: u64;
  b: u64;
}

interface Stage {
  fn touch(a: &Slots<Pair, 4>, b: &Slots<Pair, 4>) -> result: u64 reads(a.last.a), reads(a.len), reads(b.len), writes(b.last.a);
}

fn outer<interface Stage>(items: &Slots<Pair, 4>) -> result: u64 writes(items) {
  let y = Stage::touch(a: items, b: items);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  first: items^.last.a\n  second: items^.last.a\n",
            "\n  mechanical_fix: pass places that do not overlap, or pass the shared place through one argument only\n",
        ],
        repaired: &[
            br#"struct Pair {
  a: u64;
  b: u64;
}

interface Stage {
  fn touch(a: &Slots<Pair, 4>, b: &Slots<Pair, 4>) -> result: u64 reads(a.last.a), reads(a.len), reads(b.len), writes(b.last.a);
}

fn outer<interface Stage>(items: &Slots<Pair, 4>, other: &Slots<Pair, 4>) -> result: u64 reads(items.last.a), reads(items.len), reads(other.len), writes(other.last.a) {
  let y = Stage::touch(a: items, b: other);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, WIN-2] a variant and its payload field below a window part print their declared names.
        name: "call-separation-payload-below-window-part.wf",
        rejected: br#"enum Shape {
  Dot(x: u64);
  Box2(w: u64, h: u64);
}

interface Stage {
  fn touch(a: &Slots<Shape, 4>, b: &Slots<Shape, 4>) -> result: u64 reads(a.last.Box2.h), reads(a.len), reads(b.len), writes(b.last.Box2.h);
}

fn outer<interface Stage>(items: &Slots<Shape, 4>) -> result: u64 writes(items) {
  let y = Stage::touch(a: items, b: items);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  first: items^.last.Box2.h\n  second: items^.last.Box2.h\n",
            "\n  mechanical_fix: pass places that do not overlap, or pass the shared place through one argument only\n",
        ],
        repaired: &[
            br#"enum Shape {
  Dot(x: u64);
  Box2(w: u64, h: u64);
}

interface Stage {
  fn touch(a: &Slots<Shape, 4>, b: &Slots<Shape, 4>) -> result: u64 reads(a.last.Box2.h), reads(a.len), reads(b.len), writes(b.last.Box2.h);
}

fn outer<interface Stage>(items: &Slots<Shape, 4>, other: &Slots<Shape, 4>) -> result: u64 reads(items.last.Box2.h), reads(items.len), reads(other.len), writes(other.last.Box2.h) {
  let y = Stage::touch(a: items, b: other);
  return y;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, SHARE-2] the entries run of a key set holds `Option` entries, so the place below its subscript names the variant and its payload field; the captured key-set subscript has no source spelling and prints as `?`.
        name: "call-separation-entries-run-payload.wf",
        rejected: br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn work(t: &ConcurrentHashMap<Pair>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(keys), writes(t) {
  let entries = &t^[keys^];
  if i < entries^.len {
    if j < entries^.len {
      match &entries^[i] {
        Some(value: x) => {
          match &entries^[j] {
            Some(value: y) => {
              copy_across(source: &x^.a, destination: &y^.a);
            }
            None() => {
            }
          }
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  atomic t = &store {
    work(t: t, keys: &keys, i: 0_u64, j: 1_u64);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  residual: t^[‹a computed value with no source spelling›][i].Some.value.a and t^[‹a computed value with no source spelling›][j].Some.value.a require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn work(t: &ConcurrentHashMap<Pair>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(keys), writes(t) {
  let entries = &t^[keys^];
  if i == j {
    return unit;
  }
  if i < entries^.len {
    if j < entries^.len {
      match &entries^[i] {
        Some(value: x) => {
          match &entries^[j] {
            Some(value: y) => {
              copy_across(source: &x^.a, destination: &y^.a);
            }
            None() => {
            }
          }
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  atomic t = &store {
    work(t: t, keys: &keys, i: 0_u64, j: 1_u64);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, SHARE-2] an atomic binder over a key set's entries is written `es`, so its own subscript is not part of the spelling a writer reads back.
        name: "call-separation-atomic-entries-binder.wf",
        rejected: br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn run(store: &Shared<ConcurrentHashMap<Pair>>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(store), reads(keys) waits {
  if i == 7_u64 {
    return unit;
  }
  atomic es = &store^[keys^] {
    if i < es^.len {
      if j < es^.len {
        match &es^[i] {
          Some(value: x) => {
            match &es^[j] {
              Some(value: y) => {
                copy_across(source: &x^.a, destination: &y^.a);
              }
              None() => {
              }
            }
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  run(store: &store, keys: &keys, i: 0_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  residual: es^[i].Some.value.a and es^[j].Some.value.a require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 3> =[97_u8, 98_u8, 99_u8];

struct Pair {
  a: u8;
  b: u8;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn run(store: &Shared<ConcurrentHashMap<Pair>>, keys: &KeySet, i: u64, j: u64) -> result: unit reads(store), reads(keys) waits {
  if i == j {
    return unit;
  }
  atomic es = &store^[keys^] {
    if i < es^.len {
      if j < es^.len {
        match &es^[i] {
          Some(value: x) => {
            match &es^[j] {
              Some(value: y) => {
                copy_across(source: &x^.a, destination: &y^.a);
              }
              None() => {
              }
            }
          }
          None() => {
          }
        }
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 3_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let keys = key_set_new(capacity: 3_u64);
  for @each (i in 0_u64..3_u64) {
    let end = i + 1_u64;
    let at = key_set_insert(keys: &keys, key: &names[i..end]);
  }
  run(store: &store, keys: &keys, i: 0_u64, j: 1_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, SHARE-2] two atomic binders over map entries differ only at each binder's own key subscript, a position no fact names, so no position separates the pair and the call is refused at once; each binder is spelled as written, without that subscript.
        name: "call-separation-atomic-entry-binders.wf",
        rejected: br#"const names: Array<u8, 2> =[97_u8, 98_u8];

struct Pair {
  a: u64;
  b: u64;
}

fn copy_across(source: &u64, destination: &u64) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let k = &names[0_u64..1_u64];
  atomic e = &store[k], f = &store[k] {
    match &e^ {
      Some(value: x) => {
        match &f^ {
          Some(value: y) => {
            copy_across(source: &x^.a, destination: &y^.a);
          }
          None() => {
          }
        }
      }
      None() => {
      }
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  first: e^.Some.value.a\n  second: f^.Some.value.a\n",
            "\n  mechanical_fix: pass places that do not overlap, or pass the shared place through one argument only\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

struct Pair {
  a: u64;
  b: u64;
}

fn copy_across(source: &u64, destination: &u64) -> result: unit reads(source), writes(destination) {
  let v = source^;
  set destination^ = v;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Pair>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<Pair>>(value: move store_map);
  let k = &names[0_u64..1_u64];
  atomic e = &store[k], f = &store[k] {
    match &e^ {
      Some(value: x) => {
        match &f^ {
          Some(value: y) => {
            copy_across(source: &x^.a, destination: &y^.b);
          }
          None() => {
          }
        }
      }
      None() => {
      }
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, SHARE-2] the callee writes the key set that selects the
        // entries another argument names.
        name: "eff5-neg-key-set-written-through-another-argument.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/eff5-neg-key-set-written-through-another-argument.wf"
        ),
        rule: "EFF-5",
        sentences: &[
            "\n  first: keys^\n  second: keys^\n",
            "\n  mechanical_fix: pass entries selected by a key set this call neither writes nor consumes, or make the write before forming the entries reference\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), reads(other), writes(keys) {
  let entries = &m^[other^];
  return fill(entries: entries, keys: keys);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn count(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  let entries = &m^[keys^];
  return count(entries: entries);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, SHARE-2] the same for a holder a loop rebinds, whose key
        // sets carry the header's identities: the set is still what is named.
        name: "eff5-neg-key-set-written-beside-entries-a-loop-rebinds.wf",
        rejected: br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet, n: u64) -> result: u64 reads(m), reads(other), writes(keys) {
  let entries = &m^[keys^];
  for @each (i in 0_u64..n) {
    if i == 1_u64 {
      return fill(entries: entries, keys: keys);
    }
    set entries = &m^[other^];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  first: keys^\n  second: keys^\n",
            "\n  mechanical_fix: pass entries selected by a key set this call neither writes nor consumes, or make the write before forming the entries reference\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet, n: u64) -> result: u64 reads(m), reads(other), writes(keys) {
  let entries = &m^[other^];
  for @each (i in 0_u64..n) {
    if i == 1_u64 {
      return fill(entries: entries, keys: keys);
    }
    set entries = &m^[other^];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn count(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet, n: u64) -> result: u64 reads(m), reads(other), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  let entries = &m^[keys^];
  for @each (i in 0_u64..n) {
    if i == 1_u64 {
      return count(entries: entries);
    }
    set entries = &m^[other^];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, REF-1] the loop rewrites the index that selected the set,
        // so the index's name no longer says which set it was.
        name: "eff5-neg-key-set-selected-by-an-index-a-loop-rewrites.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/eff5-neg-key-set-selected-by-an-index-a-loop-rewrites.wf"
        ),
        rule: "EFF-5",
        sentences: &[
            "\n  residual: sets^[j] and sets^[‹the value of i before it was rewritten›] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, j: u64, k: u64) -> result: u64 reads(m), writes(sets) contract {
  requires 0_u64 < sets^.len;
  requires j < sets^.len;
} {
  let i = 0_u64;
  let i0 = i;
  let chosen = &sets^[i0];
  let entries = &m^[chosen^];
  loop {
    if i0 != j {
      return fill(entries: entries, keys: &sets^[j]);
    }
    set i = k;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, other: &KeySet, j: u64, k: u64) -> result: u64 reads(m), reads(sets), writes(other) contract {
  requires 0_u64 < sets^.len;
} {
  let i = 0_u64;
  let chosen = &sets^[i];
  let entries = &m^[chosen^];
  loop {
    if i != j {
      return fill(entries: entries, keys: other);
    }
    set i = k;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        // [EFF-5, REF-1] one arm rewrites the index that selected the set;
        // after the join its name no longer says which set it was.
        name: "eff5-neg-key-set-selected-by-an-index-one-arm-rewrites.wf",
        rejected: br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, pick: Bool, j: u64, k: u64) -> result: u64 reads(m), writes(sets) contract {
  requires 0_u64 < sets^.len;
  requires j < sets^.len;
} {
  let i = 0_u64;
  let skipped = 0_u64;
  let chosen = &sets^[i];
  let entries = &m^[chosen^];
  if pick {
    set skipped = 1_u64;
  } else {
    set i = k;
  }
  if i != j {
    return fill(entries: entries, keys: &sets^[j]);
  }
  return skipped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "\n  residual: sets^[j] and sets^[‹the value of i before it was rewritten›] require their captured indices to be distinct\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, pick: Bool, j: u64, k: u64) -> result: u64 reads(m), writes(sets) contract {
  requires 0_u64 < sets^.len;
  requires j < sets^.len;
} {
  let i = 0_u64;
  let skipped = 0_u64;
  let i0 = i;
  let chosen = &sets^[i0];
  let entries = &m^[chosen^];
  if pick {
    set skipped = 1_u64;
  } else {
    set i = k;
  }
  if i0 != j {
    return fill(entries: entries, keys: &sets^[j]);
  }
  return skipped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  key_set_insert(keys: keys, key: &names[0_u64..1_u64]);
  return entries^.len;
}

fn call(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 2>, other: &KeySet, pick: Bool, j: u64, k: u64) -> result: u64 reads(m), reads(sets), writes(other) contract {
  requires 0_u64 < sets^.len;
} {
  let i = 0_u64;
  let skipped = 0_u64;
  let chosen = &sets^[i];
  let entries = &m^[chosen^];
  if pick {
    set skipped = 1_u64;
  } else {
    set i = k;
  }
  if i != j {
    return fill(entries: entries, keys: other);
  }
  return skipped;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
