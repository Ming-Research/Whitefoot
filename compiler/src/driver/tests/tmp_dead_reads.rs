//! Temporary probe of #2016: whether a header range invariant that reads
//! through an ended reference or a consumed binding proves a false fact.

use super::super::draft_rules::check_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

const TAIL: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// A use of `bad` that would admit an unproved subscript of `xs`.
const CONSUME: &str = r"  ) {
    invariant small: i < 2_u64 {
      use bad(0_u64);
    }
    set out = xs^[i];
    break;
  }
  return out;
}
";

/// Name, the text before the header clause, the clause, whether CONSUME ends
/// it (else the text is whole).
const PROGRAMS: &[(&str, &str, &str, bool)] = &[
    ("0 control: valid reference, false conclusion",
r"fn probe(xs: &Array<u64, 2>, i: u64) -> result: u64 reads(xs) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let old = &a;
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: i < 2_u64", true),
    ("1 element of a cleared window",
r"fn probe(xs: &Array<u64, 2>, i: u64, w: &Slots<Array<u64, 2>, 4>) -> result: u64 reads(xs), writes(w) contract {
  requires w^.len == 1_u64;
} {
  let old = &w^[0_u64];
  clear(window: w);
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: i < 2_u64", true),
    ("2 run of a cleared window",
r"fn probe(xs: &Array<u64, 2>, i: u64, w: &Slots<u64, 4>) -> result: u64 reads(xs), writes(w) contract {
  requires w^.len == 2_u64;
} {
  let old = &w^[0_u64..2_u64];
  clear(window: w);
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: i < 2_u64", true),
    ("3 length of a run of a cleared window",
r"fn probe(xs: &Array<u64, 2>, i: u64, w: &Slots<u64, 4>) -> result: u64 reads(xs), writes(w) contract {
  requires w^.len == 2_u64;
} {
  let old = &w^[0_u64..2_u64];
  clear(window: w);
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..old^.len): k < w^.len", true),
    ("4 payload of a replaced enum",
r"fn probe(xs: &Array<u64, 2>, i: u64, cell: &Option<Array<u64, 2>>) -> result: u64 reads(xs), writes(cell) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let old = &a;
  match &cell^ {
    None() => {
    }
    Some(value: inner) => {
      set old = &inner^;
    }
  }
  set cell^ = None<Array<u64, 2>>();
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: i < 2_u64", true),
    ("4b false header fact over a replaced payload, never used",
r"fn probe(i: u64, cell: &Option<Array<u64, 2>>) -> result: u64 writes(cell) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let old = &a;
  match &cell^ {
    None() => {
    }
    Some(value: inner) => {
      set old = &inner^;
    }
  }
  set cell^ = None<Array<u64, 2>>();
  let out = 0_u64;
  loop (
    invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: i < 2_u64
  ) {
    break;
  }
  return out;
}
", "", false),
    ("4c true header fact over a replaced payload, never used",
r"fn probe(i: u64, cell: &Option<Array<u64, 2>>) -> result: u64 writes(cell) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let old = &a;
  match &cell^ {
    None() => {
    }
    Some(value: inner) => {
      set old = &inner^;
    }
  }
  set cell^ = None<Array<u64, 2>>();
  let out = 0_u64;
  loop (
    invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= old^[k]: 0_u64 <= i
  ) {
    break;
  }
  return out;
}
", "", false),
    ("5 element of a consumed box",
r"fn probe(xs: &Array<u64, 2>, i: u64) -> result: u64 reads(xs) {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  release::<Box<Array<u64>>>(value: move boxed);
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..2_u64) when 0_u64 <= boxed.inner[k]: i < 2_u64", true),
    ("6 length of a consumed box as an endpoint",
r"fn probe(xs: &Array<u64, 2>, i: u64) -> result: u64 reads(xs) {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  release::<Box<Array<u64>>>(value: move boxed);
  let out = 0_u64;
",
"invariant forall bad(k in 0_u64..boxed.inner.len): i < 2_u64", true),
    ("7 body local's storage taken for the outer array, plain conclusion",
r"fn probe(xs: &Array<u64, 2>, stop: Bool) -> result: u64 reads(xs) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let r = &a;
  let done = stop;
  loop (
    invariant forall ones(k in 0_u64..2_u64): r^[k] == 1_u64
  ) {
    if done {
      break;
    }
    let j = a[0_u64];
    let v = xs^[j];
    let t = array_filled::<u64, 2>(value: 1_u64);
    set a[0_u64] = 9_u64;
    set r = &t;
    set done = v == 0_u64;
    continue;
  }
  return 0_u64;
}
", "", false),
    ("8 the same, the fact used in a written step",
r"fn probe(xs: &Array<u64, 2>, stop: Bool) -> result: u64 reads(xs) {
  let a = array_filled::<u64, 2>(value: 1_u64);
  let r = &a;
  let done = stop;
  loop (
    invariant forall ones(k in 0_u64..2_u64): r^[k] == 1_u64
  ) {
    if done {
      break;
    }
    let j = a[0_u64];
    invariant small: j < 2_u64 {
      use ones(0_u64);
    }
    let v = xs^[j];
    let t = array_filled::<u64, 2>(value: 1_u64);
    set a[0_u64] = 9_u64;
    set r = &t;
    set done = v == 0_u64;
    continue;
  }
  return 0_u64;
}
", "", false),
    ("9 refilled window read as its old element",
r"fn probe(xs: &Array<u64, 2>, w: &Slots<Array<u64, 2>, 4>) -> result: u64 reads(xs), writes(w) contract {
  requires w^.len == 1_u64;
} {
  let ones = array_filled::<u64, 2>(value: 1_u64);
  let nines = array_filled::<u64, 2>(value: 9_u64);
  set w^[0_u64] = ones;
  let old = &w^[0_u64];
  clear(window: w);
  place_back(window: w, value: nines);
  let out = 0_u64;
  loop (
    invariant forall kept(k in 0_u64..2_u64): old^[k] == 1_u64
  ) {
    let j = w^[0_u64][0_u64];
    invariant small: j < 2_u64 {
      use kept(0_u64);
    }
    set out = xs^[j];
    break;
  }
  return out;
}
", "", false),
    ("10 consumed box refilled, read by its old reference",
r"fn probe(xs: &Array<u64, 2>) -> result: u64 reads(xs) {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  set boxed = box_array_filled::<u64>(count: 2_u64, value: 9_u64);
  let out = 0_u64;
  loop (
    invariant forall kept(k in 0_u64..2_u64): old^[k] == 1_u64
  ) {
    let j = boxed.inner[0_u64];
    invariant small: j < 2_u64 {
      use kept(0_u64);
    }
    set out = xs^[j];
    break;
  }
  return out;
}
", "", false),
    ("11 false length fact through a replaced box's old reference",
r"fn probe(i: u64) -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 4_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  set boxed = box_array_filled::<u64>(count: 1_u64, value: 9_u64);
  let out = 0_u64;
  loop (
    invariant forall kept(k in 0_u64..4_u64): k < old^.len
  ) {
    invariant small: 3_u64 < boxed.inner.len {
      use kept(3_u64);
    }
    set out = boxed.inner[3_u64];
    break;
  }
  return out;
}
", "", false),
    ("10b false header alone, old contents",
r"fn probe() -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  set boxed = box_array_filled::<u64>(count: 2_u64, value: 9_u64);
  loop (
    invariant forall kept(k in 0_u64..2_u64): old^[k] == 1_u64
  ) {
    break;
  }
  return boxed.inner.len;
}
", "", false),
    ("10c header alone, new contents",
r"fn probe() -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  set boxed = box_array_filled::<u64>(count: 2_u64, value: 9_u64);
  loop (
    invariant forall kept(k in 0_u64..2_u64): old^[k] == 9_u64
  ) {
    break;
  }
  return boxed.inner.len;
}
", "", false),
    ("11b false header alone, old length",
r"fn probe() -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 4_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  set boxed = box_array_filled::<u64>(count: 1_u64, value: 9_u64);
  loop (
    invariant forall kept(k in 0_u64..4_u64): k < old^.len
  ) {
    break;
  }
  return boxed.inner.len;
}
", "", false),
    ("12 use argument reads a consumed box",
r"fn probe(xs: &Array<u64, 2>, i: u64) -> result: u64 reads(xs) contract {
  requires forall same(k in 0_u64..4_u64): i < 2_u64;
} {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  release::<Box<Array<u64>>>(value: move boxed);
  invariant small: i < 2_u64 {
    use same(boxed.inner.len);
  }
  return xs^[i];
}
", "", false),
    ("13 use argument reads an ended reference",
r"fn probe(xs: &Array<u64, 2>, i: u64) -> result: u64 reads(xs) contract {
  requires forall same(k in 0_u64..4_u64): i < 2_u64;
} {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  invariant small: i < 2_u64 {
    use same(old^[0_u64]);
  }
  return xs^[i];
}
", "", false),
    ("14 apart argument reads an ended reference",
r"fn probe(ys: &[u64]) -> result: unit writes(ys) contract {
  requires forall same(k in 0_u64..4_u64): k == k;
} {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let old = &boxed.inner;
  release::<Box<Array<u64>>>(value: move boxed);
  let count = ys^.len;
  for (
    q in 0_u64..count,
    apart(a, b) {
      use same(old^[0_u64]);
    }
  ) {
    set ys^[q] = q;
  }
  return unit;
}
", "", false),
    ("15 nested header reads a reference the outer body ends later",
r"fn probe(w: &Slots<Array<u64, 2>, 4>, again: Bool) -> result: unit writes(w) contract {
  requires w^.len == 1_u64;
} {
  let old = &w^[0_u64];
  let go = again;
  loop {
    loop (
      invariant forall kept(k in 0_u64..2_u64): 0_u64 <= old^[k]
    ) {
      break;
    }
    if go {
      break;
    }
    clear(window: w);
  }
  return unit;
}
", "", false),
    ("16 variant relation over a consumed enum binding",
r"fn take(input: Option<Box<Array<u64>>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let held = Some<Box<Array<u64>>>(value: move boxed);
  let taken = take(input: move held);
  loop (
    invariant forall kept(k in 0_u64..2_u64) when held is Some: 0_u64 <= k
  ) {
    break;
  }
  return 0_u64;
}
", "", false),
    ("17 bare variant relation control, binding live",
r"fn take(input: Option<Box<Array<u64>>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u64 pure {
  let boxed = box_array_filled::<u64>(count: 2_u64, value: 1_u64);
  let held = Some<Box<Array<u64>>>(value: move boxed);
  loop (
    invariant forall kept(k in 0_u64..2_u64) when held is Some: 0_u64 <= k
  ) {
    break;
  }
  let taken = take(input: move held);
  return 0_u64;
}
", "", false),
];

#[test]
fn verdicts() {
    for (name, before, clause, consumed) in PROGRAMS {
        let source = if *consumed {
            format!("{before}  loop (\n    {clause}\n{CONSUME}{TAIL}")
        } else {
            format!("{before}{TAIL}")
        };
        for (rules, label) in [(RuleSet::Active, "active"), (RuleSet::Draft, "draft")] {
            match check_under(&[SourceInput::new("probe.wf", source.as_bytes())], CompilerLimits::default(), rules) {
                Ok(()) => println!("VERDICT {label:6} accept   {name}"),
                Err(failure) => {
                    println!("VERDICT {label:6} {:8} {name}", failure.rule_id().unwrap_or("no-rule"));
                    println!("    {}", format!("{failure}").lines().take(4).map(str::trim).collect::<Vec<_>>().join(" | "));
                }
            }
        }
    }
}
