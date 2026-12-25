//! Temporary probe of #2001: the verdict of each rule set on an invariant
//! that reads an invalid reference or a consumed binding.

use super::super::draft_rules::check_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const PROGRAMS: &[(&str, &str)] = &[
    (
        "range, reference to an ended local, loop entered: dead",
        r"fn probe(again: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  if again {
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &t;
  }
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= r^[k]
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range, reference to an ended local, loop repeated: dead",
        r"fn probe(stop: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  let done = stop;
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= r^[k]
  ) {
    if done {
      break;
    }
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &t;
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "affine, reference to an ended local, loop repeated: dead",
        r"struct Cell {
  value: u8;
}

fn probe(stop: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  let done = stop;
  loop (
    invariant kept: 0_u8 <= r^.value
  ) {
    if done {
      break;
    }
    let t = Cell(value: 2_u8);
    set r = &t;
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "range guard, reference to an ended local: dead",
        r"fn probe(again: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  if again {
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &t;
  }
  loop (
    invariant forall kept(k in 0_u64..2_u64) when r^[k] <= 5_u8: 0_u64 <= k
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range endpoint, owner moved: dead",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  let taken = take(input: move boxed);
  loop (
    invariant forall kept(k in 0_u64..r^.len): 0_u64 <= k
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range endpoint, moved binding: dead",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  let taken = take(input: move boxed);
  loop (
    invariant forall kept(k in 0_u64..boxed.inner.len): 0_u64 <= k
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range, reference to an ended local, loop entered: control",
        r"fn probe(again: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  if again {
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &a;
  }
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= r^[k]
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range, reference to an ended local, loop repeated: control",
        r"fn probe(stop: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  let done = stop;
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= r^[k]
  ) {
    if done {
      break;
    }
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &a;
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "affine, reference to an ended local, loop repeated: control",
        r"struct Cell {
  value: u8;
}

fn probe(stop: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  let done = stop;
  loop (
    invariant kept: 0_u8 <= r^.value
  ) {
    if done {
      break;
    }
    let t = Cell(value: 2_u8);
    set r = &a;
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "range guard, reference to an ended local: control",
        r"fn probe(again: Bool) -> result: u8 pure {
  let a = array_filled::<u8, 2>(value: 1_u8);
  let r = &a;
  if again {
    let t = array_filled::<u8, 2>(value: 2_u8);
    set r = &a;
  }
  loop (
    invariant forall kept(k in 0_u64..2_u64) when r^[k] <= 5_u8: 0_u64 <= k
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range endpoint, owner moved: control",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  loop (
    invariant forall kept(k in 0_u64..r^.len): 0_u64 <= k
  ) {
    break;
  }
  let taken = take(input: move boxed);
  return 0_u8;
}
",
    ),
    (
        "range endpoint, moved binding: control",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  loop (
    invariant forall kept(k in 0_u64..boxed.inner.len): 0_u64 <= k
  ) {
    break;
  }
  let taken = take(input: move boxed);
  return 0_u8;
}
",
    ),
    (
        "range, owner moved and assigned again, old reference reads 0",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  let taken = take(input: move boxed);
  set boxed = box_array_filled::<u8>(count: 2_u64, value: 5_u8);
  loop (
    invariant forall kept(k in 0_u64..2_u64): r^[k] == 0_u8
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "range, owner moved and assigned again, old reference reads 5",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let r = &boxed.inner;
  let taken = take(input: move boxed);
  set boxed = box_array_filled::<u8>(count: 2_u64, value: 5_u8);
  loop (
    invariant forall kept(k in 0_u64..2_u64): r^[k] == 5_u8
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "call at a block's end, other arm ends the reference: control",
        r"struct Cell {
  value: u8;
}

fn zero(p: &u8) -> result: unit writes(p) {
  set p^ = 0_u8;
  return unit;
}

fn probe(again: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  let x = 0_u8;
  if again {
    zero(p: &x);
    invariant kept: 0_u8 <= r^.value;
  } else {
    let t = Cell(value: 2_u8);
    set r = &t;
  }
  return 0_u8;
}
",
    ),
    (
        "after the join of a call's arm and one that ends the reference: dead",
        r"struct Cell {
  value: u8;
}

fn zero(p: &u8) -> result: unit writes(p) {
  set p^ = 0_u8;
  return unit;
}

fn probe(again: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  let x = 0_u8;
  if again {
    zero(p: &x);
  } else {
    let t = Cell(value: 2_u8);
    set r = &t;
  }
  invariant kept: 0_u8 <= r^.value;
  return 0_u8;
}
",
    ),
];

#[test]
fn verdicts() {
    for (name, items) in PROGRAMS {
        let source = format!("{items}{MAIN}");
        for (rules, label) in [(RuleSet::Active, "active"), (RuleSet::Draft, "draft")] {
            match check_under(&[SourceInput::new("probe.wf", source.as_bytes())], CompilerLimits::default(), rules) {
                Ok(()) => println!("VERDICT {label:6} accept   {name}"),
                Err(failure) => {
                    println!("VERDICT {label:6} {:8} {name}", failure.rule_id().unwrap_or("no-rule"));
                    println!("    {}", format!("{failure}").lines().take(3).map(str::trim).collect::<Vec<_>>().join(" | "));
                }
            }
        }
    }
}
