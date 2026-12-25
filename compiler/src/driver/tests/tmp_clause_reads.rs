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
        "cleared reference, statement: dead",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  clear(window: &bytes.inner);
  invariant kept: 0_u8 <= old^.value;
  return 0_u8;
}
",
    ),
    (
        "cleared reference, r^ == r^: dead",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  clear(window: &bytes.inner);
  invariant kept: old^.value == old^.value;
  return 0_u8;
}
",
    ),
    (
        "cleared reference, range clause: dead",
        r"fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Array<u8, 2>>(capacity: 4_u64);
  let pair = array_filled::<u8, 2>(value: 65_u8);
  place_back(window: &bytes.inner, value: pair);
  let old = &bytes.inner[0_u64];
  clear(window: &bytes.inner);
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= old^[k]
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, loop entered: dead",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  clear(window: &bytes.inner);
  loop (
    invariant kept: 0_u8 <= old^.value
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, counted loop entered: dead",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  clear(window: &bytes.inner);
  for (
    i in 0_u64..3_u64,
    invariant kept: 0_u8 <= old^.value
  ) {
    let seen = i;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, loop repeated: dead",
        r"struct Cell {
  value: u8;
}

fn probe(stop: Bool) -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  let done = stop;
  loop (
    invariant kept: 0_u8 <= old^.value
  ) {
    if done {
      break;
    }
    clear(window: &bytes.inner);
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "moved struct, statement: dead",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let token = Token(value: 1_u8);
  let first = close(input: move token);
  invariant kept: 0_u8 <= token.value;
  return 0_u8;
}
",
    ),
    (
        "moved struct, loop entered: dead",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let token = Token(value: 1_u8);
  let first = close(input: move token);
  loop (
    invariant kept: 0_u8 <= token.value
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "moved array, range clause: dead",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  let taken = take(input: move boxed);
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= boxed.inner[k]
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "moved window, statement: dead",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let run = slots_new::<Token, 2>();
  free_empty(window: move run);
  invariant kept: 0_u64 <= run.len;
  return 0_u8;
}
",
    ),
    (
        "moved window, loop entered: dead",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let run = slots_new::<Token, 2>();
  free_empty(window: move run);
  loop (
    invariant kept: 0_u64 <= run.len
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "reference to an ended local, after its block: dead",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  if again {
    let t = Cell(value: 2_u8);
    set r = &t;
  }
  invariant kept: 0_u8 <= r^.value;
  return 0_u8;
}
",
    ),
    (
        "reference to an ended inner local, outer block's end: dead",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool, other: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  if again {
    if other {
      let t = Cell(value: 2_u8);
      set r = &t;
    }
    invariant kept: 0_u8 <= r^.value;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, block's end: dead",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool) -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  if again {
    let old = &bytes.inner[0_u64];
    clear(window: &bytes.inner);
    invariant kept: 0_u8 <= old^.value;
  }
  return 0_u8;
}
",
    ),
    (
        "moved struct, block's end: dead",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe(again: Bool) -> result: u8 pure {
  if again {
    let token = Token(value: 1_u8);
    let first = close(input: move token);
    invariant kept: 0_u8 <= token.value;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, statement: control",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  invariant kept: 0_u8 <= old^.value;
  return 0_u8;
}
",
    ),
    (
        "cleared reference, r^ == r^: control",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  invariant kept: old^.value == old^.value;
  return 0_u8;
}
",
    ),
    (
        "cleared reference, range clause: control",
        r"fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Array<u8, 2>>(capacity: 4_u64);
  let pair = array_filled::<u8, 2>(value: 65_u8);
  place_back(window: &bytes.inner, value: pair);
  let old = &bytes.inner[0_u64];
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= old^[k]
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, loop entered: control",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  loop (
    invariant kept: 0_u8 <= old^.value
  ) {
    break;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, counted loop entered: control",
        r"struct Cell {
  value: u8;
}

fn probe() -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  for (
    i in 0_u64..3_u64,
    invariant kept: 0_u8 <= old^.value
  ) {
    let seen = i;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, loop repeated: control",
        r"struct Cell {
  value: u8;
}

fn probe(stop: Bool) -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  let done = stop;
  loop (
    invariant kept: 0_u8 <= old^.value
  ) {
    if done {
      break;
    }
    set done = True();
    continue;
  }
  return 0_u8;
}
",
    ),
    (
        "moved struct, statement: control",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let token = Token(value: 1_u8);
  invariant kept: 0_u8 <= token.value;
  let first = close(input: move token);
  return 0_u8;
}
",
    ),
    (
        "moved struct, loop entered: control",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let token = Token(value: 1_u8);
  loop (
    invariant kept: 0_u8 <= token.value
  ) {
    break;
  }
  let first = close(input: move token);
  return 0_u8;
}
",
    ),
    (
        "moved array, range clause: control",
        r"fn take(input: Box<Array<u8>>) -> result: u8 pure {
  return 0_u8;
}

fn probe() -> result: u8 pure {
  let boxed = box_array_filled::<u8>(count: 2_u64, value: 0_u8);
  loop (
    invariant forall kept(k in 0_u64..2_u64): 0_u8 <= boxed.inner[k]
  ) {
    break;
  }
  let taken = take(input: move boxed);
  return 0_u8;
}
",
    ),
    (
        "moved window, statement: control",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let run = slots_new::<Token, 2>();
  invariant kept: 0_u64 <= run.len;
  free_empty(window: move run);
  return 0_u8;
}
",
    ),
    (
        "moved window, loop entered: control",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe() -> result: u8 pure {
  let run = slots_new::<Token, 2>();
  loop (
    invariant kept: 0_u64 <= run.len
  ) {
    break;
  }
  free_empty(window: move run);
  return 0_u8;
}
",
    ),
    (
        "reference to an ended local, after its block: control",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  if again {
    let t = Cell(value: 2_u8);
    set r = &a;
  }
  invariant kept: 0_u8 <= r^.value;
  return 0_u8;
}
",
    ),
    (
        "reference to an ended inner local, outer block's end: control",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool, other: Bool) -> result: u8 pure {
  let a = Cell(value: 1_u8);
  let r = &a;
  if again {
    if other {
      let t = Cell(value: 2_u8);
      set r = &a;
    }
    invariant kept: 0_u8 <= r^.value;
  }
  return 0_u8;
}
",
    ),
    (
        "cleared reference, block's end: control",
        r"struct Cell {
  value: u8;
}

fn probe(again: Bool) -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  if again {
    let old = &bytes.inner[0_u64];
    invariant kept: 0_u8 <= old^.value;
  }
  return 0_u8;
}
",
    ),
    (
        "moved struct, block's end: control",
        r"nodrop struct Token {
  value: u8;
}

fn close(input: Token) -> observed: u8 pure {
  let Token(value: prior) = move input;
  return prior;
}

fn probe(again: Bool) -> result: u8 pure {
  if again {
    let token = Token(value: 1_u8);
    let copied = token.value;
    let first = close(input: move token);
    invariant kept: 0_u8 <= copied;
  }
  return 0_u8;
}
",
    ),
    (
        "block with no binding ends in a call, other arm clears: control",
        r"struct Cell {
  value: u8;
}

fn zero(p: &u8) -> result: unit writes(p) {
  set p^ = 0_u8;
  return unit;
}

fn probe(again: Bool) -> result: u8 pure {
  let bytes = box_slots_new::<Cell>(capacity: 4_u64);
  let cell = Cell(value: 65_u8);
  place_back(window: &bytes.inner, value: cell);
  let old = &bytes.inner[0_u64];
  let x = 0_u8;
  if again {
    zero(p: &x);
    invariant kept: 0_u8 <= old^.value;
  } else {
    clear(window: &bytes.inner);
  }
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
