//! Writer-trial effect-root and reference-kind repairs, carried out literally.

use super::RepairPair;

pub(super) const WRITER_REFERENCES: &[RepairPair] = &[
    RepairPair {
        name: "effect-root-by-value-copy-parameter.wf",
        rejected: br#"fn echo(p: u64) -> result: u64 reads(p) {
  return p;
}

fn main() -> status: std::process::ExitStatus pure {
  let copied = echo(p: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  reason: every effect path is rooted at one reference parameter of the same callable, and this root is not one\n",
            "\n  mechanical_fix: `p` is a by-value parameter; an effect root is a reference parameter. Remove this effect entry: the call already records the argument's read or consumption.\n",
        ],
        repaired: &[br#"fn echo(p: u64) -> result: u64 pure {
  return p;
}

fn main() -> status: std::process::ExitStatus pure {
  let copied = echo(p: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "effect-root-by-value-owner-parameter.wf",
        rejected: br#"fn consume(pool: Box<u8>) -> result: unit writes(pool) {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let pool = box_new::<u8>(value: 3_u8);
  consume(pool: move pool);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  mechanical_fix: `pool` is a by-value parameter; an effect root is a reference parameter. Remove this effect entry: the call already records the argument's read or consumption.\n",
        ],
        repaired: &[br#"fn consume(pool: Box<u8>) -> result: unit pure {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let pool = box_new::<u8>(value: 3_u8);
  consume(pool: move pool);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [EFF-1] a position in a row names a parameter of another type.
    RepairPair {
        name: "row-index-of-another-type.wf",
        rejected: br#"fn pick(values: &Array<u64, 4>, at: u8) -> result: u64 reads(values[at]) {
  if at < 4_u8 {
    return values^[at];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let place = 2_u8;
  let found = pick(values: &values, at: place);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "]: InvalidEffectRow\n",
            "\n  reason: an index, a range endpoint or a page number in a row is the name of a parameter of the same callable, passed by value with type `u64`, and this name is not one\n",
            "\n  mechanical_fix: declare the parameter as `at: u64`, so that the call passes the position itself, and convert at each call an argument of another type\n",
        ],
        repaired: &[br#"fn pick(values: &Array<u64, 4>, at: u64) -> result: u64 reads(values[at]) {
  if at < 4_u64 {
    return values^[at];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let place = 2_u8;
  let wide = cvt::<u8, u64>(place);
  let found = pick(values: &values, at: wide);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [EFF-1] a position in a row names a reference parameter that another
    // entry is rooted at.
    RepairPair {
        name: "row-index-at-a-root.wf",
        rejected: br#"fn pick(values: &Array<u64, 4>, n: &u64) -> result: u64 reads(values[n]), reads(n) {
  if n^ < 4_u64 {
    return values^[n^];
  }
  return n^;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let place = 2_u64;
  let found = pick(values: &values, n: &place);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  reason: an index, a range endpoint or a page number in a row is the name of a parameter of the same callable, passed by value with type `u64`, and this name is not one\n",
            "\n  mechanical_fix: `n` is the root of an entry of this row and stays a reference parameter: add a value parameter of type `u64` for the position, name it in place of this `n` in the row and where the body selects by it, and pass the position at each call\n",
        ],
        repaired: &[br#"fn pick(values: &Array<u64, 4>, n: &u64, at: u64) -> result: u64 reads(values[at]), reads(n) {
  if at < 4_u64 {
    return values^[at];
  }
  return n^;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let place = 2_u64;
  let found = pick(values: &values, n: &place, at: place);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [EFF-1] a position in a row names no parameter of the callable.
    RepairPair {
        name: "row-index-of-a-constant.wf",
        rejected: br#"const middle: u64 = 2_u64;

fn pick(values: &Array<u64, 4>) -> result: u64 reads(values[middle]) {
  return values^[middle];
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let found = pick(values: &values);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  reason: an index, a range endpoint or a page number in a row is the name of a parameter of the same callable, passed by value with type `u64`, and this name is not one\n",
            "\n  mechanical_fix: `middle` is no parameter of this function: add a value parameter of type `u64` for the position, name it in the row and the body, and pass the value at each call\n",
        ],
        repaired: &[br#"const middle: u64 = 2_u64;

fn pick(values: &Array<u64, 4>, at: u64) -> result: u64 reads(values[at]) {
  if at < 4_u64 {
    return values^[at];
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u64, 4>(value: 1_u64);
  let found = pick(values: &values, at: middle);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [EFF-1] the root of an entry names no parameter of the callable.
    RepairPair {
        name: "effect-root-names-nothing.wf",
        rejected: br#"fn read(value: &u64) -> result: u64 reads(missing) {
  return value^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  reason: every effect path is rooted at one reference parameter of the same callable, and this root is not one\n",
            "\n  mechanical_fix: root the path at a parameter of this function; a local, a result binder, a region, and an unrelated declaration are never effect roots\n",
        ],
        repaired: &[br#"fn read(value: &u64) -> result: u64 reads(value) {
  return value^;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [EFF-1, REF-4] a row names a range of a shape that forms none.
    RepairPair {
        name: "range-of-a-ring-in-a-row.wf",
        rejected: br#"fn sum(ring: &Ring<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(ring.len), reads(ring[lo..hi]) {
  let total = 0_u64;
  for (i in lo..hi) {
    if i < ring^.len {
      set total = total +wrap ring^[i];
    }
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-1",
        sentences: &[
            "\n  reason: each effect-path suffix must select a field, payload, measure, window part, or indexed position admitted by its prefix type\n",
            "\n  mechanical_fix: select a member or position admitted by the prefix type, or name the reference parameter's complete state; use .inner for Box contents\n",
        ],
        repaired: &[br#"fn sum(ring: &Ring<u64, 4>, lo: u64, hi: u64) -> result: u64 reads(ring) {
  let total = 0_u64;
  for (i in lo..hi) {
    if i < ring^.len {
      set total = total +wrap ring^[i];
    }
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "array-borrow-where-range-is-required.wf",
        rejected: br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let copied = first(values: &a);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-5",
        sentences: &[
            "\n  expected: &[u8]\n",
            "\n  found: &Array<u8, 4>\n",
            "\n  mechanical_fix: pass a range reference `&a[0_u64..n]`, with `n <= a.len` proved, or `&a[0_u64..a.len]` for the whole array; extend the enclosing effect row to cover any reads through reference parameters [EFF-2]\n",
        ],
        repaired: &[
            br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let n = 2_u64;
  let copied = first(values: &a[0_u64..n]);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let copied = first(values: &a[0_u64..a.len]);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "array-reference-where-range-is-required.wf",
        rejected: br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn relay(a: &Array<u8, 4>) -> result: u8 reads(a) {
  let copied = first(values: a);
  return copied;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let copied = relay(a: &a);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-5",
        sentences: &[
            "\n  mechanical_fix: pass a range reference `&a^[0_u64..n]`, with `n <= a^.len` proved, or `&a^[0_u64..a^.len]` for the whole array; extend the enclosing effect row to cover any reads through reference parameters [EFF-2]\n",
        ],
        repaired: &[
            br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn relay(a: &Array<u8, 4>) -> result: u8 reads(a) {
  let n = 2_u64;
  let copied = first(values: &a^[0_u64..n]);
  return copied;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let copied = relay(a: &a);
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"fn first(values: &[u8]) -> result: u8 reads(values) {
  if 0_u64 < values^.len {
    return values^[0_u64];
  }
  return 0_u8;
}

fn relay(a: &Array<u8, 4>) -> result: u8 reads(a) {
  let copied = first(values: &a^[0_u64..a^.len]);
  return copied;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = array_filled::<u8, 4>(value: 7_u8);
  let copied = relay(a: &a);
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
    RepairPair {
        name: "reference-match-payload-at-copy-argument.wf",
        rejected: br#"enum Packet {
  Data(value: u64);
  Idle();
}

fn echo(value: u64) -> result: u64 pure {
  return value;
}

fn read(packet: &Packet) -> result: u64 reads(packet) {
  match packet^ {
    Data(value: val) => {
      let copied = echo(value: val);
      return copied;
    }
    Idle() => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let packet = Packet::Data(value: 7_u64);
  let copied = read(packet: &packet);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-7",
        sentences: &[
            "\n  mechanical_fix: `val` is a reference because the match scrutinee is a reference; read the copy payload with `val^`\n",
        ],
        repaired: &[br#"enum Packet {
  Data(value: u64);
  Idle();
}

fn echo(value: u64) -> result: u64 pure {
  return value;
}

fn read(packet: &Packet) -> result: u64 reads(packet) {
  match packet^ {
    Data(value: val) => {
      let copied = echo(value: val^);
      return copied;
    }
    Idle() => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let packet = Packet::Data(value: 7_u64);
  let copied = read(packet: &packet);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    RepairPair {
        name: "reference-match-payload-before-field-selection.wf",
        rejected: br#"struct Count {
  number: u64;
}

enum Packet {
  Data(value: Count);
  Idle();
}

fn read(packet: &Packet) -> result: u64 reads(packet) {
  match packet^ {
    Data(value: val) => {
      return val.number;
    }
    Idle() => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let count = Count(number: 7_u64);
  let packet = Packet::Data(value: count);
  let copied = read(packet: &packet);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "TYPE-7",
        sentences: &[
            "\n  mechanical_fix: `val` is a reference because the match scrutinee is a reference; read the copy payload with `val^`; write `val^.number` here\n",
        ],
        repaired: &[br#"struct Count {
  number: u64;
}

enum Packet {
  Data(value: Count);
  Idle();
}

fn read(packet: &Packet) -> result: u64 reads(packet) {
  match packet^ {
    Data(value: val) => {
      return val^.number;
    }
    Idle() => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let count = Count(number: 7_u64);
  let packet = Packet::Data(value: count);
  let copied = read(packet: &packet);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
    // [REF-2, OP-12] an update's later argument reads bytes its take emptied:
    // the two alternatives of the repair, each applied.
    RepairPair {
        name: "ref2-neg-update-takes-the-key-of-a-later-entry-with-its-box-content.wf",
        rejected: include_bytes!(
            "../../../../tests/conformance/cases/ref2-neg-update-takes-the-key-of-a-later-entry-with-its-box-content.wf"
        ),
        rule: "REF-2",
        sentences: &[
            "\n  event: the in-place update took the reference's path or a prefix of it before evaluating this argument\n",
            "\n  mechanical_fix: bind the value this argument reads with `let` before the update and pass that binding, or use a reference to storage the update does not take\n",
        ],
        repaired: &[
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(old: Box<Array<u8, 2>>, seen: Option<u8>) -> result: Box<Array<u8, 2>> pure {
  return move old;
}

fn turn(m: &ConcurrentHashMap<u8>) -> result: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let key = &w.inner[0_u64..2_u64];
  let found = m^[key];
  set w = keep(old: move w, seen: found);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
            br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn keep(old: Box<Array<u8, 2>>, seen: Option<u8>) -> result: Box<Array<u8, 2>> pure {
  return move old;
}

fn turn(m: &ConcurrentHashMap<u8>) -> result: unit reads(m) {
  let w = box_new::<Array<u8, 2>>(value: names);
  let other = names;
  let key = &other[0_u64..2_u64];
  set w = keep(old: move w, seen: m^[key]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ],
    },
];
