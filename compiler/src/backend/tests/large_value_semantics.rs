//! A large stored value behaves like a small one. The emitter moves a value
//! over 128 bytes by address and a smaller one as an LLVM value, so each
//! program here runs at array lengths on both sides of that bound and checks
//! what it reads back against the values it wrote. The reference is the
//! specification's value semantics: a copy, an assignment, an argument, a
//! result and an element read each give an independent value [OWN-1, OP-11],
//! and a released owner returns its heap [STOR-3].
//!
//! With `Big` holding one array beside two words, the lengths 4 and 14 keep
//! the struct within 128 bytes, 15 puts only the struct over it, 17 puts the
//! array over it too, and 64 is well past both.
//!
//! The same programs also compile to the same number of instructions at two
//! long lengths, so no path they reach costs an instruction per element.

use super::large_values::instruction_count;
use super::{compile_and_run_with, emit, emit_with_overlap};

const LENGTHS: [u64; 5] = [4, 14, 15, 17, 64];

/// `source` in the layout [FORM-2] requires: two spaces a nesting level and
/// no run of blank lines, so the programs can be assembled from parts.
fn laid_out(source: &str) -> String {
    let mut text = String::new();
    let mut depth = 0_usize;
    let mut blank = false;
    for line in source.lines().map(str::trim) {
        if line.is_empty() {
            blank = !text.is_empty();
            continue;
        }
        if std::mem::take(&mut blank) {
            text.push('\n');
        }
        let closing = line
            .chars()
            .take_while(|c| matches!(c, '}' | ')' | ']'))
            .count();
        text += &"  ".repeat(depth.saturating_sub(closing));
        text += line;
        text.push('\n');
        for c in line.chars() {
            match c {
                '{' | '(' | '[' => depth += 1,
                '}' | ')' | ']' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
    }
    text
}

/// `source` with arrays of `length` elements.
fn at_length(source: &str, length: u64) -> Vec<u8> {
    let table = (0..length)
        .map(|index| format!("{index}_u64"))
        .collect::<Vec<_>>()
        .join(", ");
    laid_out(
        &source
            .replace("@TABLE@", &table)
            .replace("@N@", &length.to_string()),
    )
    .into_bytes()
}

/// Two lengths past every expansion clang applies to a small copy, fill or
/// stack probe. The programs are compiled, not run: their frames would not
/// fit the stack.
fn assert_no_instruction_per_element(source: &str, emit_source: fn(&[u8]) -> String) {
    let mut tallies = Vec::new();
    for length in [4_096, 8_192, 16_384, 32_768] {
        let module = emit_source(&at_length(source, length));
        let directory = super::test_directory();
        let path = directory.join("module.ll");
        std::fs::write(&path, module).expect("write");
        let output = crate::resolved_toolchain();
        drop(output);
        let output = super::BoundedOutput::bounded_output(
            super::clang()
                .args(["-x", "ir"])
                .arg(&path)
                .args(crate::HOST_OPTIMIZATION_ARGUMENTS)
                .args(["-S", "-o", "-"]),
        )
        .expect("clang");
        let mut function = String::new();
        let mut tally = std::collections::BTreeMap::<(String, String), i64>::new();
        for line in String::from_utf8_lossy(&output.stdout).lines() {
            if !line.starts_with(['\t', ' ']) && line.contains(':') {
                if !line.starts_with('.') {
                    function = line.split(':').next().unwrap_or("").to_owned();
                }
                continue;
            }
            let line = line.trim();
            if line.is_empty() || line.starts_with(['.', '#', ';', '@', '/']) {
                continue;
            }
            let mnemonic = line.split_whitespace().next().unwrap_or("").to_owned();
            *tally.entry((function.clone(), mnemonic)).or_default() += 1;
        }
        println!("length {length}: {}", tally.values().sum::<i64>());
        tallies.push(tally);
    }
    let mut report = String::new();
    for pair in tallies.windows(2) {
        report += &format!("-- pair {} {}\n", pair[0].values().sum::<i64>(), pair[1].values().sum::<i64>());
        let keys: std::collections::BTreeSet<_> = pair[0].keys().chain(pair[1].keys()).collect();
        for key in keys {
            let (x, y) = (pair[0].get(key), pair[1].get(key));
            if x != y {
                report += &format!("{key:?} {x:?} {y:?}\n");
            }
        }
    }
    panic!("probe\n{report}");
}

/// Runs `source` at every length and reports each length that does not exit 0,
/// so one wrong length does not hide the others. The exit status of a program
/// names its first failed check.
fn assert_every_length(source: &str, emit_source: fn(&[u8]) -> String) {
    let failures: Vec<String> = LENGTHS
        .iter()
        .filter_map(|length| {
            let output = compile_and_run_with(&emit_source(&at_length(source, *length)), &[]);
            (output.status.code() != Some(0))
                .then(|| format!("length {length}: {:?}", output.status))
        })
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

/// A value, its constructor and a check of every part of it: `wrong` is 0
/// only for exactly the value `make` builds from `seed`.
const BIG: &str = r#"struct Big {
  head: u64;
  pad: Array<u64, @N@>;
  tail: u64;
}

fn make(seed: u64) -> result: Big pure {
  let pad = array_filled::<u64, @N@>(value: 0_u64);
  let base = seed *wrap 1000_u64;
  for (i in 0_u64..@N@_u64) {
    set pad[i] = base +wrap i;
  }
  let tail = seed +wrap 7_u64;
  return Big(head: seed, pad: pad, tail: tail);
}

fn wrong(b: &Big, seed: u64) -> result: u64 reads(b) {
  if b^.head != seed {
    return 1_u64;
  }
  let tail = seed +wrap 7_u64;
  if b^.tail != tail {
    return 1_u64;
  }
  let base = seed *wrap 1000_u64;
  for (i in 0_u64..@N@_u64) {
    let want = base +wrap i;
    if b^.pad[i] != want {
      return 1_u64;
    }
  }
  return 0_u64;
}
"#;

/// Exits with `code` unless `value` is exactly `make(seed)`.
fn expect(code: u8, value: &str, seed: u64) -> String {
    format!(
        "  let r{code} = wrong(b: &{value}, seed: {seed}_u64);
  if r{code} != 0_u64 {{
    return std::process::exit_status(code: {code}_u8);
  }}
"
    )
}

const COPIES: &str = r#"struct Couple {
  left: Big;
  right: Big;
}

enum Letter {
  Blank();
  Written(body: Big, level: u64);
}

const table: Array<u64, @N@> =[@TABLE@];

fn forwarded(value: u64) -> result: u64 pure {
  return value;
}

fn pair(seed: u64) -> (first: Big, second: Big) pure {
  let x = make(seed: seed);
  let next = seed +wrap 1_u64;
  let y = make(seed: next);
  return x, y;
}

fn twice<T: copy>(value: T) -> (first: T, second: T) pure {
  return value, value;
}

fn rotate(a: Big, b: Big, c: Big, turns: u64) -> result: u64 pure {
  if turns == 0_u64 {
    let wa = wrong(b: &a, seed: 2_u64);
    let wb = wrong(b: &b, seed: 3_u64);
    let wc = wrong(b: &c, seed: 1_u64);
    let two = wa +wrap wb;
    return two +wrap wc;
  }
  let next = turns - 1_u64;
  return rotate(a: b, b: c, c: a, turns: next);
}

fn overwrite_after_copy(a: Big) -> result: u64 pure {
  let kept = a;
  set a.pad[3_u64] = 5_u64;
  set a.head = 6_u64;
  let lost = wrong(b: &kept, seed: 9_u64);
  if a.pad[3_u64] != 5_u64 {
    return 1_u64;
  }
  return lost;
}
"#;

fn copies() -> String {
    let mut main = String::from(
        "
fn main() -> status: std::process::ExitStatus pure {
  let a = make(seed: 1_u64);
  let b = a;
  set b.pad[3_u64] = 99_u64;
",
    );
    main += &expect(1, "a", 1);
    main += "  if b.pad[3_u64] != 99_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  set b = make(seed: 2_u64);
  let spare = a;
  set a = b;
  set b = spare;
";
    main += &expect(3, "a", 2);
    main += &expect(4, "b", 1);
    main += "  for (turn in 0_u64..3_u64) {
    let stock = a;
    set a = b;
    set b = stock;
  }
";
    main += &expect(5, "a", 1);
    main += &expect(6, "b", 2);
    main += "  let third = make(seed: 3_u64);
  let spun = rotate(a: a, b: b, c: third, turns: 4_u64);
  if spun != 0_u64 {
    return std::process::exit_status(code: 7_u8);
  }
  let nine = make(seed: 9_u64);
  let over = overwrite_after_copy(a: nine);
  if over != 0_u64 {
    return std::process::exit_status(code: 8_u8);
  }
";
    main += &expect(9, "nine", 9);
    main += "  let (p, q) = pair(seed: 20_u64);
";
    main += &expect(10, "p", 20);
    main += &expect(11, "q", 21);
    main += "  let (s, t) = twice::<Big>(value: q);
  set s.tail = 0_u64;
";
    main += &expect(12, "t", 21);
    main += "  let couple = Couple(left: p, right: q);
  let outgoing = couple.left;
  set couple.left = couple.right;
  set couple.right = outgoing;
";
    main += &expect(13, "couple.left", 21);
    main += &expect(14, "couple.right", 20);
    main += "  set couple.left = couple.right;
";
    main += &expect(15, "couple.left", 20);
    main += "  let row = array_filled::<Big, 4>(value: p);
  let five = make(seed: 5_u64);
  set row[1_u64] = five;
  set row[2_u64] = row[1_u64];
  let zeroth = row[0_u64];
  set row[0_u64] = row[1_u64];
  set row[1_u64] = zeroth;
  let early = row[2_u64];
  set row[2_u64] = make(seed: 6_u64);
";
    main += &expect(16, "early", 5);
    main += &expect(17, "row[0_u64]", 5);
    main += &expect(18, "row[1_u64]", 20);
    main += &expect(19, "row[2_u64]", 6);
    main += &expect(20, "row[3_u64]", 20);
    main += "  let some = Some<Big>(value: five);
  match some {
    Some(value: seen) => {
      set some = None<Big>();
";
    main += &expect(21, "seen", 5);
    main += "    }
    None() => {
      return std::process::exit_status(code: 22_u8);
    }
  }
  match some {
    Some(value: stray) => {
      return std::process::exit_status(code: 23_u8);
    }
    None() => {
    }
  }
  let letter = Letter::Written(body: five, level: 4_u64);
  let same = letter;
  set letter = Letter::Blank();
  match same {
    Written(body: message, level: volume) => {
      let stored = forwarded(value: volume);
      if stored != 4_u64 {
        return std::process::exit_status(code: 24_u8);
      }
";
    main += &expect(25, "message", 5);
    main += "    }
    Blank() => {
      return std::process::exit_status(code: 26_u8);
    }
  }
  let numbers = table;
  set numbers[1_u64] = 99_u64;
  if table[1_u64] != 1_u64 {
    return std::process::exit_status(code: 27_u8);
  }
  if numbers[1_u64] != 99_u64 {
    return std::process::exit_status(code: 28_u8);
  }
  if numbers[3_u64] != 3_u64 {
    return std::process::exit_status(code: 29_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
";
    format!("{BIG}\n{COPIES}{main}")
}

#[test]
fn copies_of_large_values_stay_independent_on_both_sides_of_the_bound() {
    assert_every_length(&copies(), emit);
}

const WINDOWS: &str = r#"
fn pass(w: Slots<u64, @N@>) -> result: Slots<u64, @N@> pure {
  return move w;
}
"#;

fn windows() -> String {
    let mut main = String::from(
        "
fn main() -> status: std::process::ExitStatus pure {
  let one = make(seed: 1_u64);
  let two = make(seed: 2_u64);
  let three = make(seed: 3_u64);
  let stock = slots_new::<Big, 4>();
  place_back(window: &stock, value: one);
  place_back(window: &stock, value: two);
  insert_at(window: &stock, index: 0_u64, value: three);
",
    );
    main += &expect(1, "stock[0_u64]", 3);
    main += &expect(2, "stock[1_u64]", 1);
    main += &expect(3, "stock[2_u64]", 2);
    main += "  let gone = remove_at(window: &stock, index: 1_u64);
";
    main += &expect(4, "gone", 1);
    main += &expect(5, "stock[1_u64]", 2);
    main += "  let last = take_back(window: &stock);
";
    main += &expect(6, "last", 2);
    main += &expect(7, "stock[0_u64]", 3);
    main += "  let ring = ring_new::<Big, 3>();
  place_back(window: &ring, value: one);
  place_front(window: &ring, value: two);
  place_back(window: &ring, value: three);
  let front = take_front(window: &ring);
";
    main += &expect(8, "front", 2);
    main += "  place_back(window: &ring, value: front);
  let again = take_front(window: &ring);
";
    main += &expect(9, "again", 1);
    main += "  let back = take_back(window: &ring);
";
    main += &expect(10, "back", 2);
    main += "  let grown = box_slots_new::<Big>(capacity: 2_u64);
  place_back(window: &grown.inner, value: one);
  place_back(window: &grown.inner, value: two);
  grow(cell: &grown, capacity: 40_u64);
  place_back(window: &grown.inner, value: three);
";
    main += &expect(11, "grown.inner[0_u64]", 1);
    main += &expect(12, "grown.inner[1_u64]", 2);
    main += &expect(13, "grown.inner[2_u64]", 3);
    main += "  let pages = box_paged_new::<Big>(capacity: 200_u64);
  for (
    i in 0_u64..200_u64,
    invariant filled: pages.inner.len >= i,
    invariant bound: pages.inner.len <= i,
    invariant spare: pages.inner.cap - pages.inner.len + i >= 200_u64
  ) {
    let item = make(seed: i);
    place_back(window: &pages.inner, value: item);
  }
  if 199_u64 < pages.inner.len {
";
    main += &expect(14, "pages.inner[0_u64]", 0);
    main += &expect(15, "pages.inner[199_u64]", 199);
    main += "  } else {
    return std::process::exit_status(code: 16_u8);
  }
  let sizes = box_array_filled::<u64>(count: 2_u64, value: 3_u64);
  let segments = box_segments_filled::<Big>(lengths: &sizes.inner[0_u64..2_u64], value: three);
  if 2_u64 < segments.inner[1_u64].len {
";
    main += &expect(17, "segments.inner[1_u64][2_u64]", 3);
    main += "      set segments.inner[1_u64][1_u64] = one;
";
    main += &expect(18, "segments.inner[1_u64][1_u64]", 1);
    main += &expect(19, "segments.inner[1_u64][0_u64]", 3);
    main += "  } else {
    return std::process::exit_status(code: 20_u8);
  }
  let counts = slots_new::<u64, @N@>();
  place_back(window: &counts, value: 11_u64);
  place_back(window: &counts, value: 12_u64);
  let moved = pass(w: move counts);
  if moved.len != 2_u64 {
    return std::process::exit_status(code: 22_u8);
  }
  if moved[1_u64] != 12_u64 {
    return std::process::exit_status(code: 23_u8);
  }
  let full = array_filled::<u64, @N@>(value: 4_u64);
  set full[2_u64] = 8_u64;
  let window = slots_from_array::<u64, @N@>(values: full);
  let dense = slots_into_array::<u64, @N@>(values: move window);
  if dense[2_u64] != 8_u64 {
    return std::process::exit_status(code: 24_u8);
  }
  if dense[3_u64] != 4_u64 {
    return std::process::exit_status(code: 25_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
";
    format!("{BIG}\n{WINDOWS}{main}")
}

#[test]
fn large_elements_and_windows_keep_their_values_on_both_sides_of_the_bound() {
    assert_every_length(&windows(), emit);
}

/// Every way a large owner is built, split, replaced and dropped, between two
/// readings of the heap in use, which must agree [STOR-3].
const OWNERS: &str = r#"alias MemoryMeter = std::process::MemoryMeter;

struct Owner {
  leaf: Box<u64>;
  pad: Array<u64, @N@>;
  more: Box<u64>;
}

fn owner(seed: u64) -> result: Owner pure {
  let leaf = box_new::<u64>(value: seed);
  let pad = array_filled::<u64, @N@>(value: seed);
  let next = seed +wrap 1_u64;
  let more = box_new::<u64>(value: next);
  return Owner(leaf: move leaf, pad: pad, more: move more);
}

fn wrong(o: &Owner, seed: u64) -> result: u64 reads(o) {
  if o^.leaf.inner != seed {
    return 1_u64;
  }
  let next = seed +wrap 1_u64;
  if o^.more.inner != next {
    return 1_u64;
  }
  for (i in 0_u64..@N@_u64) {
    if o^.pad[i] != seed {
      return 1_u64;
    }
  }
  return 0_u64;
}

fn taken_apart() -> result: u64 pure {
  let o = owner(seed: 10_u64);
  let Owner(leaf: leaf, pad: pad, more: more) = move o;
  if leaf.inner != 10_u64 {
    return 1_u64;
  }
  if pad[3_u64] != 10_u64 {
    return 2_u64;
  }
  if more.inner != 11_u64 {
    return 3_u64;
  }
  return 0_u64;
}

fn replaced() -> result: u64 pure {
  let first = owner(seed: 20_u64);
  let second = owner(seed: 30_u64);
  set first = move second;
  let third = owner(seed: 40_u64);
  swap(first: &first, second: &third);
  let a = wrong(o: &first, seed: 40_u64);
  let b = wrong(o: &third, seed: 30_u64);
  return a +wrap b;
}

fn boxed() -> result: u64 pure {
  let o = owner(seed: 50_u64);
  let cell = box_new::<Owner>(value: move o);
  let back = move cell.inner;
  let bad = wrong(o: &back, seed: 50_u64);
  let again = box_new::<Owner>(value: move back);
  let leaf = move again.inner.leaf;
  if leaf.inner != 50_u64 {
    return 1_u64;
  }
  return bad;
}

fn optional() -> result: u64 pure {
  let o = owner(seed: 60_u64);
  let some = Some<Owner>(value: move o);
  let dropped_value = owner(seed: 61_u64);
  let dropped = Some<Owner>(value: move dropped_value);
  let none = None<Owner>();
  match move some {
    Some(value: inner) => {
      return wrong(o: &inner, seed: 60_u64);
    }
    None() => {
      return 1_u64;
    }
  }
}

fn filled() -> result: Slots<Box<u64>, @N@> pure contract {
  ensures result.len == 2_u64;
} {
  let stock = slots_new::<Box<u64>, @N@>();
  let one = box_new::<u64>(value: 1_u64);
  place_back(window: &stock, value: move one);
  let two = box_new::<u64>(value: 2_u64);
  place_back(window: &stock, value: move two);
  return move stock;
}

fn windows() -> result: u64 pure {
  let stock = filled();
  let ring = ring_new::<Box<u64>, @N@>();
  let three = box_new::<u64>(value: 3_u64);
  place_front(window: &ring, value: move three);
  let four = box_new::<u64>(value: 4_u64);
  place_front(window: &ring, value: move four);
  let five = box_new::<u64>(value: 5_u64);
  place_back(window: &ring, value: move five);
  let owners = slots_new::<Owner, 3>();
  let first = owner(seed: 70_u64);
  place_back(window: &owners, value: move first);
  let second = owner(seed: 80_u64);
  place_back(window: &owners, value: move second);
  let heap = box_slots_new::<Owner>(capacity: 2_u64);
  let third = owner(seed: 90_u64);
  place_back(window: &heap.inner, value: move third);
  let unused = owner(seed: 95_u64);
  let back = take_back(window: &stock);
  if back.inner != 2_u64 {
    return 1_u64;
  }
  return 0_u64;
}

fn exercise() -> result: u64 pure {
  let a = taken_apart();
  if a != 0_u64 {
    return 1_u64;
  }
  let b = replaced();
  if b != 0_u64 {
    return 2_u64;
  }
  let c = boxed();
  if c != 0_u64 {
    return 3_u64;
  }
  let d = optional();
  if d != 0_u64 {
    return 4_u64;
  }
  let e = windows();
  if e != 0_u64 {
    return 5_u64;
  }
  return 0_u64;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, memory_meter: meter, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let before = std::process::heap_in_use(meter: &meter);
  let result = exercise();
  let after = std::process::heap_in_use(meter: &meter);
  if result != 0_u64 {
    let code = cvt.wrap::<u64, u8>(result);
    return std::process::exit_status(code: code);
  }
  if after != before {
    return std::process::exit_status(code: 9_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn large_owners_release_exactly_what_they_hold_on_both_sides_of_the_bound() {
    assert_every_length(OWNERS, emit);
}

const SHARED: &str = r#"
const key_bytes: Array<u8, 2> =[97_u8, 98_u8];

fn echo(b: Big) -> result: Big pure waits {
  return b;
}

fn deposit(b: Big, cell: Shared<Big>) -> result: unit pure waits {
  atomic state = &cell {
    set state^ = b;
  }
  return unit;
}

fn send(b: Big, cell: &Shared<Big>) -> result: unit reads(cell) waits {
  let handle = shared_share::<Big>(shared: cell);
  spawn deposit(b: b, cell: move handle);
  return unit;
}
"#;

fn shared() -> String {
    let mut main = String::from(
        "
fn main() -> status: std::process::ExitStatus pure waits {
  let one = make(seed: 1_u64);
  let pending = spawn echo(b: one);
  let other = spawn echo(b: one);
  let got = pending;
  let also = other;
",
    );
    main += &expect(1, "got", 1);
    main += &expect(2, "also", 1);
    main += "  let cell = shared_new::<Big>(value: one);
  let early = make(seed: 2_u64);
  atomic state = &cell {
    set early = state^;
    set state^ = make(seed: 3_u64);
  }
";
    main += &expect(3, "early", 1);
    main += "  let later = make(seed: 2_u64);
  atomic state = &cell {
    set later = state^;
  }
";
    main += &expect(4, "later", 3);
    main += "  let four = make(seed: 4_u64);
  send(b: four, cell: &cell);
  atomic state = &cell when state^.head == 4_u64 {
    set later = state^;
  }
";
    main += &expect(5, "later", 4);
    main += "  let closed = shared_close::<Big>(shared: move cell);
  match closed {
    Some(value: last) => {
";
    main += &expect(6, "last", 4);
    main += "    }
    None() => {
    }
  }
  let start = ring_new::<Big, 2>();
  let queue = shared_new::<Ring<Big, 2>>(value: move start);
  atomic items = &queue {
    if items^.len < items^.cap {
      place_back(window: items, value: one);
    }
  }
  atomic items = &queue when items^.len > 0_u64 {
    set later = take_front(window: items);
  }
";
    main += &expect(7, "later", 1);
    main += "  let map = shared_map_new::<Big>(capacity: 2_u64);
  let key = &key_bytes[0_u64..1_u64];
  atomic slot = &map[key] {
    set slot^ = Some<Big>(value: one);
  }
  let found = None<Big>();
  atomic slot = &map[key] {
    set found = slot^;
    set slot^ = None<Big>();
  }
  match found {
    Some(value: kept) => {
";
    main += &expect(8, "kept", 1);
    main += "    }
    None() => {
      return std::process::exit_status(code: 9_u8);
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    format!("{BIG}\n{SHARED}{main}")
}

#[test]
fn large_values_cross_contexts_and_shared_objects_on_both_sides_of_the_bound() {
    assert_every_length(&shared(), emit);
}

/// Two independent calls of a recursion, which the overlap lowering may hand
/// out, each returning a large value built from two more.
const OVERLAPPED: &str = r#"
fn add(x: Big, y: Big) -> result: Big pure {
  for (i in 0_u64..@N@_u64) {
    let sum = x.pad[i] +wrap y.pad[i];
    set x.pad[i] = sum;
  }
  set x.head = x.head +wrap y.head;
  set x.tail = x.tail +wrap y.tail;
  return x;
}

fn tree(depth: u64, seed: u64) -> result: Big pure {
  if depth == 0_u64 {
    return make(seed: seed);
  }
  let next = depth - 1_u64;
  let low = seed *wrap 2_u64;
  let high = low +wrap 1_u64;
  let left = tree(depth: next, seed: low);
  let right = tree(depth: next, seed: high);
  return add(x: left, y: right);
}

fn main() -> status: std::process::ExitStatus pure {
  let total = tree(depth: 10_u64, seed: 1_u64);
  if total.head != 1572352_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if total.tail != 1579520_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  for (i in 0_u64..@N@_u64) {
    let spread = i *wrap 1024_u64;
    let want = 1572352000_u64 +wrap spread;
    if total.pad[i] != want {
      return std::process::exit_status(code: 3_u8);
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn overlapped_calls_return_large_values_on_both_sides_of_the_bound() {
    // Leaves are seeds 1024 to 2047: their sum is 1572352, and each of the
    // 1024 adds its index once to every slot and 7 to its tail.
    assert_every_length(&format!("{BIG}{OVERLAPPED}"), emit_with_overlap);
}

const FLOW: &str = r#"
enum Side {
  Low();
  High();
}

fn fallible(seed: u64) -> result: Result<Big, Big> pure {
  let value = make(seed: seed);
  if seed == 0_u64 {
    return Err<Big, Big>(error: value);
  }
  return Ok<Big, Big>(value: value);
}

fn chain(seed: u64) -> result: Result<Big, Big> pure {
  let got = propagate fallible(seed: seed);
  return Ok<Big, Big>(value: got);
}

fn chosen(flag: u64, a: Big, b: Big) -> result: Big pure {
  let picked = if flag == 0_u64 {
    give a;
  } else {
    give b;
  }
  return picked;
}

fn sided(side: Side, a: Big, b: Big) -> result: Big pure {
  let picked = match side {
    Low() => {
      give a;
    }
    High() => {
      give b;
    }
  }
  return picked;
}
"#;

fn flow() -> String {
    let mut main = String::from(
        "
fn main() -> status: std::process::ExitStatus pure {
  let a = make(seed: 1_u64);
  let b = make(seed: 2_u64);
  let first = chosen(flag: 0_u64, a: a, b: b);
  let second = chosen(flag: 1_u64, a: a, b: b);
  let low_side = Side::Low();
  let high_side = Side::High();
  let low = sided(side: low_side, a: a, b: b);
  let high = sided(side: high_side, a: a, b: b);
",
    );
    main += &expect(1, "first", 1);
    main += &expect(2, "second", 2);
    main += &expect(3, "low", 1);
    main += &expect(4, "high", 2);
    main += "  match chain(seed: 4_u64) {
    Ok(value: good) => {
";
    main += &expect(5, "good", 4);
    main += "    }
    Err(error: unwanted) => {
      return std::process::exit_status(code: 6_u8);
    }
  }
  match chain(seed: 0_u64) {
    Ok(value: unexpected) => {
      return std::process::exit_status(code: 7_u8);
    }
    Err(error: bad) => {
";
    main += &expect(8, "bad", 0);
    main += "    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    format!("{BIG}\n{FLOW}{main}")
}

#[test]
fn large_values_through_branches_and_propagation_on_both_sides_of_the_bound() {
    assert_every_length(&flow(), emit);
}

#[test]
fn copies_of_large_values_cost_no_instruction_per_element() {
    assert_no_instruction_per_element(&copies(), emit);
}

#[test]
fn large_elements_and_windows_cost_no_instruction_per_element() {
    assert_no_instruction_per_element(&windows(), emit);
}

#[test]
fn large_owners_cost_no_instruction_per_element() {
    assert_no_instruction_per_element(OWNERS, emit);
}

#[test]
fn large_values_across_contexts_cost_no_instruction_per_element() {
    assert_no_instruction_per_element(&shared(), emit);
}

#[test]
fn large_values_through_branches_cost_no_instruction_per_element() {
    assert_no_instruction_per_element(&flow(), emit);
}

#[test]
fn overlapped_large_results_cost_no_instruction_per_element() {
    let source = format!("{BIG}{OVERLAPPED}");
    // The case is about the handed-out call's result, so one must be handed out.
    let module = emit_with_overlap(&at_length(&source, LENGTHS[0]));
    assert!(module.contains("call void @wf__par_publish("), "{module}");
    assert_no_instruction_per_element(&source, emit_with_overlap);
}
