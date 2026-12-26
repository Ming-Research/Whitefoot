//! What a formed reference loads [EFF-2]: nothing where nothing reads or
//! writes through it, whatever kind of place it names, and its pointers where
//! something does.

use super::parallel::function_body;
use super::{compile, compile_and_run, emit_with_overlap, emitted_function};

fn assert_loads_nothing(module: &str, function: &str) {
    let body = emitted_function(module, function);
    assert!(!body.contains("= load "), "{body}");
}

fn assert_exits(module: &str, code: i32) {
    let output = compile_and_run(module);
    assert_eq!(output.status.code(), Some(code), "{output:?}");
}

/// The page a `Paged` element is in.
#[test]
fn an_unused_paged_element_reference_loads_no_page_pointer() {
    let module = compile(
        br#"fn touch(x: &u64) -> result: unit pure {
  return unit;
}

fn form(r: &Paged<u64>, i: u64) -> result: unit pure contract {
  requires i < r^.len;
} {
  touch(x: &r^[i]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let p = box_paged_new::<u64>(capacity: 2_u64);
  place_back(window: &p.inner, value: 17_u64);
  form(r: &p.inner, i: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert_loads_nothing(&module, "form");
}

/// The head a `Ring` element's slot is counted from. The row names the
/// element the formation reads [REF-1]; the emitted code loads no head that
/// nothing uses.
#[test]
fn an_unused_ring_element_reference_loads_no_head() {
    let module = compile(
        br#"fn touch(x: &u64) -> result: unit pure {
  return unit;
}

fn form(r: &Ring<u64, 4>, i: u64) -> result: unit reads(r[i]) contract {
  requires i < r^.len;
} {
  touch(x: &r^[i]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let ring = ring_new::<u64, 4>();
  place_back(window: &ring, value: 17_u64);
  form(r: &ring, i: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert_loads_nothing(&module, "form");
}

/// The bounds of one segment and of every segment. The row names the lengths
/// the formations read [REF-4]; the emitted code loads none that nothing uses.
#[test]
fn unused_segment_references_load_no_bounds() {
    let module = compile(
        br#"fn touch(part: &[u64]) -> result: unit pure {
  return unit;
}

fn form(r: &Segments<u64>) -> result: unit reads(r) contract {
  requires 0_u64 < r^.len;
} {
  touch(part: &r^[0_u64]);
  touch(part: &r^.all);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let sizes = box_array_filled::<u64>(count: 2_u64, value: 3_u64);
  let runs = box_segments_filled::<u64>(lengths: &sizes.inner[0_u64..2_u64], value: 7_u64);
  form(r: &runs.inner);
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert_loads_nothing(&module, "form");
    assert_exits(&module, 0);
}

/// The pointer of the `Box` a range lies below, where the range goes to a
/// callee whose declared effects do not name it.
#[test]
fn an_unused_range_below_a_box_loads_no_box_pointer() {
    let module = compile(
        br#"struct Two {
  a: u64;
  b: Box<Array<u64, 4>>;
}

fn touch(part: &[u64]) -> result: unit pure {
  return unit;
}

fn form(r: &Two) -> result: unit pure {
  touch(part: &r^.b.inner[0_u64..2_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let filled = array_filled::<u64, 4>(value: 1_u64);
  let first = box_new::<Array<u64, 4>>(value: filled);
  let two = Two(a: 3_u64, b: move first);
  form(r: &two);
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert_loads_nothing(&module, "form");
}

/// A range's own endpoints give its length, so only the pointer it is read
/// through is loaded; the length of the window it is cut from may be written
/// beside it [WIN-2].
#[test]
fn a_used_range_loads_its_pointer_and_not_the_windows_length() {
    let module = compile(
        br#"fn sum(part: &[u64]) -> result: u64 reads(part) {
  let total = 0_u64;
  let count = part^.len;
  for (i in 0_u64..count) {
    set total = total +wrap part^[i];
  }
  return total;
}

fn pick(v: &Box<Slots<u64>>, lo: u64, hi: u64) -> result: u64 reads(v.inner[lo..hi]) contract {
  requires lo <= hi;
  requires hi <= v^.inner.len;
} {
  return sum(part: &v^.inner[lo..hi]);
}

fn main() -> status: std::process::ExitStatus pure {
  let v = box_slots_new::<u64>(capacity: 4_u64);
  place_back(window: &v.inner, value: 1_u64);
  place_back(window: &v.inner, value: 2_u64);
  place_back(window: &v.inner, value: 4_u64);
  let seen = pick(v: &v, lo: 1_u64, hi: 3_u64);
  if seen != 6_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    let pick = emitted_function(&module, "pick");
    assert!(pick.contains("= load ptr, "), "{pick}");
    assert!(!pick.contains("= load i64, "), "{pick}");
    assert_exits(&module, 0);
}

/// The lookup of one map entry.
#[test]
fn an_unused_map_entry_reference_looks_nothing_up() {
    let module = compile(
        br#"const name: Array<u8, 1> =[97_u8];

fn touch(part: &Option<u8>) -> result: unit pure {
  return unit;
}

fn form(m: &ConcurrentHashMap<u8>, key: &[u8]) -> result: unit reads(key) {
  touch(part: &m^[key]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let code = 0_u8;
  atomic t = &store {
    set t^[&name[0_u64..1_u64]] = Some<u8>(value: 9_u8);
    form(m: t, key: &name[0_u64..1_u64]);
    match t^[&name[0_u64..1_u64]] {
      Some(value: byte) => {
        set code = byte^;
      }
      None() => {
      }
    }
  }
  return std::process::exit_status(code: code);
}
"#,
    );
    let form = emitted_function(&module, "form");
    assert!(!form.contains("= load "), "{form}");
    assert!(!form.contains("@wf__table_held_entry"), "{form}");
    assert_exits(&module, 9);
}

/// The entries of a key set, whose reference holds the table and the count.
#[test]
fn an_unused_map_entries_reference_reads_no_table() {
    let module = compile(
        br#"const name: Array<u8, 1> =[97_u8];

fn touch(entries: &Entries<u8>) -> result: unit pure {
  return unit;
}

fn form(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: unit reads(keys) {
  touch(entries: &m^[keys^]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: &name[0_u64..1_u64]);
  let code = 0_u8;
  atomic t = &store {
    set t^[&name[0_u64..1_u64]] = Some<u8>(value: 9_u8);
    form(m: t, keys: &keys);
    match t^[&name[0_u64..1_u64]] {
      Some(value: byte) => {
        set code = byte^;
      }
      None() => {
      }
    }
  }
  return std::process::exit_status(code: code);
}
"#,
    );
    let form = emitted_function(&module, "form");
    assert!(!form.contains("= load "), "{form}");
    assert_exits(&module, 9);
}

/// Split loops over one struct with a `Box`: `inside` forms a reference below
/// the box in each iteration, `before` once before the loop, and `owned` below
/// a box the function owns, and none reads through it; `through` does, and
/// `lengths` reads only the length of the range it captures.
const LOOPS: &str = r#"struct Two {
  a: u64;
  b: Box<u64>;
}

fn touch(x: &u64) -> result: unit pure {
  return unit;
}

fn peek(x: &u64) -> result: u64 reads(x) {
  return x^;
}

fn inside(r: &Two, out: &[u64]) -> result: unit writes(out) {
  let count = out^.len;
  for (i in 0_u64..count) {
    touch(x: &r^.b.inner);
    set out^[i] = i;
  }
  return unit;
}

fn before(r: &Two, out: &[u64]) -> result: unit writes(out) {
  let count = out^.len;
  let inner = &r^.b.inner;
  for (i in 0_u64..count) {
    touch(x: inner);
    set out^[i] = i;
  }
  return unit;
}

fn owned(out: &[u64]) -> result: unit writes(out) {
  let count = out^.len;
  let mine = box_new::<u64>(value: 5_u64);
  for (i in 0_u64..count) {
    touch(x: &mine.inner);
    set out^[i] = i;
  }
  return unit;
}

fn through(r: &Two, count: u64) -> result: u64 reads(r.b.inner) {
  let total = 0_u64;
  for (i in 0_u64..count) {
    let seen = peek(x: &r^.b.inner);
    let mixed = seen +wrap i;
    set total = total +wrap mixed;
  }
  return total;
}

fn lengths(part: &[u64], count: u64) -> result: u64 reads(part.len) {
  let total = 0_u64;
  for (i in 0_u64..count) {
    let seen = part^.len;
    let mixed = seen +wrap i;
    set total = total +wrap mixed;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = box_new::<u64>(value: 40_u64);
  let two = Two(a: 3_u64, b: move first);
  let cells = array_filled::<u64, 64>(value: 0_u64);
  let part = array_filled::<u64, 7>(value: 0_u64);
  inside(r: &two, out: &cells[0_u64..64_u64]);
  if cells[63_u64] != 63_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  before(r: &two, out: &cells[0_u64..63_u64]);
  if cells[62_u64] != 62_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  owned(out: &cells[0_u64..62_u64]);
  if cells[61_u64] != 61_u64 {
    return std::process::exit_status(code: 3_u8);
  }
  let read = through(r: &two, count: 8_u64);
  if read != 348_u64 {
    return std::process::exit_status(code: 4_u8);
  }
  let measured = lengths(part: &part[2_u64..7_u64], count: 8_u64);
  if measured != 68_u64 {
    return std::process::exit_status(code: 5_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// The body of the chunk split out of `function`.
fn chunk<'module>(module: &'module str, function: &str) -> &'module str {
    let prefix = format!("wf__par_chunk_{function}.");
    let symbol = module
        .lines()
        .filter(|line| line.starts_with("define "))
        .find_map(|line| {
            let start = line.find(&prefix)?;
            line[start..].split('(').next()
        })
        .unwrap_or_else(|| panic!("the loop of {function} is split"));
    function_body(module, &format!("@{symbol}"))
}

#[test]
fn a_split_loop_that_reads_through_no_reference_loads_none() {
    let module = emit_with_overlap(LOOPS.as_bytes());
    for function in ["inside", "before", "owned"] {
        let chunk = chunk(&module, function);
        assert!(!chunk.contains("= load "), "{function}: {chunk}");
    }
    for function in ["inside", "before"] {
        let caller = function_body(&module, &format!("@wf_{function}"));
        assert!(!caller.contains("= load ptr, "), "{caller}");
    }
}

#[test]
fn a_split_loop_that_reads_through_a_captured_reference_loads_it() {
    let module = emit_with_overlap(LOOPS.as_bytes());
    let through = chunk(&module, "through");
    assert!(through.contains("= load ptr, "), "{through}");
    let lengths = chunk(&module, "lengths");
    assert!(lengths.contains("extractvalue { ptr, i64 } %"), "{lengths}");
    assert_exits(&module, 0);
}

const NAMED: &str = r#"struct Two {
  a: u64;
  b: Box<u64>;
}

fn unnamed(r: &Two) -> result: unit pure {
  return unit;
}

fn read(r: &Two) -> result: u64 reads(r.b.inner) {
  return r^.b.inner;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = box_new::<u64>(value: 40_u64);
  let two = Two(a: 3_u64, b: move first);
  unnamed(r: &two);
  let seen = read(r: &two);
  if seen != 40_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

/// A caller passes no storage for a parameter the callee's declared effects do
/// not name, so its pointer is stated nonnull and not dereferenceable.
#[test]
fn only_a_parameter_the_declared_effects_name_is_dereferenceable() {
    let module = compile(NAMED.as_bytes());
    let header = |name| {
        emitted_function(&module, name)
            .lines()
            .next()
            .expect("a definition has a header")
    };
    let (unnamed, read) = (header("unnamed"), header("read"));
    assert!(read.contains(" dereferenceable(16)"), "{read}");
    assert!(unnamed.contains(" nonnull "), "{unnamed}");
    assert!(!unnamed.contains("dereferenceable"), "{unnamed}");
}

#[test]
fn a_reference_read_through_loads_its_box_pointer() {
    let module = compile(NAMED.as_bytes());
    let read = emitted_function(&module, "read");
    assert!(read.contains("= load ptr, "), "{read}");
    assert_exits(&module, 0);
}

/// The ways a reference reaches a callee other than one plain call: a self
/// tail call, a join of two branches, a value carried round a loop, a guarded
/// call and a loop inside a loop.
const ROUTES: &[u8] = include_bytes!("../../../../tests/programs/unused_reference_routes.wf");

#[test]
fn an_unused_reference_passed_by_a_tail_call_a_branch_or_a_loop_loads_nothing() {
    let module = compile(ROUTES);
    for function in ["tail", "branch", "carried", "nested"] {
        assert_loads_nothing(&module, function);
    }
}

/// A conditional call beside another call is handed out through a function of
/// its own, which takes the conditional call's arguments.
#[test]
fn an_unused_reference_passed_to_a_guarded_call_loads_no_pointer() {
    let module = emit_with_overlap(ROUTES);
    let guarded = function_body(&module, "@wf_guarded");
    assert!(guarded.contains("call void @wf__par_publish("), "{guarded}");
    let guard = function_body(&module, "@wf__par_cond_guarded.0");
    for body in [guarded, guard] {
        assert!(!body.contains(", ptr %v0,"), "{body}");
        assert!(!body.contains("!tbaa"), "{body}");
    }
}

/// Two loops whose captures are too wide for a frame: boxes of a scalar, an
/// array and a window and ranges, some read, some only measured and some
/// passed to a callee that ignores them. `narrowed` is split with only those
/// it uses; those of `declined` are still too wide, and its body goes back
/// into the function.
#[test]
fn a_wide_loop_reads_and_measures_the_captures_it_uses_split_or_not() {
    let source = include_bytes!("../../../../tests/programs/wide_split_captures.wf");
    let ledger = super::compile_permission_ledger(source);
    assert!(
        ledger.iter().any(|line| line.contains(" declined ") && line.contains("declined: ")),
        "{ledger:#?}"
    );
    let module = emit_with_overlap(source);
    chunk(&module, "narrowed");
    assert_exits(&module, 0);
}

/// One entry is written and another is only named: the first holds the value
/// and the second stays absent [SHARE-1].
#[test]
fn an_unused_entry_beside_a_written_one_leaves_its_key_absent() {
    let module = compile(
        br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn many(es: &Entries<u8>) -> result: u64 reads(es.len) {
  return es^.len;
}

fn touch_entry(e: &Option<u8>) -> result: u64 pure {
  return 1_u64;
}

fn touch_entries(es: &Entries<u8>) -> result: u64 pure {
  return 1_u64;
}

fn put(e: &Option<u8>) -> result: u64 writes(e) {
  set e^ = Some<u8>(value: 3_u8);
  return 1_u64;
}

fn f(m: &ConcurrentHashMap<u8>, key: &[u8], other: &[u8], c: u64) -> result: u64 reads(key), reads(other), writes(m) {
  let e = &m^[key];
  let d = &m^[other];
  let z = touch_entry(e: d);
  if c == 1_u64 {
    return put(e: e);
  }
  return z;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 4_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 2_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  key_set_insert(keys: &keys, key: &names[1_u64..2_u64]);
  let got = 0_u64;
  atomic t = &store {
    set got = f(m: t, key: &names[0_u64..1_u64], other: &names[1_u64..2_u64], c: 1_u64);
  }
  atomic u = &store {
    match u^[&names[0_u64..1_u64]] {
      Some(value: b) => {
        if b^ != 3_u8 {
          return std::process::exit_status(code: 2_u8);
        }
      }
      None() => {
        return std::process::exit_status(code: 3_u8);
      }
    }
    match u^[&names[1_u64..2_u64]] {
      Some(..) => {
        return std::process::exit_status(code: 4_u8);
      }
      None() => {
      }
    }
  }
  if got != 1_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
    assert_exits(&module, 0);
}

/// Under the draft's rules a map is an ordinary value, and a borrow that may
/// write an entry makes it through the runtime's own-entry path. A named borrow
/// may write where the row writes the map, as in each function but `bare`:
/// `one`, `several` and `count` name one that nothing reads or writes through,
/// `count` taking its length, and `fill` writes through one.
const DRAFT_MAP: &str = r#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn touch_entry(e: &Option<u8>) -> result: unit pure {
  return unit;
}

fn touch_entries(es: &Entries<u8>) -> result: unit pure {
  return unit;
}

fn bare(m: &ConcurrentHashMap<u8>, key: &[u8], keys: &KeySet) -> result: unit reads(key), reads(keys) {
  touch_entry(e: &m^[key]);
  touch_entries(es: &m^[keys^]);
  return unit;
}

fn one(m: &ConcurrentHashMap<u8>, key: &[u8], other: &[u8]) -> result: unit reads(key), reads(other), writes(m) {
  let unused = &m^[other];
  touch_entry(e: unused);
  set m^[key] = Some<u8>(value: 9_u8);
  return unit;
}

fn several(m: &ConcurrentHashMap<u8>, key: &[u8], keys: &KeySet) -> result: unit reads(key), reads(keys), writes(m) {
  let unused = &m^[keys^];
  touch_entries(es: unused);
  set m^[key] = Some<u8>(value: 9_u8);
  return unit;
}

fn count(m: &ConcurrentHashMap<u8>, key: &[u8], keys: &KeySet) -> result: u64 reads(key), reads(keys), writes(m) {
  let es = &m^[keys^];
  let length = es^.len;
  set m^[key] = Some<u8>(value: 9_u8);
  return length;
}

fn fill(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: unit reads(keys), writes(m) {
  let es = &m^[keys^];
  for (i in 0_u64..es^.len) {
    set es^[i] = Some<u8>(value: 5_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
  let m = map_new::<u8>(capacity: 4_u64);
  let keys = key_set_new(capacity: 2_u64);
  key_set_insert(keys: &keys, key: a);
  key_set_insert(keys: &keys, key: b);
  bare(m: &m, key: a, keys: &keys);
  one(m: &m, key: a, other: b);
  several(m: &m, key: a, keys: &keys);
  let length = count(m: &m, key: a, keys: &keys);
  if length != 2_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  match m[a] {
    Some(value: seen) => {
      if seen != 9_u8 {
        return std::process::exit_status(code: 2_u8);
      }
    }
    None() => {
      return std::process::exit_status(code: 3_u8);
    }
  }
  match m[b] {
    Some(..) => {
      return std::process::exit_status(code: 4_u8);
    }
    None() => {
    }
  }
  fill(m: &m, keys: &keys);
  match m[b] {
    Some(value: seen) => {
      if seen != 5_u8 {
        return std::process::exit_status(code: 5_u8);
      }
    }
    None() => {
      return std::process::exit_status(code: 6_u8);
    }
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

fn draft_map() -> String {
    crate::compile_with_overlap_under(
        &[crate::SourceInput::new("draft.wf", DRAFT_MAP.as_bytes())],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::Off,
        crate::RuleSet::Draft,
    )
    .unwrap_or_else(|failure| panic!("the draft's rules compile the program: {failure}"))
    .into_string()
}

#[test]
fn an_unused_entry_of_a_map_the_row_leaves_out_reads_no_table_under_the_draft() {
    let module = draft_map();
    let bare = emitted_function(&module, "bare");
    assert!(!bare.contains("= load "), "{bare}");
    assert!(!bare.contains("@wf__map_own_"), "{bare}");
}

/// The write of `key` is the one use of the map in each: it loads the table
/// once and makes its own entry.
#[test]
fn an_unused_entry_of_a_written_map_is_not_made_under_the_draft() {
    let module = draft_map();
    let wrong = ["one", "several", "count"]
        .into_iter()
        .map(|function| emitted_function(&module, function))
        .filter(|body| {
            body.contains("@wf__map_own_entries(")
                || body.matches("@wf__map_own_entry(").count() != 1
                || body.matches("= load ptr, ").count() != 1
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_entry_written_through_a_reference_is_made_under_the_draft() {
    let module = draft_map();
    let fill = emitted_function(&module, "fill");
    assert!(fill.contains("@wf__map_own_entries("), "{fill}");
    assert_exits(&module, 0);
}
