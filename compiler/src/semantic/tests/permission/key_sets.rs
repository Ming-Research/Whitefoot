//! [PAR-1, SHARE-2] the ways a statement reaches a map's entries that the
//! statement tests of the parent module leave out, each beside a write: the
//! key set held in a field or a box or named under a subscript, consumed or
//! replaced whole, named by a reference rebound since, selected by an index changed since, or itself an
//! entry another key set selects; an atomic statement's target, also rebound
//! in a loop; and the entries used in a guarded call,
//! written, or reached through a payload or a range.
//!
//! The expected verdicts are the rules' own: PAR-1 says a statement that
//! names a reference reads each key set it depends on, and SHARE-2 which sets
//! those are.

use super::super::super::permission::{Denial, PermissionMetadata, PermissionVerdict};
use super::{function_table, permission_of};

const ITEMS: &str = r#"const letters: Array<u8, 2> =[97_u8, 98_u8];

struct Bag {
  keys: KeySet;
  tag: u64;
}

fn total(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn watch(entries: &Entries<u8>) -> result: unit reads(entries) {
  let count = entries^.len;
  return unit;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn fill_bag(bag: &Bag) -> result: unit writes(bag) {
  key_set_insert(keys: &bag^.keys, key: &letters[0_u64..1_u64]);
  set bag^.tag = 1_u64;
  return unit;
}

fn tag_bag(bag: &Bag) -> result: unit writes(bag.tag) {
  set bag^.tag = 1_u64;
  return unit;
}

fn drop_keys(keys: KeySet) -> result: unit pure {
  return unit;
}

fn byte_of(byte: &u8) -> result: u64 reads(byte) {
  return cvt::<u8, u64>(byte^);
}

fn length_of(part: &[u8]) -> result: u64 reads(part) {
  return part^.len;
}

"#;

/// One function, the callee or form that is its pair's first member in the
/// active checker's report, what the pair's members spell, and whether they
/// may overlap.
pub(in super::super) struct Row {
    pub(in super::super) name: &'static str,
    first: &'static str,
    pub(in super::super) spelled: (&'static str, &'static str),
    pub(in super::super) overlaps: bool,
    function: &'static str,
}

/// The program of every row and of [`CHANGED_INDEX`], without an entry.
pub(in super::super) fn source() -> String {
    let functions = ROWS.iter().chain([&CHANGED_INDEX]).map(|row| row.function);
    format!("{ITEMS}{}\n", functions.collect::<Vec<_>>().join("\n\n"))
}

const fn row(
    name: &'static str,
    first: &'static str,
    spelled: (&'static str, &'static str),
    overlaps: bool,
    function: &'static str,
) -> Row {
    Row {
        name,
        first,
        spelled,
        overlaps,
        function,
    }
}

const TOTAL_FILL: (&str, &str) = ("total(", "fill(");

/// The rows both checkers judge alike.
pub(in super::super) const ROWS: [Row; 30] = [
    row("field_set", "total", ("total(", "fill_bag("), false, "fn field_set(m: &ConcurrentHashMap<u8>, bag: &Bag) -> result: u64 reads(m), writes(bag) {
  let entries = &m^[bag^.keys];
  let count = total(entries: entries);
  fill_bag(bag: bag);
  return count;
}"),
    row("field_beside_set", "total", ("total(", "tag_bag("), true, "fn field_beside_set(m: &ConcurrentHashMap<u8>, bag: &Bag) -> result: u64 reads(m), reads(bag.keys), writes(bag.tag) {
  let entries = &m^[bag^.keys];
  let count = total(entries: entries);
  tag_bag(bag: bag);
  return count;
}"),
    row("boxed_set", "total", TOTAL_FILL, false, "fn boxed_set(m: &ConcurrentHashMap<u8>, keys: &Box<KeySet>) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^.inner];
  let count = total(entries: entries);
  fill(keys: &keys^.inner);
  return count;
}"),
    row("consumed_set", "total", ("total(", "drop_keys("), false, "fn consumed_set(m: &ConcurrentHashMap<u8>) -> result: u64 reads(m) {
  let keys = key_set_new(capacity: 2_u64);
  let entries = &m^[keys];
  let count = total(entries: entries);
  drop_keys(keys: move keys);
  return count;
}"),
    row("replaced_set", "total", ("total(", "set keys"), false, "fn replaced_set(m: &ConcurrentHashMap<u8>) -> result: u64 reads(m) {
  let keys = key_set_new(capacity: 2_u64);
  let entries = &m^[keys];
  let count = total(entries: entries);
  set keys = key_set_new(capacity: 3_u64);
  return count;
}"),
    row("guarded_write", "total", TOTAL_FILL, false, "fn guarded_write(m: &ConcurrentHashMap<u8>, keys: &KeySet, go: Bool) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^];
  let count = total(entries: entries);
  if go {
    fill(keys: keys);
  }
  return count;
}"),
    row("guarded_use", "a conditional call", ("watch(", "fill("), false, "fn guarded_use(m: &ConcurrentHashMap<u8>, keys: &KeySet, go: Bool) -> result: unit reads(m), writes(keys) {
  let entries = &m^[keys^];
  if go {
    watch(entries: entries);
  }
  fill(keys: keys);
  return unit;
}"),
    row("guarded_use_other", "a conditional call", ("watch(", "fill("), true, "fn guarded_use_other(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet, go: Bool) -> result: unit reads(m), reads(keys), writes(other) {
  let entries = &m^[keys^];
  if go {
    watch(entries: entries);
  }
  fill(keys: other);
  return unit;
}"),
    row("entry_written", "a set statement", ("set slot^", "fill("), false, "fn entry_written(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: unit writes(m), writes(keys) {
  let entries = &m^[keys^];
  if 0_u64 < entries^.len {
    let slot = &entries^[0_u64];
    set slot^ = Some<u8>(value: 5_u8);
    fill(keys: keys);
  }
  return unit;
}"),
    row("length_read", "a let statement", ("let count", "fill("), false, "fn length_read(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^];
  let count = entries^.len;
  fill(keys: keys);
  return count;
}"),
    row("name_rebound_since", "total", TOTAL_FILL, false, "fn name_rebound_since(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), writes(keys) {
  let chosen = keys;
  let entries = &m^[chosen^];
  set chosen = other;
  let count = total(entries: entries);
  fill(keys: keys);
  return count;
}"),
    row("name_rebound_to_the_written", "total", TOTAL_FILL, true, "fn name_rebound_to_the_written(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), reads(keys), writes(other) {
  let chosen = keys;
  let entries = &m^[chosen^];
  set chosen = other;
  let count = total(entries: entries);
  fill(keys: other);
  return count;
}"),
    row("index_changed_since", "total", TOTAL_FILL, false, "fn index_changed_since(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let at = 0_u64;
  let chosen = &sets^[at];
  let entries = &m^[chosen^];
  set at = 1_u64;
  let count = total(entries: entries);
  fill(keys: &sets^[0_u64]);
  return count;
}"),
    row("same_element", "total", TOTAL_FILL, false, "fn same_element(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let chosen = &sets^[0_u64];
  let entries = &m^[chosen^];
  let count = total(entries: entries);
  fill(keys: &sets^[0_u64]);
  return count;
}"),
    row("other_element", "total", TOTAL_FILL, true, "fn other_element(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let chosen = &sets^[0_u64];
  let entries = &m^[chosen^];
  let count = total(entries: entries);
  fill(keys: &sets^[1_u64]);
  return count;
}"),
    row("set_under_a_subscript", "total", TOTAL_FILL, false, "fn set_under_a_subscript(m: &ConcurrentHashMap<u8>, sets: &[KeySet]) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let entries = &m^[sets^[0_u64]];
  let count = total(entries: entries);
  fill(keys: &sets^[0_u64]);
  return count;
}"),
    row("set_under_another_subscript", "total", TOTAL_FILL, true, "fn set_under_another_subscript(m: &ConcurrentHashMap<u8>, sets: &[KeySet]) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let entries = &m^[sets^[0_u64]];
  let count = total(entries: entries);
  fill(keys: &sets^[1_u64]);
  return count;
}"),
    row("written_before_the_formation", "fill", ("fill(", "total("), false, "fn written_before_the_formation(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  fill(keys: &sets^[0_u64]);
  let count = total(entries: &m^[sets^[0_u64]]);
  return count;
}"),
    row("inherited_set", "total", TOTAL_FILL, false, "fn inherited_set(m: &ConcurrentHashMap<u8>, outer: &ConcurrentHashMap<KeySet>, keys: &KeySet) -> result: u64 reads(m), reads(outer), writes(keys) {
  let parts = &outer^[keys^];
  if 0_u64 < parts^.len {
    match parts^[0_u64] {
      Some(value: inner) => {
        let entries = &m^[inner^];
        let count = total(entries: entries);
        fill(keys: keys);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("inherited_other_set", "total", TOTAL_FILL, true, "fn inherited_other_set(m: &ConcurrentHashMap<u8>, outer: &ConcurrentHashMap<KeySet>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), reads(outer), reads(keys), writes(other) {
  let parts = &outer^[keys^];
  if 0_u64 < parts^.len {
    match parts^[0_u64] {
      Some(value: inner) => {
        let entries = &m^[inner^];
        let count = total(entries: entries);
        fill(keys: other);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("inherited_through_a_join", "total", TOTAL_FILL, false, "fn inherited_through_a_join(m: &ConcurrentHashMap<u8>, outer: &ConcurrentHashMap<KeySet>, keys: &KeySet, other: &KeySet, pick: Bool) -> result: u64 reads(m), reads(outer), reads(other), writes(keys) {
  let parts = &outer^[keys^];
  if 0_u64 < parts^.len {
    match parts^[0_u64] {
      Some(value: inner) => {
        let chosen = other;
        if pick {
          set chosen = inner;
        }
        let entries = &m^[chosen^];
        let count = total(entries: entries);
        fill(keys: keys);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("inherited_through_a_loop", "total", TOTAL_FILL, false, "fn inherited_through_a_loop(m: &ConcurrentHashMap<u8>, outer: &ConcurrentHashMap<KeySet>, keys: &KeySet, other: &KeySet) -> result: u64 reads(m), reads(outer), reads(other), writes(keys) {
  let parts = &outer^[keys^];
  if 0_u64 < parts^.len {
    match parts^[0_u64] {
      Some(value: inner) => {
        let chosen = other;
        for (i in 0_u64..2_u64) {
          set chosen = inner;
        }
        let entries = &m^[chosen^];
        let count = total(entries: entries);
        fill(keys: keys);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("payload", "byte_of", ("byte_of(", "fill("), false, "fn payload(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^];
  if 0_u64 < entries^.len {
    match entries^[0_u64] {
      Some(value: byte) => {
        let count = byte_of(byte: byte);
        fill(keys: keys);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("range_of_an_entry", "length_of", ("length_of(", "fill("), false, "fn range_of_an_entry(m: &ConcurrentHashMap<Array<u8, 2>>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  let entries = &m^[keys^];
  if 0_u64 < entries^.len {
    match entries^[0_u64] {
      Some(value: bytes) => {
        let part = &bytes^[0_u64..1_u64];
        let count = length_of(part: part);
        fill(keys: keys);
        return count;
      }
      None() => {
      }
    }
  }
  return 0_u64;
}"),
    row("parameter_rebound", "total", TOTAL_FILL, false, "fn parameter_rebound(m: &ConcurrentHashMap<u8>, entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(m), writes(keys) {
  set entries = &m^[keys^];
  let count = total(entries: entries);
  fill(keys: keys);
  return count;
}"),
    row("parameter_as_given", "total", TOTAL_FILL, true, "fn parameter_as_given(entries: &Entries<u8>, keys: &KeySet) -> result: u64 reads(entries), writes(keys) {
  let count = total(entries: entries);
  fill(keys: keys);
  return count;
}"),
    row("two_targets_own", "total", TOTAL_FILL, false, "fn two_targets_own(store: Shared<ConcurrentHashMap<u8>>, second: Shared<ConcurrentHashMap<u8>>) -> result: u64 pure waits {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let sum = 0_u64;
  atomic a = &store[keys], b = &second[other] {
    let there = total(entries: b);
    let count = total(entries: a);
    fill(keys: &keys);
    set sum = there +wrap count;
  }
  return sum;
}"),
    row("two_targets_other", "total", TOTAL_FILL, true, "fn two_targets_other(store: Shared<ConcurrentHashMap<u8>>, second: Shared<ConcurrentHashMap<u8>>) -> result: u64 pure waits {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let sum = 0_u64;
  atomic a = &store[keys], b = &second[other] {
    let there = total(entries: b);
    let count = total(entries: a);
    fill(keys: &other);
    set sum = there +wrap count;
  }
  return sum;
}"),
    row("target_rebound_in_a_loop", "total", TOTAL_FILL, false, "fn target_rebound_in_a_loop(store: Shared<ConcurrentHashMap<u8>>, second: Shared<ConcurrentHashMap<u8>>) -> result: u64 pure waits {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let third = key_set_new(capacity: 2_u64);
  let sum = 0_u64;
  atomic a = &store[keys], b = &second[other] {
    let chosen = b;
    for (i in 0_u64..2_u64) {
      set chosen = a;
    }
    let count = total(entries: chosen);
    fill(keys: &keys);
    set sum = count;
  }
  return sum;
}"),
    row("target_rebound_in_a_loop_other", "total", TOTAL_FILL, true, "fn target_rebound_in_a_loop_other(store: Shared<ConcurrentHashMap<u8>>, second: Shared<ConcurrentHashMap<u8>>) -> result: u64 pure waits {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let third = key_set_new(capacity: 2_u64);
  let sum = 0_u64;
  atomic a = &store[keys], b = &second[other] {
    let chosen = b;
    for (i in 0_u64..2_u64) {
      set chosen = a;
    }
    let count = total(entries: chosen);
    fill(keys: &third);
    set sum = count;
  }
  return sum;
}"),
];

/// `index_changed_since` with a write of the element the index gives now,
/// which only the new checker tells from the one it gave at the formation.
pub(in super::super) const CHANGED_INDEX: Row = row("index_now", "total", TOTAL_FILL, true, "fn index_now(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: u64 reads(m), writes(sets) contract {
  requires 2_u64 <= sets^.len;
} {
  let at = 0_u64;
  let chosen = &sets^[at];
  let entries = &m^[chosen^];
  set at = 1_u64;
  let count = total(entries: entries);
  fill(keys: &sets^[at]);
  return count;
}");

const ENTRY: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// The active checker's verdict on the last pair of the row whose first
/// member is the row's, which is the one beside the write.
fn active(table: &PermissionMetadata, row: &Row) -> String {
    let pairs = &function_table(table, row.name).pairs;
    let pair = pairs.iter().rfind(|pair| {
        pair.first.callee_name == row.first && pair.second.callee_name != "a return statement"
    });
    match pair.map(|pair| &pair.verdict) {
        Some(PermissionVerdict::PermittedEligible) => "granted".to_owned(),
        Some(PermissionVerdict::Denied(Denial::Footprint { .. })) => "overlaps".to_owned(),
        Some(other) => format!("{other:?}"),
        None => format!("no such pair in {pairs:?}"),
    }
}

#[test]
fn every_way_to_a_maps_entries_reads_the_key_sets_they_depend_on() {
    let table = permission_of(format!("{}{ENTRY}", source()).as_bytes());
    let wrong = ROWS
        .iter()
        .map(|row| (row.name, active(&table, row), if row.overlaps { "granted" } else { "overlaps" }))
        .filter(|(_, verdict, expected)| verdict != expected)
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// [PAR-1] a run may overlap only when every pair in it may: a statement
/// between the use and the write that is apart from both leaves the two
/// ordered.
#[test]
fn a_run_never_holds_a_use_of_entries_and_a_write_of_their_key_set() {
    let together = |rows: &str, written: &str| {
        let source = format!(
            "{ITEMS}fn run(m: &ConcurrentHashMap<u8>, keys: &KeySet, other: &KeySet, bag: &Bag) -> result: u64 reads(m), {rows}, writes(bag.tag) {{
  let entries = &m^[keys^];
  let count = total(entries: entries);
  tag_bag(bag: bag);
  fill(keys: {written});
  return count;
}}
{ENTRY}"
        );
        let table = permission_of(source.as_bytes());
        function_table(&table, "run").runs.iter().any(|run| {
            let holds = |name| run.sites.iter().any(|site| site.callee_name == name);
            holds("total") && holds("fill")
        })
    };
    let own = together("writes(keys)", "keys");
    let other = together("reads(keys), writes(other)", "other");
    assert_eq!((own, other), (false, true));
}
