//! [PAR-1, PRE-1] the draft places a map as a local or in a field, and an
//! entries reference depends on its key set there as it does below a shared
//! map: a call that uses the reference has no permission to overlap a write
//! of the set, under the checker whose permission the lowering takes and
//! under the new one.

use super::super::FrontEnd;
use super::super::with_checked_program_using;
use crate::semantic::kernel::permission::Verdict;
use crate::semantic::kernel::permission::recording::Recording;
use crate::{CompilerLimits, RuleSet, SourceInput};

const SOURCE: &str = "const letters: Array<u8, 2> =[97_u8, 98_u8];

struct Store {
  users: ConcurrentHashMap<u64>;
  updates: u64;
}

struct Node {
  users: ConcurrentHashMap<u64>;
  next: Option<Box<Node>>;
}

fn total(entries: &Entries<u64>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn local_map() -> result: u64 pure {
  let m = map_new::<u64>(capacity: 2_u64);
  let keys = key_set_new(capacity: 2_u64);
  let count = total(entries: &m[keys]);
  fill(keys: &keys);
  return count;
}

fn local_map_named() -> result: u64 pure {
  let m = map_new::<u64>(capacity: 2_u64);
  let keys = key_set_new(capacity: 2_u64);
  let entries = &m[keys];
  let count = total(entries: entries);
  fill(keys: &keys);
  return count;
}

fn local_map_other_set() -> result: u64 pure {
  let m = map_new::<u64>(capacity: 2_u64);
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let entries = &m[keys];
  let count = total(entries: entries);
  fill(keys: &other);
  return count;
}

fn field_map(store: &Shared<Store>) -> result: u64 reads(store) waits {
  let keys = key_set_new(capacity: 2_u64);
  let count = 0_u64;
  atomic s = &store^ {
    set count = total(entries: &s^.users[keys]);
    fill(keys: &keys);
  }
  return count;
}

fn field_map_named(store: &Shared<Store>) -> result: u64 reads(store) waits {
  let keys = key_set_new(capacity: 2_u64);
  let count = 0_u64;
  atomic s = &store^ {
    let entries = &s^.users[keys];
    set count = total(entries: entries);
    fill(keys: &keys);
  }
  return count;
}

fn field_map_other_set(store: &Shared<Store>) -> result: u64 reads(store) waits {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  let count = 0_u64;
  atomic s = &store^ {
    let entries = &s^.users[keys];
    set count = total(entries: entries);
    fill(keys: &other);
  }
  return count;
}

fn below_a_cursor(root: &Node, keys: &KeySet) -> result: u64 reads(root), writes(keys) {
  let cursor = root;
  let entries = &cursor^.users[keys^];
  for (i in 0_u64..2_u64) {
    match cursor^.next {
      Some(value: child) => {
        set cursor = &child^.inner;
      }
      None() => {
        break;
      }
    }
    set entries = &cursor^.users[keys^];
  }
  let count = total(entries: entries);
  fill(keys: keys);
  return count;
}

fn stamp(name: &Array<u8, 2>) -> result: unit writes(name) {
  set name^[0_u64] = 98_u8;
  return unit;
}

fn weigh(slot: &Option<u64>) -> result: u64 reads(slot) {
  match slot^ {
    Some(value: seen) => {
      return seen^;
    }
    None() => {
      return 1_u64;
    }
  }
}

fn set_then_entries(store: &Store) -> result: u64 reads(store) {
  let keys = key_set_new(capacity: 2_u64);
  fill(keys: &keys);
  let count = total(entries: &store^.users[keys]);
  return count;
}

fn other_set_then_entries(store: &Store) -> result: u64 reads(store) {
  let keys = key_set_new(capacity: 2_u64);
  let other = key_set_new(capacity: 2_u64);
  fill(keys: &other);
  let count = total(entries: &store^.users[keys]);
  return count;
}

fn bytes_then_entry(store: &Store) -> result: u64 reads(store) {
  let name = array_filled::<u8, 2>(value: 97_u8);
  stamp(name: &name);
  let count = weigh(slot: &store^.users[&name[0_u64..1_u64]]);
  return count;
}

fn other_bytes_then_entry(store: &Store) -> result: u64 reads(store) {
  let name = array_filled::<u8, 2>(value: 97_u8);
  let spare = array_filled::<u8, 2>(value: 97_u8);
  stamp(name: &spare);
  let count = weigh(slot: &store^.users[&name[0_u64..1_u64]]);
  return count;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Each function of [`SOURCE`] with a pair of calls, the two callees in their
/// order, and whether the calls may overlap. `below_a_cursor` takes its
/// entries from a map in a list node some unknown number of links below the
/// root.
const PAIRS: [(&str, &str, &str, bool); 11] = [
    ("local_map", "total", "fill", false),
    ("local_map_named", "total", "fill", false),
    ("local_map_other_set", "total", "fill", true),
    ("field_map", "total", "fill", false),
    ("field_map_named", "total", "fill", false),
    ("field_map_other_set", "total", "fill", true),
    ("below_a_cursor", "total", "fill", false),
    ("set_then_entries", "fill", "total", false),
    ("other_set_then_entries", "fill", "total", true),
    ("bytes_then_entry", "stamp", "weigh", false),
    ("other_bytes_then_entry", "stamp", "weigh", true),
];

#[test]
fn a_call_that_uses_a_nested_maps_entries_keeps_its_order_with_a_write_of_their_key_set() {
    let recording = Recording::start();
    let active = with_checked_program_using(
        &[SourceInput::new("draft.wf", SOURCE.as_bytes())],
        None,
        CompilerLimits::default(),
        FrontEnd::under(RuleSet::Draft),
        crate::VerdictScope::BUNDLE,
        |checked, _| Ok(checked.data.permission.clone()),
    )
    .unwrap_or_else(|failure| panic!("the draft's rules accept the program: {failure}"));
    let functions = recording
        .finish()
        .into_iter()
        .filter(|group| group.old.is_some())
        .flat_map(|group| group.functions)
        .collect::<Vec<_>>();
    let verdicts = PAIRS.map(|(name, first, second, _)| {
        let lowered = active
            .named(name)
            .and_then(|function| {
                function
                    .pairs
                    .iter()
                    .find(|pair| {
                        // In an atomic statement the call is the right side of a `set`.
                        [first, "a set statement"].contains(&pair.first.callee_name.as_str())
                            && pair.second.callee_name == second
                    })
            })
            .unwrap_or_else(|| panic!("{name}: the two calls are a pair"));
        let record = functions
            .iter()
            .find(|record| record.function == name)
            .unwrap_or_else(|| panic!("{name}: the new checker judges it"));
        let new = record
            .permissions
            .as_ref()
            .unwrap_or_else(|failure| panic!("{name}: {}", failure.0))
            .pairs
            .iter()
            .find(|pair| {
                record.spell(&pair.first).contains(&format!("{first}("))
                    && record.spell(&pair.second).contains(&format!("{second}("))
            })
            .unwrap_or_else(|| panic!("{name}: the new checker judges the two calls"));
        (name, lowered.verdict.is_eligible(), matches!(new.verdict, Verdict::Granted))
    });
    assert_eq!(verdicts, PAIRS.map(|(name, _, _, overlaps)| (name, overlaps, overlaps)));
}
