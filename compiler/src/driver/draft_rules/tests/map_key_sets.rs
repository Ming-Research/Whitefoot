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

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Each function of [`SOURCE`] that calls `total` and then `fill`, and
/// whether the two calls may overlap. The last takes its entries from a map
/// in a list node some unknown number of links below the root.
const PAIRS: [(&str, bool); 7] = [
    ("local_map", false),
    ("local_map_named", false),
    ("local_map_other_set", true),
    ("field_map", false),
    ("field_map_named", false),
    ("field_map_other_set", true),
    ("below_a_cursor", false),
];

#[test]
fn a_call_that_uses_a_nested_maps_entries_keeps_its_order_with_a_write_of_their_key_set() {
    let recording = Recording::start();
    let active = with_checked_program_using(
        &[SourceInput::new("draft.wf", SOURCE.as_bytes())],
        None,
        CompilerLimits::default(),
        FrontEnd::under(RuleSet::Draft),
        |checked, _| Ok(checked.data.permission.clone()),
    )
    .unwrap_or_else(|failure| panic!("the draft's rules accept the program: {failure}"));
    let functions = recording
        .finish()
        .into_iter()
        .filter(|group| group.old.is_some())
        .flat_map(|group| group.functions)
        .collect::<Vec<_>>();
    let verdicts = PAIRS.map(|(name, _)| {
        let lowered = active
            .named(name)
            .and_then(|function| {
                function
                    .pairs
                    .iter()
                    .find(|pair| {
                        // In an atomic statement the call is the right side of a `set`.
                        matches!(pair.first.callee_name.as_str(), "total" | "a set statement")
                            && pair.second.callee_name == "fill"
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
            .find(|pair| record.spell(&pair.first).contains("total(") && record.spell(&pair.second).contains("fill("))
            .unwrap_or_else(|| panic!("{name}: the new checker judges the two calls"));
        (name, lowered.verdict.is_eligible(), matches!(new.verdict, Verdict::Granted))
    });
    assert_eq!(verdicts, PAIRS.map(|(name, overlaps)| (name, overlaps, overlaps)));
}
