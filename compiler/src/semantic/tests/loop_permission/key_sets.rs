//! Loops that use an entries reference while an iteration writes a key set
//! [PAR-2, SHARE-2]: the reference finds its entries through the set it was
//! formed under, so every iteration that names it reads that set.

use super::super::super::loop_permission::LoopVerdict;
use super::{only_loop, permission_of};

/// `outer_set` uses in every iteration a reference formed before the loop,
/// and `own_set_formed` one it forms under the set the same iteration writes.
pub(in super::super) const ENTRIES_LOOPS: &str = r#"const letters: Array<u8, 2> =[97_u8, 98_u8];

fn total(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn outer_set(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64], last: u64) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires last < sets^.len;
  requires last <= out^.len;
} {
  let chosen = &sets^[last];
  let entries = &m^[chosen^];
  for (at in 0_u64..last) {
    let count = total(entries: entries);
    set out^[at] = count;
    fill(keys: &sets^[at]);
  }
  return unit;
}

fn own_set_formed(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    let chosen = &sets^[i];
    let entries = &m^[chosen^];
    let count = total(entries: entries);
    set out^[i] = count;
    fill(keys: &sets^[i]);
  }
  return unit;
}
"#;

/// The active checker does not relate `last` to the iterations' own
/// elements, so it denies `outer_set`; the new one proves the sets apart.
#[test]
fn a_loop_reads_the_key_sets_of_the_references_it_uses() {
    let table = permission_of(ENTRIES_LOOPS.as_bytes());
    let verdict = |name| &only_loop(&table, name).verdict;
    assert!(matches!(verdict("outer_set"), LoopVerdict::Denied(_)), "{:?}", verdict("outer_set"));
    assert_eq!(*verdict("own_set_formed"), LoopVerdict::PermittedEligible);
}
