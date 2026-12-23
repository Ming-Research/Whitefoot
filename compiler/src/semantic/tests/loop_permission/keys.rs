//! Loops that select a shared map's entries [PAR-2, OP-4]: an entry is found
//! by reading the key's bytes or the key set, so the loop has no permission
//! where another iteration may write them.

use super::super::super::loop_permission::LoopVerdict;
use super::{only_loop, permission_of};

/// One counted loop for each way of naming what selects the entries, each
/// writing its count to `out^[i]`. The `fixed` ones read in every iteration a
/// key one iteration writes: bytes named by a borrow, bytes named by a
/// reference variable, and a key set. `own_bytes` and `own_set` write and read
/// their own key, and `unwritten` writes no key.
pub(in super::super) const KEYED_LOOPS: &str = r#"const letters: Array<u8, 2> =[97_u8, 98_u8];

fn seen(slot: &Option<u8>) -> result: u64 reads(slot) {
  match slot^ {
    Some(value: byte) => {
      return 1_u64;
    }
    None() => {
      return 0_u64;
    }
  }
}

fn total(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn fixed_bytes(m: &ConcurrentHashMap<u8>, names: &[u8], out: &[u64]) -> result: unit reads(m), writes(names), writes(out) contract {
  requires 4_u64 <= names^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    set names^[i] = 98_u8;
    let count = seen(slot: &m^[&names^[0_u64..1_u64]]);
    set out^[i] = count;
  }
  return unit;
}

fn fixed_variable(m: &ConcurrentHashMap<u8>, names: &[u8], out: &[u64]) -> result: unit reads(m), writes(names), writes(out) contract {
  requires 4_u64 <= names^.len;
  requires 4_u64 <= out^.len;
} {
  let key = &names^[0_u64..1_u64];
  for (i in 0_u64..4_u64) {
    set names^[i] = 98_u8;
    let count = seen(slot: &m^[key]);
    set out^[i] = count;
  }
  return unit;
}

fn fixed_set(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    fill(keys: &sets^[i]);
    let first = &sets^[0_u64];
    let count = total(entries: &m^[first^]);
    set out^[i] = count;
  }
  return unit;
}

fn own_bytes(m: &ConcurrentHashMap<u8>, names: &[Array<u8, 2>], out: &[u64]) -> result: unit reads(m), writes(names), writes(out) contract {
  requires 4_u64 <= names^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    set names^[i][0_u64] = 98_u8;
    let count = seen(slot: &m^[&names^[i][0_u64..1_u64]]);
    set out^[i] = count;
  }
  return unit;
}

fn own_set(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    fill(keys: &sets^[i]);
    let own_keys = &sets^[i];
    let count = total(entries: &m^[own_keys^]);
    set out^[i] = count;
  }
  return unit;
}

fn unwritten(m: &ConcurrentHashMap<u8>, names: &[u8], out: &[u64]) -> result: unit reads(m), reads(names), writes(out) contract {
  requires 4_u64 <= names^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    let count = seen(slot: &m^[&names^[0_u64..1_u64]]);
    set out^[i] = count;
  }
  return unit;
}
"#;

/// Whether each loop of [`KEYED_LOOPS`] has permission under both checkers.
/// The new one grants `own_set` too; the active one follows no element of the
/// loop through a reference variable the body binds.
pub(in super::super) const KEYED_LOOP_VERDICTS: [(&str, bool); 5] = [
    ("fixed_bytes", false),
    ("fixed_variable", false),
    ("fixed_set", false),
    ("own_bytes", true),
    ("unwritten", true),
];

#[test]
fn a_loop_reads_the_keys_that_select_its_entries() {
    let table = permission_of(KEYED_LOOPS.as_bytes());
    let verdicts = KEYED_LOOP_VERDICTS.map(|(name, _)| {
        let granted = matches!(only_loop(&table, name).verdict, LoopVerdict::PermittedEligible);
        (name, granted)
    });
    assert_eq!(verdicts, KEYED_LOOP_VERDICTS);
    assert!(matches!(only_loop(&table, "own_set").verdict, LoopVerdict::Denied(_)));
}
