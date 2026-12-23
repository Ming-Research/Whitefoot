//! [PAR-2, SHARE-2] loops whose iteration uses entries selected by a key set
//! another iteration may write, and loops that must keep their permission
//! beside a set no iteration writes.

use super::super::super::loop_permission::LoopVerdict;
use super::{only_loop, permission_of};

/// `next_set` reads the set the next iteration writes, and `last_set` one
/// that the last iteration writes. `outer_alias` uses, by an alias made in
/// the body, entries whose set no iteration writes; `read_only` writes no
/// set, and `sets_apart` writes sets of another parameter.
pub(in super::super) const LOOPS: &str = r#"const letters: Array<u8, 2> =[97_u8, 98_u8];

fn total(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

fn next_set(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..3_u64) {
    let next = i + 1_u64;
    let chosen = &sets^[next];
    let entries = &m^[chosen^];
    let count = total(entries: entries);
    set out^[i] = count;
    fill(keys: &sets^[i]);
  }
  return unit;
}

fn last_set(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  for (i in 0_u64..4_u64) {
    let chosen = &sets^[3_u64];
    let entries = &m^[chosen^];
    let count = total(entries: entries);
    set out^[i] = count;
    fill(keys: &sets^[i]);
  }
  return unit;
}

fn outer_alias(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>, out: &[u64], last: u64) -> result: unit reads(m), writes(sets), writes(out) contract {
  requires last < sets^.len;
  requires last <= out^.len;
} {
  let chosen = &sets^[last];
  let entries = &m^[chosen^];
  for (i in 0_u64..last) {
    let mine = entries;
    let count = total(entries: mine);
    set out^[i] = count;
    fill(keys: &sets^[i]);
  }
  return unit;
}

fn read_only(m: &ConcurrentHashMap<u8>, keys: &KeySet, out: &[u64]) -> result: unit reads(m), reads(keys), writes(out) contract {
  requires 4_u64 <= out^.len;
} {
  let entries = &m^[keys^];
  for (i in 0_u64..4_u64) {
    let count = total(entries: entries);
    set out^[i] = count;
  }
  return unit;
}

fn sets_apart(m: &ConcurrentHashMap<u8>, keys: &KeySet, sets: &Slots<KeySet, 4>, out: &[u64]) -> result: unit reads(m), reads(keys), writes(sets), writes(out) contract {
  requires 4_u64 <= sets^.len;
  requires 4_u64 <= out^.len;
} {
  let entries = &m^[keys^];
  for (i in 0_u64..4_u64) {
    let count = total(entries: entries);
    set out^[i] = count;
    fill(keys: &sets^[i]);
  }
  return unit;
}
"#;

/// The active checker does not relate `last` to the iterations' own elements,
/// so it denies `outer_alias`, which the new one grants.
#[test]
fn a_loop_reads_the_key_set_another_iteration_may_write() {
    let source = format!(
        "{LOOPS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    let table = permission_of(source.as_bytes());
    let expected = [
        ("next_set", false),
        ("last_set", false),
        ("outer_alias", false),
        ("read_only", true),
        ("sets_apart", true),
    ];
    let verdicts = expected.map(|(name, _)| {
        let verdict = &only_loop(&table, name).verdict;
        (name, matches!(verdict, LoopVerdict::PermittedEligible))
    });
    assert_eq!(verdicts, expected);
}
