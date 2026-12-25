//! PAR-2 writes of map entries selected by key sets [SHARE-2]: positions name
//! distinct entries within one selection only, and only where every iteration
//! writes through the same one. A range's positions follow the same rule.

use super::*;

/// [PAR-2, OWN-7, SHARE-2] each iteration selects entries by a set of its
/// own, and two sets may hold one key at different positions.
#[test]
fn entries_of_a_key_set_each_iteration_selects_are_shared_writes() {
    let source = br#"fn spread(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < entries^.len {
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "spread", 2);
}

/// [PAR-2, SHARE-2] one selection's positions name distinct entries.
#[test]
fn entries_of_one_key_set_are_an_element_family() {
    let source = br#"fn fill(m: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: unit reads(keys), writes(m) {
  let entries = &m^[keys^];
  for (at in 0_u64..entries^.len) {
    set entries^[at] = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    permitted(source, "fill");
}

/// [PAR-2, OWN-7, SHARE-2] two sets may hold one key at different positions,
/// so one iteration's write through one of them may reach the entry another
/// iteration writes through the other, although both use the same map of the
/// binder.
#[test]
fn entries_of_two_key_sets_at_one_position_are_shared_writes() {
    let source = br#"fn both(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet) -> result: unit reads(first), reads(second), writes(m) {
  let left = &m^[first^];
  let right = &m^[second^];
  if left^.len == right^.len {
    for (at in 0_u64..left^.len) {
      set left^[at] = Some<u8>(value: 1_u8);
      set right^[at] = Some<u8>(value: 2_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "both", 2);
}

/// [PAR-2, OWN-7, SHARE-2] the same with no read of the entries' length in
/// the body: the written root alone must tell the iterations' selections
/// apart, since two of them may hold one key at different positions.
#[test]
fn a_selection_formed_in_the_body_is_no_fixed_element_root() {
    let source = br#"fn spread(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < own^.len {
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "spread", 2);
}

/// [PAR-2, OWN-7] each iteration's range starts elsewhere, so every
/// iteration writes `xs[m]` although each uses its own position.
#[test]
fn a_range_formed_in_the_body_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u8], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let tail = &xs^[start..xs^.len];
    set tail^[at] = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "gather", 2);
}

/// [PAR-2, OWN-7] the same with no read of the run's length in the body, so
/// that the written root alone shows the ranges differ.
#[test]
fn a_range_from_a_moving_start_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u8], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    set tail^[at] = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "gather", 2);
}

/// [PAR-2, REF-4] a range formed again from one start keeps each position's
/// element.
#[test]
fn a_range_formed_again_from_one_start_is_a_fixed_element_root() {
    let source = br#"fn fill(xs: &[u8], m: u64) -> result: unit writes(xs) contract {
  requires m <= xs^.len;
} {
  for (at in 0_u64..m) {
    let head = &xs^[0_u64..m];
    set head^[at] = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    permitted(source, "fill");
}

/// [PAR-2, SHARE-2] a call that writes its entry argument is the same write,
/// so the selection each iteration forms is no fixed root for it either.
#[test]
fn a_call_writing_an_entry_of_a_selection_formed_in_the_body_is_a_shared_write() {
    let source = br#"fn put(slot: &Option<u8>) -> result: unit writes(slot) {
  set slot^ = Some<u8>(value: 1_u8);
  return unit;
}

fn spread(m: &ConcurrentHashMap<u8>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < own^.len {
      put(slot: &entries^[at]);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "spread", 2);
}

/// [PAR-2, OWN-7] the loop's own counter is a moving start: iteration `at`
/// writes position `8 - at` of the run from `at`, which is `xs[8]` each time.
#[test]
fn a_range_from_the_loop_counter_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u8]) -> result: unit writes(xs) contract {
  requires 17_u64 <= xs^.len;
} {
  for (at in 0_u64..8_u64) {
    let position = 8_u64 - at;
    let end = at + 9_u64;
    let part = &xs^[at..end];
    set part^[position] = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "gather", 2);
}

/// [PAR-2, OWN-7, REF-4] a range from a fixed start below a range from a moving
/// one still moves: every iteration writes `xs[m]`.
#[test]
fn a_fixed_range_below_a_moving_one_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u8], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    let size = end - start;
    let part = &tail^[0_u64..size];
    set part^[at] = 1_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "gather", 2);
}

/// [PAR-2, OWN-7] a call that writes its element argument is the same write.
#[test]
fn a_call_writing_an_element_of_a_moving_range_is_a_shared_write() {
    let source = br#"fn put(slot: &u8) -> result: unit writes(slot) {
  set slot^ = 1_u8;
  return unit;
}

fn gather(xs: &[u8], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    put(slot: &tail^[at]);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    denied(source, "gather", 2);
}

/// [PAR-2, SHARE-2] a selection of entries to write notes its keys in the
/// statement's one record of the map, so no two iterations form one at the
/// same time, although each writes an entry of its own through a selection
/// formed before the loop. Where the loop writes nothing of the map, its
/// selections only look entries up, also in a function that writes the map
/// after the loop.
#[test]
fn a_loop_that_selects_entries_to_write_in_each_iteration_enters_the_map() {
    let source = r#"fn fill(m: &ConcurrentHashMap<u8>, keys: &KeySet, others: &KeySet) -> result: unit reads(keys), reads(others), writes(m) {
  let entries = &m^[keys^];
  for (at in 0_u64..entries^.len) {
    let beside = &m^[others^];
    set entries^[at] = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let denial = denied(source.as_bytes(), "fill", 2);
    assert!(matches!(denial, LoopDenial::EntersMap { .. }), "{denial:?}");
    let reading = source
        .replace("    set entries^[at] = Some<u8>(value: 1_u8);\n", "    let count = beside^.len;\n")
        .replace("  return unit;\n", "  map_clear::<u8>(map: m);\n  return unit;\n");
    permitted(reading.as_bytes(), "fill");
}

/// [PAR-2, SHARE-2, OWN-7] one entry selected to write by its key enters the
/// map as a key set's do, also in a branch and through a second target that
/// may name the same map. Another map's selections leave the loop its
/// permission.
#[test]
fn only_a_selection_in_the_written_map_enters_it() {
    let source = |other: &str, row: &str, selection: &str, after: &str| {
        format!(
            r#"fn fill(m: &ConcurrentHashMap<u8>, {other}keys: &KeySet, key: &[u8]) -> result: unit reads(keys), reads(key), writes(m){row} {{
  let entries = &m^[keys^];
  for (at in 0_u64..entries^.len) {{
{selection}
    set entries^[at] = Some<u8>(value: 1_u8);
  }}
{after}  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    for selection in [
        "    let beside = &m^[key];",
        "    if at < 3_u64 {\n      let beside = &m^[key];\n    }",
    ] {
        let denial = denied(source("", "", selection, "").as_bytes(), "fill", 2);
        assert!(matches!(denial, LoopDenial::EntersMap { .. }), "{selection}: {denial:?}");
    }
    let other = source(
        "n: &ConcurrentHashMap<u8>, ",
        ", writes(n)",
        "    let beside = &n^[key];",
        "  map_clear::<u8>(map: n);\n",
    );
    permitted(other.as_bytes(), "fill");

    let aliased = br#"fn fill(first: &Shared<ConcurrentHashMap<u8>>, second: &Shared<ConcurrentHashMap<u8>>, keys: &KeySet, key: &[u8]) -> result: unit reads(first), reads(second), reads(keys), reads(key) waits {
  atomic m = &first^, n = &second^ {
    let entries = &m^[keys^];
    for (at in 0_u64..entries^.len) {
      let beside = &n^[key];
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let denial = denied(aliased, "fill", 2);
    assert!(matches!(denial, LoopDenial::EntersMap { .. }), "{denial:?}");
}
