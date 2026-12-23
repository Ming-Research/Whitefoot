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
