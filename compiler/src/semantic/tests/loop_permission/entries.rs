//! PAR-2 writes of map entries selected by key sets [SHARE-2]: positions name
//! distinct entries within one selection only, and only where every iteration
//! writes through the same one. A range's positions follow the same rule.

use super::*;

/// [PAR-2, OWN-7, SHARE-2] each iteration selects entries by a set of its
/// own, and two sets may hold one key at different positions.
#[test]
fn entries_of_a_key_set_each_iteration_selects_are_shared_writes() {
    let source = br#"fn spread(m: &ConcurrentHashMap<u64>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < entries^.len {
      set entries^[at] = Some<u64>(value: at);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "spread");
}

/// [PAR-2, SHARE-2] one selection's positions name distinct entries.
#[test]
fn entries_of_one_key_set_are_an_element_family() {
    let source = br#"fn fill(m: &ConcurrentHashMap<u64>, keys: &KeySet) -> result: unit reads(keys), writes(m) {
  let entries = &m^[keys^];
  for (at in 0_u64..entries^.len) {
    set entries^[at] = Some<u64>(value: at);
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
    let source = br#"fn both(m: &ConcurrentHashMap<u64>, first: &KeySet, second: &KeySet) -> result: unit reads(first), reads(second), writes(m) {
  let left = &m^[first^];
  let right = &m^[second^];
  if left^.len == right^.len {
    for (at in 0_u64..left^.len) {
      set left^[at] = Some<u64>(value: at);
      set right^[at] = Some<u64>(value: 9_u64);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "both");
}

/// [PAR-2, OWN-7, SHARE-2] the same with no read of the entries' length in
/// the body: the written root alone must tell the iterations' selections
/// apart, since two of them may hold one key at different positions.
#[test]
fn a_selection_formed_in_the_body_is_no_fixed_element_root() {
    let source = br#"fn spread(m: &ConcurrentHashMap<u64>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < own^.len {
      set entries^[at] = Some<u64>(value: at);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "spread");
}

/// [PAR-2, OWN-7] each iteration's range starts elsewhere, so every
/// iteration writes `xs[m]` although each uses its own position.
#[test]
fn a_range_formed_in_the_body_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u64], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let tail = &xs^[start..xs^.len];
    set tail^[at] = at;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "gather");
}

/// [PAR-2, OWN-7] the same with no read of the run's length in the body, so
/// that the written root alone shows the ranges differ.
#[test]
fn a_range_from_a_moving_start_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u64], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    set tail^[at] = at;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "gather");
}

/// [PAR-2, REF-4] a range formed again from one start keeps each position's
/// element.
#[test]
fn a_range_formed_again_from_one_start_is_a_fixed_element_root() {
    let source = br#"fn fill(xs: &[u64], m: u64) -> result: unit writes(xs) contract {
  requires m <= xs^.len;
} {
  for (at in 0_u64..m) {
    let head = &xs^[0_u64..m];
    set head^[at] = at;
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
    let source = br#"fn put(slot: &Option<u64>, at: u64) -> result: unit writes(slot) {
  set slot^ = Some<u64>(value: at);
  return unit;
}

fn spread(m: &ConcurrentHashMap<u64>, sets: &Slots<KeySet, 4>) -> result: unit reads(sets), writes(m) {
  for (at in 0_u64..sets^.len) {
    let own = &sets^[at];
    let entries = &m^[own^];
    if at < own^.len {
      put(slot: &entries^[at], at: at);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "spread");
}

/// [PAR-2, OWN-7] the loop's own counter is a moving start: iteration `at`
/// writes position `8 - at` of the run from `at`, which is `xs[8]` each time.
#[test]
fn a_range_from_the_loop_counter_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u64]) -> result: unit writes(xs) contract {
  requires 17_u64 <= xs^.len;
} {
  for (at in 0_u64..8_u64) {
    let position = 8_u64 - at;
    let end = at + 9_u64;
    let part = &xs^[at..end];
    set part^[position] = at;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "gather");
}

/// [PAR-2, OWN-7, REF-4] a range from a fixed start below a range from a moving
/// one still moves: every iteration writes `xs[m]`.
#[test]
fn a_fixed_range_below_a_moving_one_is_no_fixed_element_root() {
    let source = br#"fn gather(xs: &[u64], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    let size = end - start;
    let part = &tail^[0_u64..size];
    set part^[at] = at;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "gather");
}

/// [PAR-2, OWN-7] a call that writes its element argument is the same write.
#[test]
fn a_call_writing_an_element_of_a_moving_range_is_a_shared_write() {
    let source = br#"fn put(slot: &u64, at: u64) -> result: unit writes(slot) {
  set slot^ = at;
  return unit;
}

fn gather(xs: &[u64], m: u64) -> result: unit writes(xs) contract {
  requires m < xs^.len;
} {
  for (at in 0_u64..m) {
    let start = m - at;
    let end = m + 1_u64;
    let tail = &xs^[start..end];
    put(slot: &tail^[at], at: at);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    overlapping(source, "gather");
}

/// [PAR-2, SHARE-2] a selection of entries reads its keys and changes nothing
/// of the map, so a loop that selects others in each round keeps the
/// permission of its writes. Selecting one to write may still move the map's
/// other entries where it runs, so lowering is told each such selection in a
/// map the iterations share: also a key's, and in a branch.
#[test]
fn a_loop_is_told_the_selections_its_iterations_make_in_one_map() {
    let source = |read: &str, selection: &str| {
        format!(
            r#"fn fill(m: &ConcurrentHashMap<u64>, keys: &KeySet, others: &KeySet, key: &[u8]) -> result: unit reads(keys), reads({read}), writes(m) {{
  let entries = &m^[keys^];
  for (at in 0_u64..entries^.len) {{
{selection}
    set entries^[at] = Some<u64>(value: at);
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    for (read, selection) in [
        ("others", "    let beside = &m^[others^];"),
        ("key", "    let beside = &m^[key];"),
        (
            "key",
            "    if at < 3_u64 {\n      let beside = &m^[key];\n    }",
        ),
    ] {
        assert_eq!(
            permitted(source(read, selection).as_bytes(), "fill")
                .entered
                .len(),
            1,
            "{selection}"
        );
    }
    assert!(
        permitted(
            source("others", "    let count = others^.len;").as_bytes(),
            "fill"
        )
        .entered
        .is_empty()
    );
}

/// [PAR-2, OWN-7] each iteration's selection in a map of its own meets no
/// other's, and one in a map every iteration names may select an entry the
/// others write.
#[test]
fn a_selection_in_each_iterations_own_map_is_apart() {
    let source = |map: &str, written: &str| {
        format!(
            r#"fn fill(maps: &Slots<ConcurrentHashMap<u64>, 4>, keys: &KeySet) -> result: unit reads(keys), writes(maps) {{
  for (at in 0_u64..maps^.len) {{
    let entries = &maps^[{map}][keys^];
    if {written} < entries^.len {{
      set entries^[{written}] = Some<u64>(value: at);
    }}
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        )
    };
    assert!(
        permitted(source("at", "0_u64").as_bytes(), "fill")
            .entered
            .is_empty()
    );
    let shared = source("0_u64", "at").replace(
        "  for (at",
        "  if maps^.len == 0_u64 {\n    return unit;\n  }\n  for (at",
    );
    overlapping(shared.as_bytes(), "fill");
}
