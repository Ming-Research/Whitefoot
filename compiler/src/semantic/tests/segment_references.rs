//! [REF-4, OP-15] forming `&s[i]` reads `s[i].len` and forming `&s.all` reads `s.len`, so neither
//! overlaps a statement that replaces the whole of `s`, while work on another segment leaves both
//! apart. The active permission and the checker's judge the same functions.

use super::permission::permission_of;

pub(super) mod corners;

/// Each function holds the one pair its name says.
pub(super) const FUNCTIONS: &str = r#"fn build(n: u64, width: u64) -> result: Box<Segments<u64>> pure {
  let lengths = box_array_filled::<u64>(count: n, value: width);
  let count = lengths.inner.len;
  return box_segments_filled::<u64>(lengths: &lengths.inner[0_u64..count], value: 7_u64);
}

fn fill(item: u64, window: &[u64]) -> result: unit writes(window) {
  let count = window^.len;
  for (j in 0_u64..count) {
    set window^[j] = item;
  }
  return unit;
}

fn replaced_before_all() -> result: u64 pure {
  let s = build(n: 2_u64, width: 1_u64);
  let t = build(n: 6_u64, width: 5_u64);
  swap(first: &s, second: &t);
  let run = &s.inner.all;
  return run^.len;
}

fn replaced_after_one() -> result: u64 pure {
  let s = build(n: 2_u64, width: 1_u64);
  let t = build(n: 6_u64, width: 5_u64);
  if s.inner.len == 0_u64 {
    return 0_u64;
  }
  let run = &s.inner[0_u64];
  swap(first: &s, second: &t);
  return 0_u64;
}

fn written_before_all() -> result: u64 pure {
  let s = build(n: 2_u64, width: 3_u64);
  if s.inner.len < 2_u64 {
    return 0_u64;
  }
  fill(item: 4_u64, window: &s.inner[0_u64]);
  let run = &s.inner.all;
  return run^.len;
}

fn written_before_another() -> result: u64 pure {
  let s = build(n: 2_u64, width: 3_u64);
  if s.inner.len < 2_u64 {
    return 0_u64;
  }
  fill(item: 4_u64, window: &s.inner[0_u64]);
  let run = &s.inner[1_u64];
  return run^.len;
}

fn each_its_own(s: &Segments<u64>) -> result: unit writes(s) {
  let count = s^.len;
  for (i in 0_u64..count) {
    fill(item: i, window: &s^[i]);
  }
  return unit;
}
"#;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// Whether the active permission grants the pair of `function` formed by its
/// call of `call` and the formation written `after` or before it.
fn permitted(function: &str, call: &str, after: bool) -> bool {
    let table = permission_of(format!("{FUNCTIONS}{MAIN}").as_bytes());
    let pairs = &table.named(function).expect("the function's table").pairs;
    let found = pairs
        .iter()
        .filter(|pair| if after { &pair.first } else { &pair.second }.callee_name == call)
        .collect::<Vec<_>>();
    let [pair] = found.as_slice() else {
        panic!("{function} has one such pair: {pairs:?}");
    };
    pair.verdict.is_granted()
}

#[test]
fn a_segment_reference_is_ordered_with_what_replaces_the_whole() {
    let granted = [("replaced_before_all", true), ("replaced_after_one", false)]
        .map(|(name, after)| (name, permitted(name, "swap", after)));
    assert_eq!(
        granted,
        [
            ("replaced_before_all", false),
            ("replaced_after_one", false)
        ]
    );
}

#[test]
fn a_segment_reference_is_apart_from_a_write_of_another_segment() {
    let granted = ["written_before_all", "written_before_another"]
        .map(|name| (name, permitted(name, "fill", true)));
    assert_eq!(
        granted,
        [
            ("written_before_all", true),
            ("written_before_another", true)
        ]
    );
}
