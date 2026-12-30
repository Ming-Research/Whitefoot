//! [REL-3, REF-1] a measure of an element whose captured index no longer
//! has a source spelling, so the rejection describes it in words. Keep these
//! programs while their repairs are printed.

use super::RepairPair;

pub(super) const CAPTURED_INDICES: &[RepairPair] = &[
    RepairPair {
        // [EFF-5] a reference argument was formed through the field place `p.k`, which is rewritten before the call, so the place the rejection names holds a superseded place and the description names it.
        name: "call-separation-after-index-place-write.wf",
        rejected: br#"struct Cursor {
  k: u64;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let observed = source^;
  set destination^ = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, p: Cursor, b: u64) -> result: unit writes(values) contract {
  requires p.k < 4_u64;
  requires b < 4_u64;
} {
  let src = &values^[p.k];
  set p.k = 1_u64;
  copy_across(source: src, destination: &values^[b]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  let cursor = Cursor(k: 1_u64);
  shift(values: &values, p: cursor, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#,
        rule: "EFF-5",
        sentences: &[
            "]: UndischargedCallSeparation\n",
            "\n  mechanical_fix: when the two positions can differ here, prove them distinct before this call; otherwise pass places this call proves do not overlap\n",
        ],
        repaired: &[br#"struct Cursor {
  k: u64;
}

fn copy_across(source: &u8, destination: &u8) -> result: unit reads(source), writes(destination) {
  let observed = source^;
  set destination^ = observed;
  return unit;
}

fn shift(values: &Array<u8, 4>, p: Cursor, b: u64) -> result: unit writes(values) contract {
  requires p.k < 4_u64;
  requires b < 4_u64;
} {
  let k0 = p.k;
  let src = &values^[k0];
  set p.k = 1_u64;
  if k0 < b {
    copy_across(source: src, destination: &values^[b]);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let values = array_filled::<u8, 4>(value: 1_u8);
  let cursor = Cursor(k: 1_u64);
  shift(values: &values, p: cursor, b: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#],
    },
];
