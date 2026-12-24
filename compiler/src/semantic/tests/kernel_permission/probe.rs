//! Temporary (#1945): prints what the permission says of the programs the
//! item names.

use super::super::apart_alone::{CONSTRUCTED_AFTER, NESTED_PAIR};
use super::{MAIN, judged, lines};

const SETTLED: &str = "fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  loop @spin {
    if value < 4_u64 {
      return value;
    }
  }
}

fn large(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures 4_u64 <= result;
} {
  loop @spin {
    if 4_u64 <= value {
      return value;
    }
  }
}

";

/// The bound of the join inside the second statement comes from the first.
const BOUND: &str = "fn bounded(value: u64, flag: Bool, other: Bool, cells: &[u64]) -> result: u64 writes(cells) contract {
  requires cells^.len == 4_u64;
} {
  let one = settled(value: value);
  if flag {
    let at = 0_u64;
    if other {
      set at = value;
    }
    set cells^[at] = 1_u64;
  }
  return one;
}
";

/// The join inside the second statement leaves an arm out by the first's.
const LEFT_OUT: &str = "fn left_out(value: u64, flag: Bool, other: Bool, cells: &[u64]) -> result: u64 writes(cells) contract {
  requires cells^.len == 4_u64;
} {
  let one = settled(value: value);
  if flag {
    let at = 0_u64;
    if other {
      let two = large(value: value);
      set at = two;
    }
    set cells^[at] = 1_u64;
  }
  return one;
}
";

const GUARDED: &str = "fn guarded(count: u64, order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {
  requires count <= order^.len;
  requires count <= out^.len;
} {
  for (k in 0_u64..count) {
    let at = order^[k];
    if at == k {
      set out^[at] = k;
    }
  }
  return unit;
}
";

fn show(title: &str, source: &str) {
    let (outcome, groups) = judged(source);
    let shown = outcome.chars().take(700).collect::<String>().replace('\n', " ");
    eprintln!("SHOW ==== {title}: {shown}");
    for group in groups {
        let Some(old) = &group.old else { continue };
        for record in &group.functions {
            let report = match &record.permissions {
                Ok(permissions) => lines(permissions, |node| record.spell(node)).join("\nSHOW   new "),
                Err(failure) => failure.0.clone(),
            };
            eprintln!("SHOW {title} {}\nSHOW   new {report}", record.function);
            for verdict in old.iter().filter(|verdict| verdict.key.function == record.function) {
                eprintln!("SHOW   old {title} {} {} {}", verdict.key.role, verdict.key.node, verdict.granted);
            }
        }
    }
}

#[test]
fn probe_1945() {
    show("CONSTRUCTED_AFTER", &format!("{CONSTRUCTED_AFTER}{MAIN}"));
    show("NESTED_PAIR", &format!("{NESTED_PAIR}{MAIN}"));
    show("BOUND", &format!("{SETTLED}{BOUND}{MAIN}"));
    show("LEFT_OUT", &format!("{SETTLED}{LEFT_OUT}{MAIN}"));
    show("GUARDED", &format!("{GUARDED}{MAIN}"));
    for case in [
        "prf1-pos-binder-multiplicity",
        "share-pos-map-entries-through-a-set-reference",
        "share-pos-map-key-set-counts",
        "share-pos-map-key-set-entries",
        "share-pos-map-whole-target-entries-over-set",
        "type9-pos-segments-fill-and-join",
        "par2-pos-paged-element-subtree",
        "par2-pos-paged-page-subscript",
        "par2-pos-paged-run-partitions",
    ] {
        let path = format!("{}/../tests/conformance/cases/{case}.wf", env!("CARGO_MANIFEST_DIR"));
        show(case, &std::fs::read_to_string(path).expect("the case reads"));
    }
}
