//! [SHARE-2] which targets of an atomic statement the guard and block only
//! read. Such a target is released as unwritten, so a statement that waits for
//! its state is not told to look again; a target classed as only read whose
//! state is written would leave that statement waiting. So each way of
//! writing through the binding is a case.

use crate::SemanticOutcome;

use super::super::model::{CheckedFunction, CheckedStatement};
use super::with_semantics;

/// Whether each target of the atomic statements in a block and the blocks
/// it owns is only read, in source order.
fn atomic_forms(statements: &[CheckedStatement], out: &mut Vec<bool>) {
    for statement in statements {
        match statement {
            CheckedStatement::Atomic { targets, body, .. } => {
                out.extend(targets.iter().map(|target| target.reads));
                atomic_forms(body, out);
            }
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    atomic_forms(&arm.body, out);
                }
            }
            CheckedStatement::Loop { body, .. } | CheckedStatement::CountedRange { body, .. } => {
                atomic_forms(body, out);
            }
            _ => {}
        }
    }
}

/// Whether the one atomic target of each named function is only read.
fn reads_of(source: &str, names: &[&str]) -> Vec<bool> {
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(checked) = outcome else {
            panic!("the program must check: {outcome:?}");
        };
        let functions: &[CheckedFunction] = &checked.data.functions;
        names
            .iter()
            .map(|name| {
                let function = functions
                    .iter()
                    .find(|function| function.name == *name)
                    .unwrap_or_else(|| panic!("{name} is checked"));
                let mut forms = Vec::new();
                atomic_forms(function.body.as_deref().unwrap_or_default(), &mut forms);
                let [reads] = forms.as_slice() else {
                    panic!("{name} has one target: {forms:?}");
                };
                *reads
            })
            .collect()
    })
}

const PRELUDE: &str = r#"const key: Array<u8, 2> =[107_u8, 49_u8];

struct Pair {
  left: u8;
  right: u8;
}

fn bump(value: &u8) -> result: unit writes(value) {
  set value^ = value^ +wrap 1_u8;
  return unit;
}

fn wipe(observed: &Option<u8>) -> result: unit writes(observed) {
  set observed^ = None<u8>();
  return unit;
}

fn peek(value: &u8) -> result: u8 reads(value) {
  return value^;
}

fn bump_box(value: &Box<u64>) -> result: unit writes(value) {
  set value^.inner = value^.inner +wrap 1_u64;
  return unit;
}

fn peek_box(value: &Box<u64>) -> result: u64 reads(value) {
  return value^.inner;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Every way a block writes through its binding makes its target written.
#[test]
fn a_statement_that_writes_through_its_binding_writes_its_target() {
    let source = format!(
        "{PRELUDE}{}",
        r#"
fn replaces(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    set slot^ = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn writes_a_payload(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    match slot^ {
      Some(value: seen) => {
        set seen^ = 2_u8;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn calls_a_payload_writer(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    match slot^ {
      Some(value: seen) => {
        bump(value: seen);
      }
      None() => {
      }
    }
  }
  return unit;
}

fn calls_an_entry_writer(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    wipe(observed: slot);
  }
  return unit;
}

fn writes_on_one_branch(store: &Shared<Option<u8>>, flag: Bool) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    if flag {
      set slot^ = None<u8>();
    }
  }
  return unit;
}

fn writes_in_a_loop(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    for (i in 0_u64..3_u64) {
      match slot^ {
        Some(value: seen) => {
          set seen^ = seen^ +wrap 1_u8;
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn writes_a_field(store: &Shared<Option<Pair>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    match slot^ {
      Some(value: pair) => {
        set pair^.right = 3_u8;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_through_a_copy(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    let same = slot;
    set same^ = Some<u8>(value: 1_u8);
  }
  return unit;
}

fn writes_through_a_copied_payload(store: &Shared<Option<u8>>) -> result: unit reads(store) waits {
  atomic slot = &store^ {
    match slot^ {
      Some(value: seen) => {
        let same = seen;
        set same^ = 2_u8;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_a_matched_element(store: &Shared<Array<Option<Box<u64>>, 2>>) -> result: unit reads(store) waits {
  atomic entries = &store^ {
    match entries^[0_u64] {
      Some(value: kept) => {
        set kept^.inner = 2_u64;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn calls_a_writer_on_a_matched_element(store: &Shared<Array<Option<Box<u64>>, 2>>) -> result: unit reads(store) waits {
  atomic entries = &store^ {
    match entries^[0_u64] {
      Some(value: kept) => {
        bump_box(value: kept);
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_a_matched_map_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        set kept^.inner = 2_u64;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn calls_a_writer_on_a_matched_map_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        bump_box(value: kept);
      }
      None() => {
      }
    }
  }
  return unit;
}
"#
    );
    let names = [
        "replaces",
        "writes_a_payload",
        "calls_a_payload_writer",
        "calls_an_entry_writer",
        "writes_on_one_branch",
        "writes_in_a_loop",
        "writes_a_field",
        "writes_through_a_copy",
        "writes_through_a_copied_payload",
        // [OWN-13] a match through `^` on a non-copy element binds the
        // payload as a reference into the state, so a write through it
        // writes the state.
        "writes_a_matched_element",
        "calls_a_writer_on_a_matched_element",
        "writes_a_matched_map_entry",
        "calls_a_writer_on_a_matched_map_entry",
    ];
    let readers: Vec<_> = names
        .iter()
        .zip(reads_of(&source, &names))
        .filter_map(|(name, reads)| reads.then_some(*name))
        .collect();
    assert!(
        readers.is_empty(),
        "these write their state: {readers:?}"
    );
}

/// A block that writes only places outside the state only reads it.
#[test]
fn a_statement_that_writes_only_other_places_reads_its_target() {
    let source = format!(
        "{PRELUDE}{}",
        r#"
fn copies_out(store: &Shared<Option<u8>>, out: &u8) -> result: unit reads(store), writes(out) waits {
  atomic slot = &store^ {
    match slot^ {
      Some(value: seen) => {
        set out^ = seen^;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn calls_a_reader(store: &Shared<Option<u8>>) -> result: u8 reads(store) waits {
  let total = 0_u8;
  atomic slot = &store^ {
    match slot^ {
      Some(value: seen) => {
        set total = peek(value: seen);
      }
      None() => {
      }
    }
  }
  return total;
}

fn reads_a_field(store: &Shared<Option<Pair>>) -> result: u8 reads(store) waits {
  let right = 0_u8;
  atomic slot = &store^ {
    match slot^ {
      Some(value: pair) => {
        set right = pair^.right;
      }
      None() => {
      }
    }
  }
  return right;
}

fn reads_a_matched_element(store: &Shared<Array<Option<Box<u64>>, 2>>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic entries = &store^ {
    match entries^[0_u64] {
      Some(value: kept) => {
        set seen = kept^.inner;
      }
      None() => {
      }
    }
  }
  return seen;
}

fn calls_a_reader_on_a_matched_element(store: &Shared<Array<Option<Box<u64>>, 2>>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  atomic entries = &store^ {
    match entries^[0_u64] {
      Some(value: kept) => {
        set seen = peek_box(value: kept);
      }
      None() => {
      }
    }
  }
  return seen;
}

fn reads_a_matched_map_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        set seen = kept^.inner;
      }
      None() => {
      }
    }
  }
  return seen;
}

fn calls_a_reader_on_a_matched_map_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: u64 reads(store) waits {
  let seen = 0_u64;
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        set seen = peek_box(value: kept);
      }
      None() => {
      }
    }
  }
  return seen;
}
"#
    );
    let names = [
        "copies_out",
        "calls_a_reader",
        "reads_a_field",
        "reads_a_matched_element",
        "calls_a_reader_on_a_matched_element",
        "reads_a_matched_map_entry",
        "calls_a_reader_on_a_matched_map_entry",
    ];
    let writers: Vec<_> = names
        .iter()
        .zip(reads_of(&source, &names))
        .filter_map(|(name, reads)| (!reads).then_some(*name))
        .collect();
    assert!(
        writers.is_empty(),
        "these write nothing of their state: {writers:?}"
    );
}

/// [OWN-13] a payload bound by a match through `^` on a held element names
/// the state's path extended by the payload step, and [REF-1, EFF-5] carry it
/// through a copied reference, a nested match, a loop and an exchange, so
/// each of these writes the state, as `writes_a_payload`
/// does for a payload with no subscript.
#[test]
fn a_statement_that_writes_a_matched_element_by_another_route_writes_its_target() {
    let source = format!(
        "{PRELUDE}{}",
        r#"
enum Parcel {
  Full(owner: Box<u64>);
  Vacant();
}

fn writes_through_a_copy_of_a_matched_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        let same = kept;
        set same^.inner = 2_u64;
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_a_payload_of_a_matched_entry(store: &Shared<ConcurrentHashMap<Parcel>>) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  atomic t = &store^ {
    match t^[observed] {
      Some(value: parcel) => {
        match parcel^ {
          Full(owner: kept) => {
            set kept^.inner = 2_u64;
          }
          Vacant() => {
          }
        }
      }
      None() => {
      }
    }
  }
  return unit;
}

fn writes_matched_elements_in_a_loop(store: &Shared<Array<Option<Box<u64>>, 2>>) -> result: unit reads(store) waits {
  atomic entries = &store^ {
    for (at in 0_u64..entries^.len) {
      match entries^[at] {
        Some(value: kept) => {
          set kept^.inner = 2_u64;
        }
        None() => {
        }
      }
    }
  }
  return unit;
}

fn exchanges_a_matched_map_entry(store: &Shared<ConcurrentHashMap<Box<u64>>>) -> result: unit reads(store) waits {
  let observed = &key[0_u64..2_u64];
  let fresh = box_new::<u64>(value: 9_u64);
  atomic t = &store^ {
    match t^[observed] {
      Some(value: kept) => {
        swap(first: kept, second: &fresh);
      }
      None() => {
      }
    }
  }
  return unit;
}
"#
    );
    let names = [
        "writes_through_a_copy_of_a_matched_entry",
        "writes_a_payload_of_a_matched_entry",
        "writes_matched_elements_in_a_loop",
        "exchanges_a_matched_map_entry",
    ];
    let readers: Vec<_> = names
        .iter()
        .zip(reads_of(&source, &names))
        .filter_map(|(name, reads)| reads.then_some(*name))
        .collect();
    assert!(
        readers.is_empty(),
        "these write their state: {readers:?}"
    );
}

