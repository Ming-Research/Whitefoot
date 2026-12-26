//! [SHARE-2] How a statement takes a type group, several cancellation states
//! (compiler/waiting-contexts/state-locks): its first group holds
//! nothing before it, so it waits as a first object's acquire does and a
//! guard's reservation can refuse it; a later group is taken by a holder of
//! an earlier object, which a reservation admits. The record's write flags
//! are checked where the emitter stores them (backend/tests/wake.rs).

use super::*;
use crate::{IrRecord, IrRecordKind};

/// The distinct group takes in `main`, each site a statement's acquisition
/// path reaches once: whether it may park, and its target count.
fn group_takes(program: &IrProgram) -> Vec<(bool, u32)> {
    fn count(record: IrRecord) -> u32 {
        match record.kind() {
            IrRecordKind::AtomicGroup { count } => count,
            other => panic!("a group take names a group record: {other:?}"),
        }
    }
    let mut takes = function(program, "main")
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                operation: IrOperation::AtomicGroupAcquire { record },
                ..
            } => Some((true, count(*record))),
            IrInstruction::Define {
                operation: IrOperation::AtomicGroupTake { record },
                ..
            } => Some((false, count(*record))),
            _ => None,
        })
        .collect::<Vec<_>>();
    takes.sort_unstable_by_key(|take| (take.1, take.0));
    takes.dedup();
    takes
}

/// A statement over two cancellation states and, when `beside`, an object of
/// type `u64`, which comes before them in the type order.
fn grouped(beside: bool) -> String {
    let (target, block) = if beside {
        ("work = &counter, ", "\n      set work^ = 1_u64;")
    } else {
        ("", "\n      set seen = 1_u8;")
    };
    format!(
        r#"fn main() -> status: std::process::ExitStatus pure waits {{
  let first_source = std::time::cancel_source();
  let first_watch = std::time::cancel_watch(source: &first_source);
  let first = std::time::cancel_state(watch: &first_watch);
  let second_source = std::time::cancel_source();
  let second_watch = std::time::cancel_watch(source: &second_source);
  let second = std::time::cancel_state(watch: &second_watch);
  let counter = shared_new::<u64>(value: 0_u64);
  let seen = 0_u8;
  atomic {target}p = &first, q = &second {{
    let both = band(p^.fired, q^.fired);
    if both {{{block}
    }}
  }}
  return std::process::exit_status(code: seen);
}}
"#
    )
}

#[test]
fn the_first_group_is_acquired_and_a_later_group_taken() {
    with_ir(grouped(false).as_bytes(), |program| {
        assert_eq!(group_takes(program), [(true, 2)]);
    });
    with_ir(grouped(true).as_bytes(), |program| {
        assert_eq!(group_takes(program), [(false, 2)]);
    });
}

#[test]
fn a_proof_only_object_target_is_acquired_and_released_without_a_write() {
    let source = br#"struct Counter {
  count: u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let initial = Counter(count: 0_u64);
  let counter = shared_new::<Counter>(value: initial);
  atomic cell = &counter {
    invariant nonnegative: 0_u64 <= cell^.count;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let mut acquired = Vec::new();
        let mut released = Vec::new();
        for instruction in function(program, "main")
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
        {
            match instruction {
                IrInstruction::Define {
                    operation: IrOperation::SharedAcquire { object },
                    ..
                } => acquired.push(*object),
                IrInstruction::Define {
                    operation: IrOperation::SharedUnlock { object, wrote },
                    ..
                } => released.push((*object, *wrote)),
                _ => {}
            }
        }
        assert_eq!(acquired.len(), 1, "proof erasure must not erase the take");
        assert_eq!(released, [(acquired[0], false)]);
    });
}

#[test]
fn a_map_only_a_proof_names_is_held_whole_and_released() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  atomic t = &store {
    invariant nonnegative: 0_u64 <= t^[keys].len;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let mut acquired = Vec::new();
        let mut released = Vec::new();
        for instruction in function(program, "main")
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
        {
            match instruction {
                IrInstruction::Define {
                    operation: IrOperation::TableHoldTake { record, .. },
                    ..
                } => acquired.push(*record),
                IrInstruction::Define {
                    operation: IrOperation::TableHoldRelease { record, .. },
                    ..
                } => released.push(*record),
                _ => {}
            }
        }
        assert_eq!(acquired.len(), 1, "proof erasure must not erase the hold");
        assert_eq!(released, acquired);
    });
}
