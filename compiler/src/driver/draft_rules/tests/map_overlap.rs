//! [PAR-1, SHARE-1] a map that is a value gives no permission to run two
//! writes of it at the same time: the runtime's write path for a map no
//! other context reaches takes no lock.

use super::super::compile_with_overlap_under;
use crate::{CompilerLimits, OverlapLowering, RuleSet, SourceInput};

const SOURCE: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

struct Pair {
  left: ConcurrentHashMap<u64>;
  right: ConcurrentHashMap<u64>;
}

fn put(map: &ConcurrentHashMap<u64>, key: &[u8]) -> result: unit reads(key), writes(map) {
  set map^[key] = Some<u64>(value: 1_u64);
  return unit;
}

fn fill(slot: &Option<u64>) -> result: unit writes(slot) {
  set slot^ = Some<u64>(value: 1_u64);
  return unit;
}

fn run(pair: &Pair) -> result: unit writes(pair) {
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
CALLS  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let left = map_new::<u64>(capacity: 1_u64);
  let right = map_new::<u64>(capacity: 1_u64);
  let pair = Pair(left: move left, right: move right);
  run(pair: &pair);
  return std::process::exit_status(code: 0_u8);
}
";

/// Whether the parallel lowering of `run`, whose body is `calls`, offers one
/// of them to another worker. `main` may offer a call of its own.
fn overlaps(calls: &str) -> bool {
    let source = SOURCE.replace("CALLS", calls);
    let inputs = [SourceInput::new("draft.wf", source.as_bytes())];
    let module = compile_with_overlap_under(
        &inputs,
        CompilerLimits::default(),
        OverlapLowering::On,
        RuleSet::Draft,
    )
    .unwrap_or_else(|failure| panic!("the draft's rules compile the program: {failure}"))
    .into_string();
    let offering = module
        .split("\ndefine ")
        .filter(|definition| definition.contains("call ptr @wf__par_acquire_lane("))
        .filter_map(|definition| definition.split_once('@')?.1.split_once('('))
        .map(|(name, _)| name)
        .collect::<Vec<_>>();
    println!("{calls}offered in {offering:?}");
    offering.iter().any(|name| name.starts_with("wf_run"))
}

#[test]
fn writes_of_one_map_never_run_at_the_same_time() {
    assert!(
        overlaps("  put(map: &pair^.left, key: a);\n  put(map: &pair^.right, key: b);\n"),
        "writes of two maps may"
    );
    assert!(
        !overlaps("  put(map: &pair^.left, key: a);\n  put(map: &pair^.left, key: b);\n"),
        "two calls that write one map"
    );
    assert!(
        !overlaps("  fill(slot: &pair^.left[a]);\n  fill(slot: &pair^.left[b]);\n"),
        "two calls that write entries of one map"
    );
}

const READS: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

struct State {
  left: ConcurrentHashMap<u64>;
  total: u64;
}

fn weigh(slot: &Option<u64>) -> value: u64 reads(slot) {
  match slot^ {
    Some(value: seen) => {
      return seen^;
    }
    None() => {
      return 1_u64;
    }
  }
}

fn tally(entries: &Entries<u64>) -> count: u64 reads(entries) {
  return entries^.len;
}

fn owned(state: &State) -> result: unit writes(state) {
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
OWNED  return unit;
}

fn held_whole(state: &Shared<State>) -> result: unit reads(state) waits {
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
  atomic s = &state^ when s^.total == 1_u64 {
HELD  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let left = map_new::<u64>(capacity: 1_u64);
  let start = State(left: move left, total: 0_u64);
  owned(state: &start);
  let state = shared_new::<State>(value: move start);
  held_whole(state: &state);
  return std::process::exit_status(code: 0_u8);
}
";

/// The functions of a parallel lowering of `source` that hand out a call, each
/// with whether it also selects an entry by the runtime's write path.
fn handing_out(source: &str) -> Vec<(String, bool)> {
    let inputs = [SourceInput::new("draft.wf", source.as_bytes())];
    let module = compile_with_overlap_under(
        &inputs,
        CompilerLimits::default(),
        OverlapLowering::On,
        RuleSet::Draft,
    )
    .unwrap_or_else(|failure| panic!("the draft's rules compile the program: {failure}"))
    .into_string();
    module
        .split("\ndefine ")
        .filter(|definition| definition.contains("call ptr @wf__par_acquire_lane("))
        .filter_map(|definition| {
            let name = definition.split_once('@')?.1.split_once('(')?.0;
            let writes = definition.contains("@wf__map_own_entry(") || definition.contains("@wf__map_own_entries(");
            Some((name.to_owned(), writes))
        })
        .collect()
}

/// [PAR-1] calls that only read a map may run at the same time. The runtime's
/// write path makes an absent entry and may remove another or move the index,
/// with no lock, so a reference formed beside such a call must not use it.
#[test]
fn overlapped_reads_of_an_owned_map_write_nothing_of_it() {
    let two_entries = "  let one = weigh(slot: &state^.left[a]);\n  let two = weigh(slot: &state^.left[b]);\n  set state^.total = one +wrap two;\n";
    let count_beside = "  let one = map_count::<u64>(map: &state^.left);\n  let two = weigh(slot: &state^.left[b]);\n  set state^.total = one +wrap two;\n";
    let named = "  let first = &state^.left[a];\n  let one = weigh(slot: first);\n  let second = &state^.left[b];\n  let two = weigh(slot: second);\n  set state^.total = one +wrap two;\n";
    let between = "  let one = weigh(slot: &state^.left[a]);\n  let named = &state^.left[b];\n  let two = weigh(slot: &state^.left[a]);\n  set named^ = Some<u64>(value: one);\n  set state^.total = two;\n";
    let key_set = "  let keys = key_set_new(capacity: 1_u64);\n  key_set_insert(keys: &keys, key: a);\n  let one = tally(entries: &state^.left[keys]);\n  let two = tally(entries: &state^.left[keys]);\n  set state^.total = one +wrap two;\n";
    let plain = "    set s^.total = 1_u64;\n";
    let mut wrong = Vec::new();
    for (kind, calls) in [
        ("two entries", two_entries),
        ("a count beside an entry", count_beside),
        ("named references", named),
        ("a named reference between two calls", between),
        ("entries of a key set", key_set),
    ] {
        let found = handing_out(&READS.replace("OWNED", calls).replace("HELD", plain));
        println!("{kind}: {found:?}");
        if found.iter().any(|(_, writes)| *writes) {
            wrong.push((kind, found));
        }
    }
    // The calls themselves may still run at the same time.
    for calls in [two_entries, count_beside, key_set] {
        let found = handing_out(&READS.replace("OWNED", calls).replace("HELD", plain));
        assert!(found.iter().any(|(name, _)| name.starts_with("wf_owned")), "{calls}: {found:?}");
    }
    assert!(wrong.is_empty(), "an owned map's reads are formed by the write path beside a handed-out call: {wrong:?}");
}

/// [PAR-1, SHARE-3] the same in a statement that holds the map whole and
/// clears it after the calls, which selects no entry. The guard has every part
/// locked before the block: a lock taken between two calls keeps them in order.
#[test]
fn overlapped_reads_of_a_map_held_whole_write_nothing_of_it() {
    let block = "    let one = weigh(slot: &s^.left[a]);\n    let two = weigh(slot: &s^.left[b]);\n    set s^.total = one +wrap two;\n    map_clear::<u64>(map: &s^.left);\n";
    let found = handing_out(&READS.replace("OWNED", "  set state^.total = 1_u64;\n").replace("HELD", block));
    assert!(
        found.iter().any(|(name, _)| name.starts_with("wf_held_whole")),
        "the two reads may run at the same time: {found:?}"
    );
    assert!(found.iter().all(|(_, writes)| !writes), "a held map's reads are formed by the write path beside a handed-out call: {found:?}");
}

/// [PAR-1, OP-4] a call given an entry or the entries of a key set of an
/// ordinary map reads the key's bytes and the set, so it never runs beside a
/// call that writes them.
#[test]
fn a_call_that_writes_a_key_never_runs_beside_the_entries_it_selects() {
    let source = READS
        .replace(
            "fn owned(",
            "fn add_name(keys: &KeySet, key: &[u8]) -> result: unit reads(key), writes(keys) {\n  key_set_insert(keys: keys, key: key);\n  return unit;\n}\n\nfn stamp(name: &Array<u8, 2>) -> result: unit writes(name) {\n  set name^[0_u64] = 98_u8;\n  return unit;\n}\n\nfn owned(",
        )
        .replace("HELD", "    set s^.total = 1_u64;\n");
    let given = "  let keys = key_set_new(capacity: 2_u64);\n  let other = key_set_new(capacity: 2_u64);\n  let name = array_filled::<u8, 2>(value: 97_u8);\n  let spare = array_filled::<u8, 2>(value: 97_u8);\n";
    for (first, second, permitted) in [
        ("add_name(keys: &keys, key: a);", "tally(entries: &state^.left[keys]);", false),
        ("add_name(keys: &other, key: a);", "tally(entries: &state^.left[keys]);", true),
        ("stamp(name: &name);", "weigh(slot: &state^.left[&name[0_u64..1_u64]]);", false),
        ("stamp(name: &spare);", "weigh(slot: &state^.left[&name[0_u64..1_u64]]);", true),
    ] {
        let calls = format!("{given}  {first}\n  let seen = {second}\n  set state^.total = seen;\n");
        let found = handing_out(&source.replace("OWNED", &calls));
        assert_eq!(
            found.iter().any(|(name, _)| name.starts_with("wf_owned")),
            permitted,
            "{first} beside {second}: {found:?}"
        );
    }
}

/// [SHARE-3] `map_clears_together.wf` is about clears at the same time only
/// while the lowering hands one of them out.
#[test]
fn the_clears_of_two_maps_are_handed_out() {
    let found = handing_out(include_str!("../../../../../tests/programs/next/map_clears_together.wf"));
    assert!(found.iter().any(|(name, _)| name.starts_with("wf_clear_both")), "{found:?}");
}
