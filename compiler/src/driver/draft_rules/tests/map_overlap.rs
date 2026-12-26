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
/// call that writes them, before it or after it. A reference formed first
/// depends on the set or the bytes too. Apart from that reference the two calls
/// are alone in their function, since statements that prepare them may run at
/// the same time.
#[test]
fn a_call_that_writes_a_key_never_runs_beside_the_entries_it_selects() {
    let source = READS.replace("OWNED", "  set state^.total = 1_u64;\n").replace("HELD", "    set s^.total = 1_u64;\n");
    let found = [
        ("writes(keys)", "add_name(keys: keys, key: &names[0_u64..1_u64]);\n  let seen = tally(entries: &state^.left[keys^]);"),
        ("reads(keys), writes(other)", "add_name(keys: other, key: &names[0_u64..1_u64]);\n  let seen = tally(entries: &state^.left[keys^]);"),
        ("writes(name)", "stamp(name: name);\n  let seen = weigh(slot: &state^.left[&name^[0_u64..1_u64]]);"),
        ("reads(name), writes(spare)", "stamp(name: spare);\n  let seen = weigh(slot: &state^.left[&name^[0_u64..1_u64]]);"),
        ("writes(keys)", "let entries = &state^.left[keys^];\n  let seen = tally(entries: entries);\n  add_name(keys: keys, key: &names[0_u64..1_u64]);"),
        ("reads(keys), writes(other)", "let entries = &state^.left[keys^];\n  let seen = tally(entries: entries);\n  add_name(keys: other, key: &names[0_u64..1_u64]);"),
    ]
    .map(|(row, body)| {
        let calls = format!(
            "fn add_name(keys: &KeySet, key: &[u8]) -> result: unit reads(key), writes(keys) {{\n  key_set_insert(keys: keys, key: key);\n  return unit;\n}}\n\nfn stamp(name: &Array<u8, 2>) -> result: unit writes(name) {{\n  set name^[0_u64] = 98_u8;\n  return unit;\n}}\n\nfn two_calls(state: &State, keys: &KeySet, other: &KeySet, name: &Array<u8, 2>, spare: &Array<u8, 2>) -> seen: u64 reads(state), {row} {{\n  {body}\n  return seen;\n}}\n\nfn owned("
        );
        let found = handing_out(&source.replace("fn owned(", &calls));
        println!("{body}: {found:?}");
        found.iter().any(|(name, _)| name.starts_with("wf_two_calls"))
    });
    assert_eq!(found, [false, true, false, true, false, true]);
}

/// [SHARE-3] `map_clears_together.wf` is about clears at the same time only
/// while the lowering hands one of them out.
#[test]
fn the_clears_of_two_maps_are_handed_out() {
    let found = handing_out(include_str!("../../../../../tests/programs/next/map_clears_together.wf"));
    assert!(found.iter().any(|(name, _)| name.starts_with("wf_clear_both")), "{found:?}");
}

/// Loops over the entries of one map, which both rule sets accept.
const LOOPS: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

fn fill(slot: &Option<u64>) -> result: unit writes(slot) {
  set slot^ = Some<u64>(value: 1_u64);
  return unit;
}

fn formed_each_round(map: &ConcurrentHashMap<u64>, keys: &KeySet) -> result: unit reads(keys), writes(map) {
  for (i in 0_u64..keys^.len) {
    let entries = &map^[keys^];
    set entries^[i] = Some<u64>(value: i);
  }
  return unit;
}

fn formed_before(map: &ConcurrentHashMap<u64>, keys: &KeySet) -> result: unit reads(keys), writes(map) {
  let entries = &map^[keys^];
  for (i in 0_u64..keys^.len) {
    set entries^[i] = Some<u64>(value: i);
  }
  return unit;
}

fn read_each_round(map: &ConcurrentHashMap<u64>, keys: &KeySet) -> sum: u64 reads(map), reads(keys) {
  let sum = 0_u64;
  for (i in 0_u64..1000_u64) {
    let entries = &map^[keys^];
    let v = 0_u64;
    if i < entries^.len {
      match entries^[i] {
        Some(value: seen) => {
          set v = seen^;
        }
        None() => {
        }
      }
    }
    set sum = sum +wrap v;
  }
  return sum;
}
OTHERS
fn main() -> status: std::process::ExitStatus pure waits {
  let keys = key_set_new(capacity: 1_u64);
  key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
STORE  held_whole(store: &store, keys: &keys);
  let sum = 0_u64;
  atomic t = &store {
    formed_each_round(map: t, keys: &keys);
    formed_before(map: t, keys: &keys);
    set sum = read_each_round(map: t, keys: &keys);
  }
  return std::process::exit_status(code: 0_u8);
}
";

/// A loop in a statement that holds the map whole.
const HELD: &str = "
fn held_whole(store: &Shared<ConcurrentHashMap<u64>>, keys: &KeySet) -> result: unit reads(store), reads(keys) waits {
  atomic t = &store^ {
    for (i in 0_u64..keys^.len) {
      let entries = &t^[keys^];
      set entries^[i] = Some<u64>(value: i);
    }
  }
  return unit;
}
";

/// Loops only the draft can write: over a local map, and over maps that are
/// elements of a range, where each round has a map of its own.
const OWNED: &str = "
fn local(keys: &KeySet) -> count: u64 reads(keys) {
  let map = map_new::<u64>(capacity: 1_u64);
  for (i in 0_u64..keys^.len) {
    let entries = &map[keys^];
    set entries^[i] = Some<u64>(value: i);
  }
  return map_count::<u64>(map: &map);
}

fn own_maps(maps: &[ConcurrentHashMap<u64>], key: &[u8]) -> result: unit reads(key), writes(maps) {
  for (i in 0_u64..maps^.len) {
    fill(slot: &maps^[i][key]);
  }
  return unit;
}
";

/// The functions of [`LOOPS`] whose loop the parallel lowering under `rules`
/// splits between workers.
fn splitting(source: &str, rules: RuleSet) -> Vec<String> {
    let inputs = [SourceInput::new("loops.wf", source.as_bytes())];
    let module = compile_with_overlap_under(&inputs, CompilerLimits::default(), OverlapLowering::On, rules)
        .unwrap_or_else(|failure| panic!("the program compiles: {failure}"))
        .into_string();
    let mut names = module
        .split("\ndefine ")
        .filter(|definition| definition.contains("call i64 @wf__par_split_budget("))
        .filter_map(|definition| Some(definition.split_once("@wf_")?.1.split_once('(')?.0.to_owned()))
        .collect::<Vec<_>>();
    names.sort();
    names
}

/// Each iteration adds to one cell of `hist` through two calls: the new
/// permission reads in the callees' bodies that the updates accumulate
/// [PAR-4], and the active one permits no such loop.
const ADDS_THROUGH_CALLS: &str = "fn bump(cell: &u64, by: u64) -> result: unit writes(cell) {
  set cell^ = cell^ +wrap by;
  return unit;
}

fn step(cell: &u64, by: u64) -> result: unit writes(cell) {
  bump(cell: cell, by: by);
  return unit;
}

fn count(a: &[u64]) -> result: u64 reads(a) {
  let hist = array_filled::<u64, 8>(value: 0_u64);
  for (k in 0_u64..a^.len) {
    let x = a^[k];
    if x < 8_u64 {
      step(cell: &hist[x], by: k);
    }
  }
  return hist[0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  let numbers = array_filled::<u64, 64>(value: 3_u64);
  let first = count(a: &numbers[0_u64..64_u64]);
  if first != 0_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
";

/// [PAR-2, PAR-4] a build under the draft's rules is lowered by the new
/// checker's permissions and one under the active rules by the active
/// checker's: they split different loops of one program.
#[test]
fn each_rule_set_lowers_by_its_own_permissions() {
    assert_eq!(splitting(ADDS_THROUGH_CALLS, RuleSet::Draft), ["count"]);
    assert_eq!(splitting(ADDS_THROUGH_CALLS, RuleSet::Active), Vec::<String>::new());
}

/// [PAR-2] the runtime makes a map's entries with no lock, and under a whole
/// hold notes them in the statement's own record, so the iterations of a loop
/// may do it at the same time only in maps of their own. A loop whose
/// reference is formed before it, and one that only reads, are still split.
#[test]
fn a_loop_that_selects_entries_of_a_held_map_to_write_is_not_split() {
    let active = LOOPS
        .replace("OTHERS", HELD)
        .replace("STORE", "  let store = shared_map_new::<u64>(capacity: 1_u64);\n");
    assert_eq!(splitting(&active, RuleSet::Active), ["formed_before", "read_each_round"]);
}

/// [PAR-2] the same where maps are ordinary values, owned, held or elements.
#[test]
fn a_loop_that_selects_entries_to_write_is_split_only_over_maps_of_its_iterations() {
    let draft = LOOPS
        .replace("OTHERS", &format!("{HELD}{OWNED}"))
        .replace(
            "STORE",
            "  let map = map_new::<u64>(capacity: 1_u64);\n  let store = shared_new::<ConcurrentHashMap<u64>>(value: move map);\n",
        );
    assert_eq!(splitting(&draft, RuleSet::Draft), ["formed_before", "own_maps", "read_each_round"]);
}

/// [PAR-1] a named reference that may make an entry never stands beside a
/// handed-out call that reads the whole map through a reference parameter,
/// which forms no reference of its own.
#[test]
fn a_reference_formed_beside_a_call_that_reads_the_whole_map_ends_the_group() {
    let source = READS.replace("OWNED", "  set state^.total = 1_u64;\n").replace("HELD", "    set s^.total = 1_u64;\n");
    let found = [
        ("reads(map)", "let made = 0_u64;"),
        ("writes(map)", "let made = &map^[b];"),
    ]
    .map(|(row, between)| {
        let after = if row == "writes(map)" { "  set made^ = Some<u64>(value: one);\n" } else { "" };
        let calls = format!(
            "fn size(map: &ConcurrentHashMap<u64>) -> count: u64 reads(map) {{\n  return map_count::<u64>(map: map);\n}}\n\nfn two_sizes(map: &ConcurrentHashMap<u64>) -> sum: u64 {row} {{\n  let b = &names[1_u64..2_u64];\n  let one = size(map: map);\n  {between}\n  let two = size(map: map);\n{after}  return one +wrap two;\n}}\n\nfn owned("
        );
        let found = handing_out(&source.replace("fn owned(", &calls));
        println!("{between}: {found:?}");
        found.iter().any(|(name, _)| name.starts_with("wf_two_sizes"))
    });
    assert_eq!(found, [true, false]);
}

/// Loops that select the entry to write by a key each round forms, or in one
/// fixed element of a range.
const KEYED: &str = "
fn passed(map: &ConcurrentHashMap<u64>) -> result: unit writes(map) {
  for (i in 0_u64..2_u64) {
    let end = i + 1_u64;
    fill(slot: &map^[&names[i..end]]);
  }
  return unit;
}

fn assigned(map: &ConcurrentHashMap<u64>) -> result: unit writes(map) {
  for (i in 0_u64..2_u64) {
    let end = i + 1_u64;
    set map^[&names[i..end]] = Some<u64>(value: i);
  }
  return unit;
}

fn one_element(maps: &[ConcurrentHashMap<u64>]) -> result: unit writes(maps) contract {
  requires 0_u64 < maps^.len;
} {
  for (i in 0_u64..2_u64) {
    let end = i + 1_u64;
    fill(slot: &maps^[0_u64][&names[i..end]]);
  }
  return unit;
}
";

/// [PAR-2] distinct offsets of the key bytes are no proof of distinct keys,
/// and an entry made for either changes the one map.
#[test]
fn a_loop_that_writes_one_map_by_a_key_of_each_round_is_not_split() {
    let draft = LOOPS.replace("OTHERS", &format!("{HELD}{KEYED}")).replace(
        "STORE",
        "  let map = map_new::<u64>(capacity: 1_u64);\n  let store = shared_new::<ConcurrentHashMap<u64>>(value: move map);\n",
    );
    assert_eq!(splitting(&draft, RuleSet::Draft), ["formed_before", "read_each_round"]);
}

/// [PAR-2] `map_split_reads_held.wf` is about loops in parts only while the
/// lowering splits both.
#[test]
fn the_reading_loops_of_a_statement_are_split() {
    let source = include_str!("../../../../../tests/programs/next/map_split_reads_held.wf");
    assert_eq!(splitting(source, RuleSet::Draft), ["by_changing_key", "by_one_key"]);
}

/// A statement whose block is one loop that reads parts of a state.
const HELD_READS: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];
STATE
fn worth(slot: &Option<u64>) -> value: u64 reads(slot) {
  match slot^ {
    Some(value: seen) => {
      return seen^;
    }
    None() => {
      return 1_u64;
    }
  }
}

fn absent(slot: &Option<u64>) -> answer: Bool reads(slot) {
  match slot^ {
    Some(value: seen) => {
      return False();
    }
    None() => {
      return True();
    }
  }
}

fn read_in_rounds(PARAMETERS) -> sum: u64 ROW waits {
  let a = &names[0_u64..1_u64];
  let sum = 0_u64;
  atomic TARGETS {
    for (i in 0_u64..1000_u64) {
      let at = i % 2_u64;
      let v = 0_u64;
BODY      set sum = sum +wrap v;
    }
  }
  return sum;
}

fn main() -> status: std::process::ExitStatus pure waits {
MAIN  return std::process::exit_status(code: 0_u8);
}
";

/// A draft program whose statement on one object holds a loop of `body` in
/// parts, after `guard`.
fn draft_reads(guard: &str, body: &str) -> String {
    HELD_READS
        .replace("STATE", "\nstruct State {\n  left: ConcurrentHashMap<u64>;\n  right: ConcurrentHashMap<u64>;\n  numbers: Array<u64, 2>;\n}\n")
        .replace("PARAMETERS", "state: &Shared<State>")
        .replace("ROW", "reads(state)")
        .replace("TARGETS", &format!("s = &state^{guard}"))
        .replace("BODY", body)
        .replace("MAIN", "  let left = map_new::<u64>(capacity: 1_u64);\n  let right = map_new::<u64>(capacity: 1_u64);\n  let numbers = array_filled::<u64, 2>(value: 1_u64);\n  let start = State(left: move left, right: move right, numbers: numbers);\n  let state = shared_new::<State>(value: move start);\n  let sum = read_in_rounds(state: &state);\n")
}

/// The same under the active rules, on `targets` of two shared maps.
fn active_reads(targets: &str, body: &str) -> String {
    HELD_READS
        .replace("STATE", "")
        .replace("PARAMETERS", "left: &Shared<ConcurrentHashMap<u64>>, right: &Shared<ConcurrentHashMap<u64>>")
        .replace("ROW", "reads(left), reads(right)")
        .replace("TARGETS", targets)
        .replace("BODY", body)
        .replace("MAIN", "  let left = shared_map_new::<u64>(capacity: 1_u64);\n  let right = shared_map_new::<u64>(capacity: 1_u64);\n  let sum = read_in_rounds(left: &left, right: &right);\n")
}

/// A round that reads an entry of the one or the other of two maps.
const EITHER: &str = "      if at == 0_u64 {
        set v = worth(slot: &s^.left[a]);
      } else {
        set v = worth(slot: &s^.right[a]);
      }
";

/// The text of `source` with every permitted overlap handed out.
fn overlapped(source: &str, rules: RuleSet) -> String {
    let inputs = [SourceInput::new("held.wf", source.as_bytes())];
    compile_with_overlap_under(&inputs, CompilerLimits::default(), OverlapLowering::On, rules)
        .unwrap_or_else(|failure| panic!("the program compiles: {failure}"))
        .into_string()
}

/// The numbers of locks `read_in_rounds` takes before the call that runs its
/// loop in parts: of maps, where those of a group count once, and of objects.
fn locks_before_the_split(source: &str, rules: RuleSet) -> (usize, usize) {
    let module = overlapped(source, rules);
    let (before, _) = module
        .split("\ndefine ")
        .filter(|definition| definition.contains("@wf_read_in_rounds("))
        .find_map(|definition| definition.split_once("@wf__par_split_read_in_rounds"))
        .expect("the loop is split");
    let calls = |entries: &[&str]| entries.iter().map(|entry| before.matches(&format!("@{entry}(")).count()).sum::<usize>();
    (
        calls(&["wf__table_hold_take", "wf__atomic_group_acquire", "wf__atomic_group_take"]),
        calls(&["wf__shared_acquire", "wf__shared_take"]),
    )
}

/// [SHARE-3, PAR-2] the parts of a split loop run in functions of their own,
/// which take no lock, so the statement holds every part of the state that a
/// round uses before the loop begins, also where no earlier use took it.
#[test]
fn a_statement_holds_what_its_split_loop_reads_before_the_loop() {
    let one = "      set v = worth(slot: &s^.left[a]);\n";
    let numbers = "      set v = s^.numbers[at];\n";
    let both = "      let w = s^.numbers[at];\n      set v = worth(slot: &s^.left[a]);\n      set v = v +wrap w;\n";
    let found = [
        ("one map", locks_before_the_split(&draft_reads("", one), RuleSet::Draft)),
        ("one of two maps", locks_before_the_split(&draft_reads("", EITHER), RuleSet::Draft)),
        ("the rest", locks_before_the_split(&draft_reads("", numbers), RuleSet::Draft)),
        ("a map and the rest", locks_before_the_split(&draft_reads("", both), RuleSet::Draft)),
        (
            "active, one of two maps",
            locks_before_the_split(&active_reads("l = &left^, r = &right^", &EITHER.replace("s^.left", "l^").replace("s^.right", "r^")), RuleSet::Active),
        ),
    ];
    println!("{found:?}");
    // The active rules take two maps that may be one object as one group.
    let least = [(1, 0), (2, 0), (0, 1), (1, 1), (1, 0)];
    let short = found
        .iter()
        .zip(least)
        .filter(|((_, (maps, objects)), (map_locks, object_locks))| maps < map_locks || objects < object_locks)
        .map(|(found, _)| found)
        .collect::<Vec<_>>();
    assert!(short.is_empty(), "a split loop runs without a lock: {short:?} of {found:?}");
}

/// [SHARE-3, PAR-2] the lock report says of what only the rounds of a split
/// loop use that it is first used at the loop, also behind a guard that takes
/// another lock and where the active rules take two maps as one group.
#[test]
fn the_lock_report_names_a_split_loop_as_the_first_use() {
    let reported = |source: &str, rules| {
        let place = source
            .lines()
            .position(|line| line.starts_with("    for (i in"))
            .expect("the statement holds a loop");
        let at = format!("held.wf:{}:5", place + 1);
        overlapped(source, rules)
            .lines()
            .filter_map(|line| line.strip_prefix(crate::LOCK_LEDGER_PREFIX))
            .filter(|line| line.starts_with("LOCK read_in_rounds  "))
            .map(|line| {
                let (_, lock) = line.split_once("targets(").expect("a line names its target");
                let (target, _) = lock.split_once(')').expect("a target ends");
                let when = ["never", "before the guard", "on every path", "on some paths"]
                    .into_iter()
                    .find(|when| lock.contains(when))
                    .expect("a line says when");
                format!("{target} {when}{}", if lock.contains(&at) { ", the loop" } else { "" })
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        reported(&draft_reads("", EITHER), RuleSet::Draft),
        ["s^.left on every path, the loop", "s^.right on every path, the loop"]
    );
    let guarded = draft_reads(
        " when absent(slot: &s^.left[a])",
        "      set v = worth(slot: &s^.right[a]);\n",
    );
    assert_eq!(
        reported(&guarded, RuleSet::Draft),
        ["s^.left before the guard", "s^.right on every path, the loop"]
    );
    let (maps, _) = locks_before_the_split(&guarded, RuleSet::Draft);
    assert_eq!(maps, 2, "the guard's map and the loop's");
    let maps = active_reads(
        "l = &left^, r = &right^",
        &EITHER.replace("s^.left", "l^").replace("s^.right", "r^"),
    );
    assert_eq!(reported(&maps, RuleSet::Active), ["l, r on every path, the loop"]);
}

/// [PAR-2] `map_split_writes_held.wf` is about loops in parts only while the
/// lowering splits those that write and the one that reads.
#[test]
fn the_loops_in_a_branch_of_a_statement_are_split() {
    let source = include_str!("../../../../../tests/programs/next/map_split_writes_held.wf");
    let found = splitting(source, RuleSet::Draft);
    for name in ["uneven", "write_entries", "write_numbers"] {
        assert!(found.iter().any(|split| split == name), "{name} of {found:?}");
    }
}
