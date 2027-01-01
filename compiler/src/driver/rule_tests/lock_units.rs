//! [SHARE-3] the locks a statement takes, as its lock ledger reports them: one for each map its
//! state holds at a path of struct fields and one for the rest, in field order, which it reaches;
//! how much of a map each covers, and whether it is only read.

use super::super::compile;
use crate::{CompilerLimits, SourceInput};

const SOURCE: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

struct State {
  left: ConcurrentHashMap<u64>;
  count: u64;
  right: ConcurrentHashMap<u64>;
  shelf: Array<ConcurrentHashMap<u64>, 2>;
INVARIANT}

fn filled(slot: &Option<u64>, count: u64) -> result: Bool reads(slot) repeatable {
  match slot^ {
    Some(value: found) => {
      return found^ == count;
    }
    None() => {
      return False();
    }
  }
}

fn put(slot: &Option<u64>) -> result: unit writes(slot) {
  set slot^ = Some<u64>(value: 3_u64);
  return unit;
}

fn first(key: &[u8]) -> byte: u8 reads(key) {
  let room = key^.len;
  if 0_u64 < room {
    return key^[0_u64];
  }
  return 0_u8;
}

fn lock_run(state: &Shared<State>, a: &[u8], b: &[u8], flag: Bool, meter: &std::process::MemoryMeter) -> seen: u64 reads(state), reads(a), reads(b), writes(meter) waits {
  let seen = std::process::heap_in_use(meter: meter);
  let first_a = first(key: a);
  let first_b = first(key: b);
BEFORE  atomic s = &state^GUARD {
BODY  }
  return seen;
}

fn released(map: &ConcurrentHashMap<u64>, meter: &std::process::MemoryMeter) -> freed: u64 reads(map), writes(meter) {
  return std::process::release_map_reserve::<u64>(map: map, meter: meter);
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: directory, handles: factory, memory_meter: meter, ..) = move inputs;
  let std::fs::Directory(read: directory_read, write: directory_write) = move directory;
  std::fs::close_directory_write(factory: &factory, directory: move directory_write);
  std::fs::close_directory(factory: &factory, directory: move directory_read);
  let left = map_new::<u64>(capacity: 1_u64);
  let right = map_new::<u64>(capacity: 1_u64);
  let slots = slots_new::<ConcurrentHashMap<u64>, 2>();
  let zero = map_new::<u64>(capacity: 1_u64);
  place_back(window: &slots, value: move zero);
  let one = map_new::<u64>(capacity: 1_u64);
  place_back(window: &slots, value: move one);
  let shelf = slots_into_array::<ConcurrentHashMap<u64>, 2>(values: move slots);
  let start = State(left: move left, count: 0_u64, right: move right, shelf: move shelf);
  let state = shared_new::<State>(value: move start);
  let yes = True();
  let a = &names[0_u64..1_u64];
  let b = &names[1_u64..2_u64];
  let seen = lock_run(state: &state, a: a, b: b, flag: yes, meter: &meter);
  return std::process::exit_status(code: 0_u8);
}
";

const WHOLE_LEFT: &str = "s^.left): whole map, written  on every path";
const LEFT_ENTRY: &str = "s^.left): one entry, written  on every path";

struct Statement<'s> {
    invariant: &'s str,
    before: &'s str,
    guard: &'s str,
    body: &'s str,
}

const PLAIN: Statement<'static> = Statement {
    invariant: "",
    before: "",
    guard: "",
    body: "",
};

/// The locks of `statement`: each ledger line's target, what it says of it
/// and when it is taken, without the places in the source.
fn locks(statement: &Statement<'_>) -> Vec<String> {
    module(statement)
        .lines()
        .filter_map(|line| line.strip_prefix(crate::LOCK_LEDGER_PREFIX))
        .filter(|line| line.starts_with("LOCK lock_run  "))
        .map(|line| {
            let (_, lock) = line
                .split_once("targets(")
                .expect("a ledger line names its target");
            let taken = if lock.contains("; taken with ") {
                ", early"
            } else {
                ""
            };
            format!("{}{taken}", lock.split("; ").next().unwrap_or(lock))
        })
        .collect()
}

/// The LLVM text of the program whose `lock_run` holds `statement`.
fn module(statement: &Statement<'_>) -> String {
    let source = SOURCE
        .replace("INVARIANT", statement.invariant)
        .replace("BEFORE", statement.before)
        .replace("GUARD", statement.guard)
        .replace("BODY", statement.body);
    let inputs = [SourceInput::new("probe.wf", source.as_bytes())];
    match compile(&inputs, CompilerLimits::default()) {
        Ok(module) => module.into_string(),
        Err(failure) => panic!("the program compiles: {failure}"),
    }
}

/// The calls in `text` of the runtime entries that take or release an
/// object's own lock, in the order written, without the prefix they share.
/// Each use of the part takes the lock if it is not held yet, so calls of one
/// entry in a row count once.
fn object_lock_calls(text: &str) -> Vec<&str> {
    let mut calls = text
        .lines()
        .filter(|line| line.contains("call "))
        .filter_map(|line| {
            line.split_once("@wf__shared_")?
                .1
                .split_once('(')
                .map(|(name, _)| name)
        })
        .filter(|name| ["take", "acquire", "unlock", "unlock_unwritten"].contains(name))
        .collect::<Vec<_>>();
    calls.dedup();
    calls
}

fn body(body: &str) -> Vec<String> {
    locks(&Statement { body, ..PLAIN })
}

#[test]
fn one_key_declared_outside_takes_its_entry_alone() {
    assert_eq!(
        body("    set s^.left[a] = Some<u64>(value: 1_u64);\n    set s^.left[a] = None<u64>();\n"),
        [LEFT_ENTRY]
    );
    assert_eq!(body("    put(slot: &s^.left[a]);\n"), [LEFT_ENTRY]);
}

#[test]
fn a_use_after_a_branch_takes_the_entry_once() {
    assert_eq!(
        body(
            "    if flag {
      set s^.left[a] = None<u64>();
    }
    set s^.left[a] = Some<u64>(value: 1_u64);
"
        ),
        [LEFT_ENTRY]
    );
}

#[test]
fn a_map_reached_by_two_keys_is_held_whole() {
    assert_eq!(
        body("    set s^.left[a] = None<u64>();\n    set s^.left[b] = None<u64>();\n"),
        [WHOLE_LEFT]
    );
    assert_eq!(
        body("    set seen = map_count::<u64>(map: &s^.left);\n"),
        ["s^.left): whole map, read  on every path"]
    );
}

/// Whether `text` locks one entry of a map by its key. Only `lock_run` of the
/// module has a statement.
fn locks_by_key(text: &str) -> bool {
    text.lines()
        .any(|line| line.contains("call ptr @wf__table_lock_entry("))
}

const REFERENCE: &str = "  let key = &names[0_u64..1_u64];\n";
const BYTES: &str =
    "  let bytes = array_filled::<u8, 1>(value: 97_u8);\n  let key = &bytes[0_u64..1_u64];\n";
const OWNER: &str = "  let bytes = array_filled::<u8, 1>(value: 97_u8);
  let owner = box_new::<Array<u8, 1>>(value: bytes);
  let key = &owner.inner[0_u64..1_u64];
";
const USE: &str = "    set s^.left[key] = None<u64>();\n";

/// Each key here names other bytes, or none, at some point of the statement
/// at which its entry could be locked, on every path or on one. The map is
/// held whole, and no lock reads the key.
#[test]
fn a_key_the_statement_changes_does_not_select_an_entry_alone() {
    let rebind = "set key = &names[1_u64..2_u64];";
    let write = "set bytes[0_u64] = 98_u8;";
    let release = "release::<Box<Array<u8, 1>>>(value: move owner);";
    let hand_over = "let other = move owner;";
    let mut cases = Vec::new();
    for (before, change) in [(REFERENCE, rebind), (BYTES, write)] {
        cases.push((before, format!("{USE}    {change}\n")));
        cases.push((
            before,
            format!("{USE}    if flag {{\n      {change}\n    }}\n"),
        ));
        cases.push((
            before,
            format!("    if flag {{\n      {change}\n    }}\n{USE}"),
        ));
    }
    for change in [release, hand_over] {
        cases.push((OWNER, format!("{USE}    {change}\n")));
        cases.push((
            OWNER,
            format!("{USE}    if flag {{\n      {change}\n      return seen;\n    }}\n"),
        ));
    }
    for (before, body) in &cases {
        let statement = Statement {
            before,
            body,
            ..PLAIN
        };
        assert_eq!(locks(&statement), [WHOLE_LEFT], "{body}");
        assert!(!locks_by_key(&module(&statement)), "{body}");
    }
    // The path that ends the key then takes a later part, and so locks the
    // map after the key has ended.
    for change in [release, hand_over] {
        let body = leaving(change);
        let statement = Statement {
            before: OWNER,
            body: &body,
            ..PLAIN
        };
        assert_eq!(
            locks(&statement),
            [
                "s^.left): whole map, written  on every path, early",
                "s^): State but its maps, written  on some paths"
            ],
            "{body}"
        );
        assert!(!locks_by_key(&module(&statement)), "{body}");
    }
    let inside = format!("  {REFERENCE}{USE}");
    assert_eq!(body(&inside), [WHOLE_LEFT], "a key declared inside");
}

/// A body one path of which does `change`, writes the state apart from its
/// maps and leaves, and the other writes the entry of `key`.
fn leaving(change: &str) -> String {
    format!(
        "    if flag {{\n      {change}\n      set s^.count = 1_u64;\n      return seen;\n    }}\n{USE}"
    )
}

/// The keys of the test above, which these statements leave as they are.
#[test]
fn a_key_the_statement_leaves_unchanged_selects_its_entry_alone() {
    for before in [REFERENCE, BYTES, OWNER] {
        let statement = Statement {
            before,
            body: USE,
            ..PLAIN
        };
        assert_eq!(locks(&statement), [LEFT_ENTRY], "{before}");
        assert!(locks_by_key(&module(&statement)), "{before}");
    }
    let body = leaving("set seen = 1_u64;");
    let statement = Statement {
        before: OWNER,
        body: &body,
        ..PLAIN
    };
    assert_eq!(
        locks(&statement),
        [
            "s^.left): one entry, written  on every path, early",
            "s^): State but its maps, written  on some paths"
        ]
    );
    assert!(locks_by_key(&module(&statement)));
}

#[test]
fn locks_are_taken_in_field_order() {
    assert_eq!(
        body(
            "    set s^.right[b] = None<u64>();\n    set s^.count = 1_u64;\n    set s^.left[a] = None<u64>();\n"
        ),
        [
            "s^.left): one entry, written  on every path, early",
            "s^): State but its maps, written  on every path, early",
            "s^.right): one entry, written  on every path"
        ]
    );
}

#[test]
fn a_map_in_an_array_is_under_the_objects_lock() {
    assert_eq!(
        body("    set s^.shelf[0_u64][a] = None<u64>();\n"),
        ["s^): State but its maps, written  on every path"]
    );
}

#[test]
fn a_part_that_is_only_read_is_taken_to_read() {
    assert_eq!(
        body(
            "    match s^.left[a] {
      Some(value: found) => {
        set seen = found^;
      }
      None() => {
        set seen = 7_u64;
      }
    }
    set s^.count = 1_u64;
"
        ),
        [
            "s^.left): one entry, read  on every path",
            "s^): State but its maps, written  on every path"
        ]
    );
    // A reference that permits writes, by which the block writes nothing.
    assert_eq!(
        body("    let slot = &s^.left[a];\n    let same = filled(slot: slot, count: s^.count);\n"),
        [
            "s^.left): one entry, read  on every path",
            "s^): State but its maps, read  on every path"
        ]
    );
}

#[test]
fn a_write_below_a_payload_adds_no_key() {
    assert_eq!(
        body(
            "    match s^.left[a] {
      Some(value: found) => {
        set found^ = 2_u64;
      }
      None() => {
        set seen = 7_u64;
      }
    }
"
        ),
        ["s^.left): one entry, written in place  on every path"]
    );
}

#[test]
fn a_guard_takes_what_it_reads_first() {
    assert_eq!(
        locks(&Statement {
            guard: " when filled(slot: &s^.left[a], count: s^.count)",
            body: "    set s^.right[b] = None<u64>();\n",
            ..PLAIN
        }),
        [
            "s^.left): one entry, read  before the guard",
            "s^): State but its maps, read  before the guard",
            "s^.right): one entry, written  on every path"
        ]
    );
}

/// [PRE-2] releasing a map's spare storage changes no entry, so the
/// statement that passes the map to the host function needs no lock of it; a
/// function that takes the map is any use of it.
#[test]
fn releasing_the_reserve_of_a_map_takes_no_lock_of_it() {
    let direct =
        "    let freed = std::process::release_map_reserve::<u64>(map: &s^.left, meter: meter);\n";
    assert_eq!(body(direct), [""; 0]);
    assert_eq!(
        body(&format!("{direct}    set s^.right[b] = None<u64>();\n")),
        ["s^.right): one entry, written  on every path"]
    );
    assert_eq!(
        body(&format!("{direct}    set s^.left[a] = None<u64>();\n")),
        [LEFT_ENTRY]
    );
    assert_eq!(
        body("    let freed = released(map: &s^.left, meter: meter);\n"),
        ["s^.left): whole map, read  on every path"]
    );
}

/// The checking of each statement uses a fact about the state that names no
/// part the block reaches, so the statement holds every part.
#[test]
fn a_statement_that_uses_an_invariant_holds_every_part_whole() {
    let every = |timing: &str| {
        [
            format!("s^.left): whole map, written  {timing}, early"),
            "s^): State but its maps, read  before the guard".to_owned(),
            "s^.right): whole map, read  before the guard".to_owned(),
        ]
    };
    assert_eq!(
        locks(&Statement {
            invariant: "  invariant small(state): state.count < 5_u64;\n",
            body: "    set s^.left[a] = None<u64>();\n",
            ..PLAIN
        }),
        every("before the guard"),
        "an invariant of the state's type"
    );
    let write = "    set s^.left[a] = None<u64>();\n";
    for (kind, stated) in [
        (
            "a local invariant",
            "    invariant bounded: 0_u64 <= s^.count;\n",
        ),
        (
            "a local invariant in an arm",
            "    if flag {\n      invariant bounded: 0_u64 <= s^.count;\n    }\n",
        ),
        (
            "a local invariant in a loop's body",
            "    for (at in 0_u64..1_u64) {\n      invariant bounded: 0_u64 <= s^.count;\n    }\n",
        ),
        (
            "a loop's affine invariant",
            "    for (
      at in 0_u64..1_u64,
      invariant bounded: 0_u64 <= s^.count
    ) {
      set seen = 1_u64;
    }
",
        ),
        (
            "a loop's range invariant",
            "    let cells = array_filled::<u64, 1>(value: 0_u64);
    for (
      at in 0_u64..1_u64,
      invariant forall zero(k in 0_u64..at): cells[k] == 0_u64
    ) {
      set cells[at] = 0_u64;
    }
",
        ),
    ] {
        assert_eq!(
            body(&format!("{stated}{write}")),
            every("before the guard"),
            "{kind}"
        );
    }
}

/// A whole value that holds maps reaches each of them and the rest.
#[test]
fn a_reference_to_the_whole_state_holds_every_part_whole() {
    assert_eq!(
        body("    let t = s;\n    set t^.left[a] = None<u64>();\n"),
        [
            "s^.left): whole map, written  on every path",
            "s^): State but its maps, read  on every path",
            "s^.right): whole map, read  on every path"
        ]
    );
}

/// Each lock may suspend the statement, a later one with what it already
/// holds. The object's own lock is released as
/// written only where the statement writes the state apart from its maps, so
/// that a write of an entry wakes no guard of the rest.
#[test]
fn the_objects_lock_is_taken_and_released_by_its_place_and_its_writes() {
    let text = module(&Statement {
        body: "    set seen = map_count::<u64>(map: &s^.left);\n    set s^.count = 1_u64;\n",
        ..PLAIN
    });
    assert_eq!(object_lock_calls(&text), ["take", "unlock"]);
    let text = module(&Statement {
        body: "    set seen = s^.count;\n    set s^.right[b] = None<u64>();\n",
        ..PLAIN
    });
    assert_eq!(object_lock_calls(&text), ["acquire", "unlock_unwritten"]);
}

/// A write below an entry's payload tells the runtime nothing, so the release
/// of a map held whole says whether the statement may have written it, and so
/// does that of an entry held alone. After a false guard it has not.
#[test]
fn a_map_that_may_have_been_written_is_released_as_written() {
    let calls = |guard, body, names: [&str; 2]| {
        let text = module(&Statement {
            guard,
            body,
            ..PLAIN
        });
        let (_, function) = text
            .split_once("@wf_lock_run(")
            .expect("the module defines the function");
        let function = function.split_once("\n}").expect("the function ends").0;
        names.map(|name| function.contains(&format!("call void @{name}(")))
    };
    let releases = |guard, body| {
        calls(
            guard,
            body,
            ["wf__table_hold_release_written", "wf__table_hold_release"],
        )
    };
    let below = "    match &s^.left[a] {
      Some(value: v) => {
        set v^ = v^ +wrap 1_u64;
      }
      None() => {
      }
    }
    match &s^.left[b] {
      Some(value: v) => {
        set v^ = v^ +wrap 1_u64;
      }
      None() => {
      }
    }
";
    assert_eq!(releases("", below), [true, false]);
    assert_eq!(
        releases(" when filled(slot: &s^.left[a], count: 0_u64)", below),
        [true, true]
    );
    assert_eq!(
        releases(
            "",
            "    let counted = map_count::<u64>(map: &s^.left);\n    set seen = counted;\n"
        ),
        [false, true]
    );
    let unlocks = |body| {
        calls(
            " when filled(slot: &s^.left[a], count: 0_u64)",
            body,
            ["wf__table_unlock_entry", "wf__table_unlock_entry_unwritten"],
        )
    };
    assert_eq!(unlocks("    put(slot: &s^.left[a]);\n"), [true, true]);
    assert_eq!(unlocks("    set seen = 1_u64;\n"), [false, true]);
}

/// Releasing a cleared map's values can take long, and may take locks of its
/// own, so the statement does it once it holds nothing.
#[test]
fn the_values_a_clear_took_out_are_released_after_every_lock() {
    let text = module(&Statement {
        body: "    set s^.right[b] = None<u64>();\n    set s^.count = 1_u64;\n    map_clear::<u64>(map: &s^.left);\n",
        ..PLAIN
    });
    let (_, body) = text
        .split_once("@wf_lock_run(")
        .expect("the module defines the function");
    let releases = body
        .lines()
        .take_while(|line| *line != "}")
        .filter_map(|line| {
            line.split_once("call ")?
                .1
                .split_once("@wf__")?
                .1
                .split_once('(')
        })
        .map(|(name, _)| name)
        .filter(|name| {
            name.contains("unlock")
                || name.contains("hold_release")
                || name.starts_with("statement_end")
        })
        .collect::<Vec<_>>();
    let ended = releases.iter().position(|name| *name == "statement_end");
    assert_eq!(ended, releases.len().checked_sub(1), "{releases:?}");
    assert!(releases.len() >= 4, "three locks and the end: {releases:?}");
}
