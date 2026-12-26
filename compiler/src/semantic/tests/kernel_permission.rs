//! [PAR-1, PAR-2, PAR-3, PAR-4] the new checker's overlap permission (C9):
//! two iterations judged in one problem, what excludes a member, the
//! permission report, the inventory each judgment reads, a separation
//! certificate's rejection, and the permissions the draft's new cases name.
//!
//! Each fixture is checked by the ordinary checker; the permission recording
//! keeps every analysis phase it forms, by inventory, and judges them when it
//! finishes. A test reads the concrete inventory's functions, the group the
//! active checker's verdicts and the source spellings went to.

use crate::{RuleSet, SemanticOutcome};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRegionKind};
use crate::NodePath;
use crate::semantic::kernel::certificate::rejection::{Condition, Disposition as Derived, Prf1, Rejection};
use crate::semantic::kernel::certificate;
use crate::semantic::kernel::derive;
use crate::semantic::kernel::permission::apart::{contained, payload, settled};
use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::meeting::{Answers, Question, found};
use crate::semantic::kernel::sources::derivation::{Derivation, Judged, One};
use crate::semantic::kernel::state::Point;
use crate::semantic::kernel::state::values::Step;
use crate::semantic::places::WindowPart;
use crate::semantic::kernel::state::StateFailure;
use crate::semantic::kernel::state::accesses::AccessKind;
use crate::semantic::kernel::permission::recording::{FunctionRecord, GroupRecord, Recording};
use crate::semantic::kernel::permission::report::lines;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::permission::{
    AccessSite, Accumulation, Apart, Disposition, LoopPermission, Overlapping, Permissions, Verdict,
};
use crate::semantic::kernel::state::loops::Iterations;
use crate::semantic::kernel::state::recording::Recording as States;

use super::{with_semantics, with_semantics_under};

mod accumulated;
mod alone;
mod answers;
mod compared_reads;
mod endless;
mod enumerated;
mod key_sets;
mod layered;
mod lengths;
mod rebound;
mod resting;
mod ring_element_corners;
mod ring_elements;
mod run_lengths;
mod segments;
mod shared;
mod shared_handles;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The checker's outcome on `source`, and every inventory's judged functions.
fn judged(source: &str) -> (String, Vec<GroupRecord>) {
    judged_under(source, RuleSet::Draft)
}

fn judged_under(source: &str, rule_set: RuleSet) -> (String, Vec<GroupRecord>) {
    // The unit's contract table is filled, as the corpus fills it, for the
    // certificates judged in a state the fact sources have been run over.
    let _contracts = Relations::contracts_only();
    let recording = Recording::start();
    let outcome = with_semantics_under(source.as_bytes(), rule_set, |outcome| match outcome {
        SemanticOutcome::Complete(_) => "accepted".to_owned(),
        other => format!("{other:?}"),
    });
    (outcome, recording.finish())
}

/// The concrete inventory's functions of a program of `items`, which the
/// active checker accepts.
fn concrete(items: &str) -> Vec<FunctionRecord> {
    let (outcome, groups) = judged(&format!("{items}{MAIN}"));
    assert_eq!(outcome, "accepted", "the fixture is accepted");
    concrete_of(groups)
}

fn concrete_of(groups: Vec<GroupRecord>) -> Vec<FunctionRecord> {
    groups
        .into_iter()
        .filter(|group| group.old.is_some())
        .flat_map(|group| group.functions)
        .collect()
}

fn function<'r>(functions: &'r [FunctionRecord], name: &str) -> (&'r FunctionRecord, &'r Permissions) {
    let record = functions
        .iter()
        .find(|record| record.function == name)
        .unwrap_or_else(|| panic!("{name} is judged"));
    let permissions = record
        .permissions
        .as_ref()
        .unwrap_or_else(|failure| panic!("{name}'s permission is judged: {}", failure.0));
    (record, permissions)
}

/// The report of `name`, its nodes spelled as written, and what judging it
/// took.
fn report(functions: &[FunctionRecord], name: &str) -> String {
    let (record, permissions) = function(functions, name);
    let mut report = lines(permissions, |node| record.spell(node));
    report.push(record.counts.to_string());
    report.join("\n")
}

/// The one counted loop of `name`.
fn only_loop<'r>(functions: &'r [FunctionRecord], name: &str) -> &'r LoopPermission {
    let (_, permissions) = function(functions, name);
    assert_eq!(permissions.loops.len(), 1, "{name} has one counted loop: {permissions:?}");
    &permissions.loops[0]
}

/// [PAR-4] one iteration updates `hist[x]` and `hist[y]`, which may be one
/// cell. By one row both accumulate, for the first result reaches the second
/// write only as its old value. By two rows, or where an addend or a plain
/// write takes what the other left, the order of the iterations shows.
#[test]
fn two_places_that_may_be_one_cell_accumulate_by_one_row_together() {
    let two = |name: &str, body: &str| {
        let body = body.lines().map(|line| format!("        {line}\n")).collect::<String>();
        format!("fn {name}(a: &[u64], b: &[u64]) -> result: u64 reads(a), reads(b) contract {{\n  requires b^.len == a^.len;\n}} {{\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n  let count = a^.len;\n  for (k in 0_u64..count) {{\n    let x = a^[k];\n    let y = b^[k];\n    if x < 8_u64 {{\n      if y < 8_u64 {{\n{body}      }}\n    }}\n  }}\n  return hist[0_u64];\n}}\n")
    };
    let cases = [
        ("same_row", "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;", true),
        ("three_places", "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap 2_u64;\nset hist[0_u64] = hist[0_u64] +wrap 3_u64;", true),
        ("other_row", "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] *wrap 2_u64;", false),
        ("reads_the_other", "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = hist[y] +wrap hist[x];", false),
        ("adds_what_it_read", "let old = hist[x];\nset hist[x] = old +wrap 1_u64;\nset hist[y] = hist[y] +wrap old;", false),
        ("adds_its_own_old_value", "let old = hist[x];\nset hist[x] = old +wrap 1_u64;\nset hist[x] = hist[x] +wrap old;", false),
        ("written_plain", "set hist[x] = hist[x] +wrap 1_u64;\nset hist[y] = k;", false),
    ];
    let source = cases.map(|(name, body, _)| two(name, body)).join("\n");
    let functions = concrete(&source);
    let wrong = cases
        .iter()
        .filter(|(name, _, expected)| (kind(&only_loop(&functions, name).verdict) == "granted") != *expected)
        .map(|(name, _, _)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// A verdict's kind: granted, the disposition of the pair left overlapping,
/// or the exclusion.
fn kind(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Granted => "granted".to_owned(),
        Verdict::NotGranted(Overlapping { disposition, .. }) => format!("{disposition:?}"),
        Verdict::Excluded(exclusion) => format!("{exclusion:?}"),
        Verdict::Rests(resting) => format!("{resting:?}"),
    }
}

/// [PAR-2] two iterations name each value of the loop once: a subscript at
/// the binder is another place in the other iteration, the binder's
/// successor may be the other iteration's binder, a subscript the loop does
/// not change is one place in both, and a subscript chosen by a join in the
/// body is chosen in each iteration apart, so one iteration may take one arm
/// and the other the other arm. Each loop writes its binder, which no mark
/// writes [PAR-4], so no write accumulates.
#[test]
fn two_iterations_name_each_loop_value_once() {
    let functions = concrete(
        "fn own_slot() -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    set cells.inner[i] = i;\n  }\n  return cells.inner[0_u64];\n}\n\nfn next_slot() -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 5_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    let next = i + 1_u64;\n    set cells.inner[i] = cells.inner[next];\n  }\n  return cells.inner[0_u64];\n}\n\nfn one_slot(at: u64) -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if at < 4_u64 {\n    for (i in 0_u64..4_u64) {\n      set cells.inner[at] = i;\n    }\n  }\n  return cells.inner[0_u64];\n}\n\nfn joined_slot(flags: &Box<Array<Bool>>) -> result: u64 reads(flags) {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if flags^.inner.len == 4_u64 {\n    for (i in 0_u64..4_u64) {\n      let at = if flags^.inner[i] {\n        give 0_u64;\n      } else {\n        give 1_u64;\n      }\n      set cells.inner[at] = i;\n    }\n  }\n  return cells.inner[0_u64];\n}\n",
    );
    let names = ["own_slot", "next_slot", "one_slot", "joined_slot"];
    let verdicts = names.map(|name| (name, kind(&only_loop(&functions, name).verdict)));
    let reports = names.map(|name| report(&functions, name)).join("\n");
    assert_eq!(
        verdicts,
        [
            ("own_slot", "granted".to_owned()),
            ("next_slot", "Open".to_owned()),
            ("one_slot", "Refuted".to_owned()),
            ("joined_slot", "Open".to_owned()),
        ],
        "a[i] and a[j] are apart; a[i] and a[j + 1] are not proved apart; a[at] is one place; a joined subscript is chosen per iteration:\n{reports}"
    );
}

/// [OWN-13, PAR-2] a match on a reference reads the enum it names, so an
/// iteration that writes the element the next one matches is not apart from
/// it, whether the arms bind a payload or not and however the reference is
/// written.
#[test]
fn a_match_on_a_reference_reads_what_it_names() {
    let probe = |name: &str, scrutinee: &str| {
        format!(
            "fn {name}(flags: &Array<Flag, 5>, out: &Array<u64, 5>) -> result: unit writes(flags), writes(out) {{\n  for (i in 0_u64..4_u64) {{\n    set flags^[i] = Flag::On(level: i);\n    let next = i + 1_u64;\n{scrutinee} {{\n      Off() => {{\n        set out^[i] = i;\n      }}\n      On(..) => {{\n        set out^[i] = i +wrap next;\n      }}\n    }}\n  }}\n  return unit;\n}}\n\n"
        )
    };
    let items = [
        "enum Flag {\n  Off();\n  On(level: u64);\n}\n\n".to_owned(),
        probe("next_through_a_name", "    let selected = &flags^[next];\n    match &selected^"),
        probe("next_in_place", "    match &flags^[next]"),
        probe("own_in_place", "    match &flags^[i]"),
    ]
    .concat();
    let functions = concrete(&format!("{}\n", items.trim_end_matches('\n')));
    let verdicts = ["next_through_a_name", "next_in_place", "own_in_place"]
        .map(|name| kind(&only_loop(&functions, name).verdict) == "granted");
    assert_eq!(verdicts, [false, false, true], "{}", ["next_through_a_name", "next_in_place", "own_in_place"].map(|name| report(&functions, name)).join("\n"));
}

/// [PAR-2] a root the loop writes reads, at a path the loop does not write,
/// one value in both iterations: the last slot of the array a loop writes,
/// found from its length, is one place in each, so the two iterations'
/// writes of it meet.
#[test]
fn a_written_root_reads_as_its_entry_content() {
    let functions = concrete(
        "fn last_slot() -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    let last = cells.inner.len - 1_u64;\n    set cells.inner[last] = i;\n  }\n  return cells.inner[0_u64];\n}\n",
    );
    assert_eq!(
        kind(&only_loop(&functions, "last_slot").verdict),
        "Refuted",
        "{}",
        report(&functions, "last_slot")
    );
}

/// Two statements that each write through a cursor of a loop before them, the
/// second cursor below `second`, and a loop that writes through a cursor it
/// moves.
fn cursors(second: &str) -> String {
    let descend = |cursor: &str, binder: &str| {
        format!("  for ({binder} in 0_u64..2_u64) {{\n    match {cursor}^.next {{\n      Some(value: child) => {{\n        set {cursor} = &child^.inner;\n      }}\n      None() => {{\n        break;\n      }}\n    }}\n  }}\n")
    };
    format!(
        "struct Node {{\n  value: u64;\n  next: Option<Box<Node>>;\n}}\n\nstruct Pair {{\n  left: Node;\n  right: Node;\n}}\n\nfn walk(root: &Pair) -> result: unit writes(root) {{\n  let first = &root^.left;\n  let second = &root^.{second};\n{}{}  set first^.value = 1_u64;\n  set second^.value = 2_u64;\n  return unit;\n}}\n",
        descend("first", "i"),
        descend("second", "j")
    )
}

/// [PAR-1, OWN-7] two writes through cursors loops moved are apart where the
/// cursors' known prefixes separate, and may meet where both descend one
/// subtree.
#[test]
fn writes_through_loop_cursors_are_apart_by_their_prefixes() {
    for (second, expected) in [("right", "granted"), ("left", "Open")] {
        let functions = concrete(&cursors(second));
        let (record, permissions) = function(&functions, "walk");
        let pair = permissions
            .pairs
            .iter()
            .find(|pair| record.spell(&pair.first).contains("set first^.value"))
            .unwrap_or_else(|| panic!("the two writes are a pair: {}", report(&functions, "walk")));
        assert_eq!(kind(&pair.verdict), expected, "{second}: {}", report(&functions, "walk"));
    }
}

/// The verdict of the pair `name` has whose second statement spells `second`
/// and whose first is a loop.
fn after_loop(functions: &[FunctionRecord], name: &str, second: &str) -> String {
    let (record, permissions) = function(functions, name);
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).starts_with("`for (") && record.spell(&pair.second).contains(second))
        .unwrap_or_else(|| panic!("the loop and the statement after it are a pair: {}", report(functions, name)));
    kind(&pair.verdict)
}

/// [PAR-1, REF-1] a statement after a loop that goes through the cursor the
/// loop moved reads that variable, which the loop writes, so the two meet
/// whatever the cursor names. A statement below another field of the root
/// that names no cursor stays apart.
#[test]
fn a_loop_and_a_write_through_the_cursor_it_moved_are_not_apart() {
    let functions = concrete(
        "struct Node {\n  value: u64;\n  next: Option<Box<Node>>;\n}\n\nstruct Pair {\n  left: Node;\n  right: Node;\n}\n\nfn fresh() -> result: Option<Box<Node>> pure {\n  let end = None<Box<Node>>();\n  let node = Node(value: 0_u64, next: move end);\n  let boxed = box_new::<Node>(value: move node);\n  return Some<Box<Node>>(value: move boxed);\n}\n\nfn descend(root: &Pair) -> result: unit writes(root) {\n  let q = &root^.left;\n  for (i in 0_u64..2_u64) {\n    set q^.next = fresh();\n    match q^.next {\n      Some(value: child) => {\n        set q = &child^.inner;\n      }\n      None() => {\n        break;\n      }\n    }\n  }\n  set q^.value = 1_u64;\n  return unit;\n}\n\nfn beside(root: &Pair) -> result: unit writes(root) {\n  let q = &root^.left;\n  for (i in 0_u64..2_u64) {\n    set q^.next = fresh();\n    match q^.next {\n      Some(value: child) => {\n        set q = &child^.inner;\n      }\n      None() => {\n        break;\n      }\n    }\n  }\n  set root^.right.value = 1_u64;\n  return unit;\n}\n",
    );
    for (name, second, expected) in [
        ("descend", "set q^.value", "Refuted"),
        ("beside", "set root^.right.value", "granted"),
    ] {
        assert_eq!(after_loop(&functions, name, second), expected, "{}", report(&functions, name));
    }
}

/// [PAR-1, REF-1, OWN-7] a statement after a loop that goes through the range
/// or the element the loop moved reads that variable, which the loop writes.
/// One that names its element itself stays apart where it selects another
/// field, at every subscript, and not where it selects the field the loop
/// writes: an iteration may have written that element.
#[test]
fn a_loop_and_a_write_at_the_subscript_it_moved_are_not_apart() {
    let functions = concrete(
        "struct Row {\n  first: u64;\n  second: u64;\n}\n\nfn slide(items: &[u64]) -> result: unit writes(items) {\n  if 4_u64 <= items^.len {\n    let r = &items^[0_u64..4_u64];\n    for (i in 0_u64..2_u64) {\n      if 1_u64 < r^.len {\n        set r^[1_u64] = 7_u64;\n      }\n      set r = &items^[i..4_u64];\n    }\n    if 0_u64 < r^.len {\n      set r^[0_u64] = 1_u64;\n    }\n  }\n  return unit;\n}\n\nfn fields(items: &[Row]) -> result: unit writes(items) {\n  if 4_u64 <= items^.len {\n    let q = &items^[0_u64];\n    for (i in 0_u64..2_u64) {\n      set q^.first = 7_u64;\n      set q = &items^[i];\n    }\n    set q^.second = 1_u64;\n  }\n  return unit;\n}\n\nfn named(items: &[Row]) -> result: unit writes(items) {\n  if 4_u64 <= items^.len {\n    let q = &items^[0_u64];\n    for (i in 0_u64..2_u64) {\n      set q^.first = 7_u64;\n      set q = &items^[i];\n    }\n    set items^[0_u64].second = 1_u64;\n  }\n  return unit;\n}\n\nfn element(items: &[Row]) -> result: unit writes(items) {\n  if 4_u64 <= items^.len {\n    let q = &items^[0_u64];\n    for (i in 0_u64..2_u64) {\n      set q^.first = 7_u64;\n      set q = &items^[i];\n    }\n    set items^[0_u64].first = 1_u64;\n  }\n  return unit;\n}\n",
    );
    for (name, second, expected) in [
        ("slide", "if 0_u64 < r^.len", "Refuted"),
        ("fields", "set q^.second", "Refuted"),
        ("named", "set items^[0_u64].second", "granted"),
        ("element", "set items^[0_u64].first", "Open"),
    ] {
        assert_eq!(after_loop(&functions, name, second), expected, "{}", report(&functions, name));
    }
}

/// [PAR-1, REF-1, REF-4, OWN-7] a loop writes the first element of the range it
/// moves, and the statement after it finds an index from the last range's
/// length. In each program the loop writes the element at 0 and leaves the
/// range from 1 to 4, so the statement writes the element at 3 - 3, the same
/// one, whether the loop stands alone, in a branch or in another loop. An
/// element of another parameter's storage at that index is not apart either:
/// finding it reads the range the loop moves.
#[test]
fn a_loop_and_a_write_at_an_index_the_moved_range_gives_are_not_apart() {
    let counted = "for (i in 0_u64..2_u64) {\n  if 0_u64 < r^.len {\n    set r^[0_u64] = 7_u64;\n  }\n  set r = &items^[i..4_u64];\n}\n";
    let indented = |text: &str| text.lines().map(|line| format!("  {line}\n")).collect::<String>();
    let program = |around: Option<&str>, written: &str| {
        let (row, write) = if written == "items" {
            ("writes(items)", "      set items^[gone] = 1_u64;\n")
        } else {
            (
                "writes(items), writes(others)",
                "      if gone < others^.len {\n        set others^[gone] = 1_u64;\n      }\n",
            )
        };
        let looped = around.map_or_else(|| counted.to_owned(), |head| format!("{head} {{\n{}}}\n", indented(counted)));
        format!(
            "fn moved(flag: Bool, items: &[u64], others: &[u64]) -> result: unit {row} {{\n  if 4_u64 <= items^.len {{\n    let r = &items^[0_u64..4_u64];\n{}    if r^.len < 4_u64 {{\n      let gone = 3_u64 - r^.len;\n{write}    }}\n  }}\n  return unit;\n}}\n",
            indented(&indented(&looped))
        )
    };
    for around in [None, Some("if flag"), Some("for (k in 0_u64..1_u64)")] {
        for written in ["items", "others"] {
            let functions = concrete(&program(around, written));
            let (record, permissions) = function(&functions, "moved");
            let pair = permissions
                .pairs
                .iter()
                .find(|pair| {
                    record.spell(&pair.first).contains("set r = &") && record.spell(&pair.second).contains("let gone")
                })
                .unwrap_or_else(|| panic!("the loop and the write are a pair: {}", report(&functions, "moved")));
            let granted = kind(&pair.verdict) == "granted";
            assert!(!granted, "{around:?} {written}: {}", report(&functions, "moved"));
        }
    }
}

/// [PAR-1] a write through a reference a join gives two places accesses both,
/// so it is apart only from a statement that meets neither.
#[test]
fn a_write_through_a_joined_reference_is_apart_from_what_meets_neither_target() {
    for (other, expected) in [("a", false), ("b", false), ("c", true)] {
        let functions = concrete(&format!(
            "fn joined(left: Bool, y: u64) -> result: u64 pure {{\n  let a = 1_u64;\n  let b = 2_u64;\n  let c = 3_u64;\n  let q = &a;\n  if left {{\n    set q = &b;\n  }}\n  set q^ = y;\n  set {other} = 7_u64;\n  return a;\n}}\n"
        ));
        let (record, permissions) = function(&functions, "joined");
        let pair = permissions
            .pairs
            .iter()
            .find(|pair| record.spell(&pair.first).contains("set q^ = y"))
            .unwrap_or_else(|| panic!("the two writes are a pair: {}", report(&functions, "joined")));
        assert_eq!(kind(&pair.verdict) == "granted", expected, "{other}: {}", report(&functions, "joined"));
    }
}

/// [PAR-2] a cursor each iteration moves names another place in the other
/// iteration, so two iterations' writes through it may meet.
#[test]
fn two_iterations_of_a_loop_that_moves_its_cursor_are_not_apart() {
    let functions = concrete(
        "struct Entry {\n  value: u64;\n  next: u64;\n}\n\nfn follow(items: &[Entry]) -> result: unit writes(items) {\n  if items^.len > 0_u64 {\n    let q = &items^[0_u64];\n    for (i in 0_u64..4_u64) {\n      set q^.value = i;\n      let at = q^.next;\n      if at < items^.len {\n        set q = &items^[at];\n      }\n    }\n  }\n  return unit;\n}\n",
    );
    assert_ne!(
        kind(&only_loop(&functions, "follow").verdict),
        "granted",
        "{}",
        report(&functions, "follow")
    );
}

/// [PAR-2, REF-1] two iterations are apart where every place each may name
/// is: at the binder in both of two arrays, and not where one arm names a
/// place both iterations share, nor where the writes through the reference
/// accumulate in one of two places.
#[test]
fn two_iterations_through_a_joined_reference_need_every_place_apart() {
    let functions = concrete("fn own_either(flags: &[Bool]) -> result: u64 reads(flags) {\n  let a = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  let b = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if flags^.len == 4_u64 {\n    for (i in 0_u64..4_u64) {\n      let q = &a.inner[i];\n      if flags^[i] {\n        set q = &b.inner[i];\n      }\n      set q^ = i;\n    }\n  }\n  return a.inner[0_u64];\n}\n\nfn own_or_first(flags: &[Bool]) -> result: u64 reads(flags) {\n  let a = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  let b = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if flags^.len == 4_u64 {\n    for (i in 0_u64..4_u64) {\n      let q = &a.inner[i];\n      if flags^[i] {\n        set q = &a.inner[0_u64];\n      }\n      set q^ = i;\n    }\n  }\n  return a.inner[0_u64];\n}\n\nfn own_or_other_first(flags: &[Bool]) -> result: u64 reads(flags) {\n  let a = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  let b = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if flags^.len == 4_u64 {\n    for (i in 0_u64..4_u64) {\n      let q = &a.inner[i];\n      if flags^[i] {\n        set q = &b.inner[0_u64];\n      }\n      set q^ = i;\n    }\n  }\n  return a.inner[0_u64];\n}\n\nfn sum_either(flags: &[Bool]) -> result: u64 reads(flags) {\n  let a = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  let b = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  if flags^.len == 4_u64 {\n    for (i in 0_u64..4_u64) {\n      let q = &a.inner[0_u64];\n      if flags^[i] {\n        set q = &a.inner[1_u64];\n      }\n      set q^ = q^ +wrap 1_u64;\n    }\n  }\n  return a.inner[0_u64];\n}\n");
    for (name, expected) in [
        ("own_either", true),
        ("own_or_first", false),
        ("own_or_other_first", false),
        ("sum_either", false),
    ] {
        let granted = kind(&only_loop(&functions, name).verdict) == "granted";
        assert_eq!(granted, expected, "{}", report(&functions, name));
    }
}

/// [PAR-2, REF-1, OWN-7] an inner loop that forms its reference again at the
/// outer binder, which it never writes, keeps it at or below that element, so
/// two outer iterations are apart; one that names the first element does not.
#[test]
fn an_inner_loop_that_keeps_the_outer_index_keeps_iterations_apart() {
    for (at, expected) in [("0_u64", false), ("i", true)] {
        let functions = concrete(&"struct Row {\n  first: u64;\n  second: u64;\n}\n\nfn rows(rows: &[Row]) -> result: unit writes(rows) {\n  if rows^.len > 3_u64 {\n    for (i in 0_u64..4_u64) {\n      let q = &rows^[i].first;\n      for (j in 0_u64..2_u64) {\n        set q = &rows^[AT].second;\n      }\n      set q^ = i;\n    }\n  }\n  return unit;\n}\n".replace("AT", at));
        let (_, permissions) = function(&functions, "rows");
        let granted = kind(&permissions.loops[0].verdict) == "granted";
        assert_eq!(granted, expected, "{at}: {}", report(&functions, "rows"));
    }
}

/// [PAR-1] a member that may wait, one whose call's declared boundary
/// reaches a one-word cell, and one with an edge that leaves it have no
/// permission; a `continue` of the loop whose iteration the member is ends
/// it normally. A loop whose body always leaves, so that no backedge returns
/// to its test, is judged too: its member leaves.
#[test]
fn a_waiting_a_one_word_and_a_leaving_member_are_excluded() {
    let functions = concrete(
        "fn pause() -> result: u8 pure waits {\n  let target = shared_new::<u8>(value: 9_u8);\n  let seen = 0_u8;\n  atomic byte = &target {\n    set seen = byte^;\n  }\n  return seen;\n}\n\nfn waiting() -> result: u8 pure waits {\n  let first = pause();\n  let second = 1_u8;\n  return first;\n}\n\nfn peek(cell: &DecisionCell) -> result: DecisionState reads(cell) {\n  return decision_cell_read(cell: cell);\n}\n\nfn twice() -> result: u8 pure {\n  let cell = decision_cell_new();\n  let first = peek(cell: &cell);\n  let second = peek(cell: &cell);\n  if first == second {\n    return 1_u8;\n  }\n  return 0_u8;\n}\n\nfn early(limit: u64) -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    if i == limit {\n      return i;\n    }\n    set cells.inner[i] = i;\n  }\n  return cells.inner[0_u64];\n}\n\nfn once() -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    set cells.inner[i] = i;\n    break;\n  }\n  return cells.inner[0_u64];\n}\n\nfn skip(limit: u64) -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  for (i in 0_u64..4_u64) {\n    if i == limit {\n      continue;\n    }\n    set cells.inner[i] = i;\n  }\n  return cells.inner[0_u64];\n}\n",
    );
    let first_pair = |name: &str| {
        let (_, permissions) = function(&functions, name);
        let first = permissions.pairs.first().map(|pair| kind(&pair.verdict));
        (first, report(&functions, name))
    };
    let (waiting, waiting_report) = first_pair("waiting");
    assert_eq!(waiting.as_deref(), Some("MayWait"), "{waiting_report}");
    let (twice, twice_report) = first_pair("twice");
    assert_eq!(twice.as_deref(), Some("OneWordCell"), "{twice_report}");
    for (name, expected) in [("early", "Leaves"), ("once", "Leaves"), ("skip", "granted")] {
        assert_eq!(kind(&only_loop(&functions, name).verdict), expected, "{}", report(&functions, name));
    }
}

/// The permission report of one function: each adjacent pair and counted
/// loop on a line, a refused one with the pair left overlapping, and an
/// accumulating loop with its cell and row.
#[test]
fn the_report_names_each_pair_and_loop_with_its_reason() {
    let functions = concrete(
        "fn report() -> result: u64 pure {\n  let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n  let total = 0_u64;\n  for (i in 0_u64..4_u64) {\n    set total = total +wrap i;\n  }\n  for (k in 0_u64..4_u64) {\n    set cells.inner[0_u64] = k;\n  }\n  return total +wrap cells.inner[0_u64];\n}\n",
    );
    let (record, permissions) = function(&functions, "report");
    let accumulating = &permissions.loops[0];
    assert_eq!(kind(&accumulating.verdict), "granted");
    assert!(
        matches!(accumulating.cells.as_slice(), [cell] if cell.accumulation == Accumulation::Row("+wrap")),
        "{accumulating:?}"
    );
    assert_eq!(kind(&permissions.loops[1].verdict), "Refuted");
    assert_eq!(
        lines(permissions, |node| record.spell(node)),
        [
            "PAR-1 `let cells = box_array_filled::<u64>(count: 4_u64, value: 0_u64);` (line 2) then `let total = 0_u64;` (line 3): granted",
            "PAR-1 `let total = 0_u64;` (line 3) then `for (i in 0_u64..4_u64) { set total = total +wrap i; }` (line 4): not granted: the write `let total = 0_u64;` (line 3) and the read `total` (line 5) meet",
            "PAR-1 `for (i in 0_u64..4_u64) { set total = total +wrap i; }` (line 4) then `for (k in 0_u64..4_u64) { set cells.inner[0_u64] = k; }` (line 7): granted",
            "PAR-1 `for (k in 0_u64..4_u64) { set cells.inner[0_u64] = k; }` (line 7) then `return total +wrap cells.inner[0_u64];` (line 10): not granted: a member has an edge that leaves it",
            "PAR-2 `for (i in 0_u64..4_u64) { set total = total +wrap i; }` (line 4): granted; accumulates `set total = total +wrap i;` (line 5) by `+wrap`",
            "PAR-2 `for (k in 0_u64..4_u64) { set cells.inner[0_u64] = k; }` (line 7): not granted: the write `set cells.inner[0_u64] = k;` (line 8) and the write `set cells.inner[0_u64] = k;` (line 8) meet",
        ]
    );
}

const MARK_HELPER: &str = "fn mark(flags: &Array<u8, 4>, bits: u8) -> result: unit writes(flags) {\n  let old = flags^[0_u64];\n  let next = ior(old, bits);\n  set flags^[0_u64] = next;\n  return unit;\n}\n";

const OVERWRITE_HELPER: &str = "fn mark(flags: &Array<u8, 4>, bits: u8) -> result: unit writes(flags) {\n  set flags^[0_u64] = bits;\n  return unit;\n}\n";

const ROWS: &str = "\nfn reduce() -> result: u8 pure {\n  let filters = array_filled::<u8, 4>(value: 16_u8);\n  for (row in 0_u64..4_u64) {\n    mark(flags: &filters, bits: 3_u8);\n  }\n  return filters[0_u64];\n}\n";

/// [PAR-4] a call's accumulation is read from the callee body of the
/// caller's own inventory: two programs checked in one recording have
/// different helpers at one function id, and each caller's loop reads its
/// own, accumulating by `ior` in one and overwriting in the other.
#[test]
fn each_inventory_reads_its_own_callee_bodies() {
    let recording = Recording::start();
    for helper in [MARK_HELPER, OVERWRITE_HELPER] {
        let source = format!("{helper}{ROWS}{MAIN}");
        let outcome = with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::Complete(_) => "accepted".to_owned(),
            other => format!("{other:?}"),
        });
        assert_eq!(outcome, "accepted", "the fixture is accepted");
    }
    let groups = recording.finish();
    let concrete = groups.iter().filter(|group| group.old.is_some()).collect::<Vec<_>>();
    assert_eq!(concrete.len(), 2, "each program has its concrete inventory");
    let ids = concrete
        .iter()
        .map(|group| {
            group
                .functions
                .iter()
                .map(|function| function.function.clone())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    assert_eq!(ids[0], ids[1], "both inventories hold the same functions in the same order");
    let loops = concrete
        .iter()
        .map(|group| {
            let record = group
                .functions
                .iter()
                .find(|function| function.function == "reduce")
                .expect("reduce is judged");
            let permissions = record.permissions.as_ref().expect("reduce's permission is judged");
            let counted = &permissions.loops[0];
            (
                kind(&counted.verdict),
                counted
                    .cells
                    .iter()
                    .map(|cell| cell.accumulation.clone())
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        loops,
        [
            ("granted".to_owned(), vec![Accumulation::Row("ior")]),
            ("Refuted".to_owned(), Vec::new()),
        ]
    );
}

const REFUTED_APART: &str = "fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^.inner[0_u64] = k;\n    }\n  }\n  return unit;\n}\n";

const APPLIED_APART: &str = "fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^.inner[k] = k;\n    }\n  }\n  return unit;\n}\n";

/// [PAR-3] a certificate whose two iterations are derived to write one place
/// rejects at the certificate, with the first pair of accesses left
/// overlapping as its payload and one repair, to change one of the two
/// accesses; the source with the repair carried out, writing at the loop's
/// own index, holds, in a state at the loop that is not contradictory.
#[test]
fn a_refuted_certificate_rejects_with_its_pair_and_the_repaired_source_holds() {
    let (_, groups) = judged(&format!("{REFUTED_APART}{MAIN}"));
    let functions = concrete_of(groups);
    let (record, _) = function(&functions, "paint");
    let counted = only_loop(&functions, "paint");
    let Some(Apart::Rejects { at, overlapping, refuted }) = &counted.apart else {
        panic!("the certificate rejects: {counted:?}");
    };
    assert_eq!((overlapping.disposition, *refuted), (Disposition::Refuted, true));
    let rejected = payload(overlapping, |node| record.spell(node));
    assert_eq!(
        record.spell(at),
        "`apart(i, j) { }` (line 5)",
        "the rejection is at the certificate"
    );
    assert_eq!(
        rejected.pair,
        "the write `set cells^.inner[0_u64] = k;` (line 8) and the write `set cells^.inner[0_u64] = k;` (line 8) of another iteration"
    );
    assert_eq!(
        rejected.repair.as_deref(),
        Some(
            "two iterations reach the same place at `set cells^.inner[0_u64] = k;` (line 8) and `set cells^.inner[0_u64] = k;` (line 8): change one of the two accesses so that each iteration reaches places no other iteration reaches, such as an element at the loop's own index"
        )
    );

    let states = States::keeping(&["paint"]);
    let (_, groups) = judged(&format!("{APPLIED_APART}{MAIN}"));
    let (_, kept) = states.finish();
    let functions = concrete_of(groups);
    assert_eq!(only_loop(&functions, "paint").apart, Some(Apart::Holds));
    let form = kept
        .iter()
        .rev()
        .find(|form| form.function.name == "paint")
        .expect("paint is kept");
    let mut state = form.state().expect("the state forms");
    let region = form
        .form
        .analysis
        .regions
        .iter()
        .position(|region| matches!(region.kind, IrRegionKind::CountedLoop(_)))
        .and_then(crate::ir::IrRegionId::from_index)
        .expect("paint has a counted loop");
    let Iterations::Counted(counted) = state.counted_loop(region).expect("the loop reads") else {
        panic!("paint's loop has two iterations");
    };
    let entry = counted.entry;
    let (contradictory, _) = derive::contradictory(&mut state, entry).expect("the entry state derives");
    assert!(!contradictory, "the certificate holds in a state that is not contradictory");
}

const OPEN_BEFORE_REFUTED_APART: &str = "fn paint(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^.inner[k] = cells^.inner[1_u64];\n      set cells^.inner[1_u64] = k;\n    }\n  }\n  return unit;\n}\n";

/// [PAR-3, PAR-2] a certificate names the first pair of accesses left
/// overlapping in the order the pairs are judged, refuted or not, and that
/// pair's own disposition selects the repair: the first statement's element
/// at `k` may be the other iteration's element 1, which is not proved apart
/// and carries no repair, though the second statement's writes of element 1
/// meet. The loop's permission names the refuted pair, which an earlier open
/// pair does not hide.
#[test]
fn a_certificate_names_its_first_pair_left_overlapping() {
    let (_, groups) = judged(&format!("{OPEN_BEFORE_REFUTED_APART}{MAIN}"));
    let functions = concrete_of(groups);
    let (record, _) = function(&functions, "paint");
    let counted = only_loop(&functions, "paint");
    let Some(Apart::Rejects { overlapping, refuted, .. }) = &counted.apart else {
        panic!("the certificate rejects: {counted:?}");
    };
    let rejected = payload(overlapping, |node| record.spell(node));
    assert_eq!(
        (overlapping.disposition, rejected.repair.as_deref()),
        (Disposition::Open, None),
        "the first pair is open and carries no repair: {}\n{}",
        rejected.pair,
        report(&functions, "paint")
    );
    assert!(rejected.pair.ends_with(" of another iteration"), "{}", rejected.pair);
    assert!(*refuted, "the certificate records that a later pair is refuted");
    assert_eq!(kind(&counted.verdict), "Refuted", "{}", report(&functions, "paint"));
}

/// `range4-pos-written-instances` with the requirement that every element of
/// `mirror` lies within `out`, so the instances of `inv` have their guard in
/// the loop's entering state as well as in the branch each iteration takes.
const BOUNDED_APART: &str = "fn scatter_bounded(order: &[u64], twin: &[u64], mirror: &[u64], pos: &[u64], out: &[u64]) -> result: unit reads(mirror), writes(out) contract {\n  requires pos^.len == out^.len;\n  requires twin^.len == order^.len;\n  requires mirror^.len == twin^.len;\n  requires forall bounded(k in 0_u64..mirror^.len): mirror^[k] < out^.len;\n  requires forall again(k in 0_u64..mirror^.len): mirror^[k] == twin^[k];\n  requires forall same(k in 0_u64..twin^.len): twin^[k] == order^[k];\n  requires forall inv(k in 0_u64..order^.len) when order^[k] < out^.len: pos^[order^[k]] == k;\n} {\n  let count = mirror^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use inv(i);\n      use inv(j);\n    }\n  ) {\n    let e = mirror^[k];\n    if e < out^.len {\n      set out^[e] = k;\n    }\n  }\n  return unit;\n}\n";

const UNIQUE_APART: &str = "fn distinct_slots(a: &[u64], out: &[u64]) -> result: unit reads(a), writes(out) contract {\n  requires forall bounded(k in 0_u64..a^.len): a^[k] < out^.len;\n  requires forall unique(p in 0_u64..a^.len, q in 0_u64..a^.len) when a^[p] == a^[q]: p == q;\n} {\n  let count = a^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use unique(i, j);\n    }\n  ) {\n    set out^[a^[k]] = k;\n  }\n  return unit;\n}\n";

/// The steps of `BOUNDED_APART`, as written.
const BOUNDED_STEPS: &str = "      use inv(i);\n      use inv(j);\n";

/// `BOUNDED_APART` with `steps` in place of its steps.
fn bounded_with(steps: &str) -> String {
    BOUNDED_APART.replace(BOUNDED_STEPS, steps)
}

/// The certificate verdict of `function`'s one counted loop in `items`, the
/// checker's outcome on it and the permission report, where the active
/// checker's own verdict on the source is no concern of the test.
fn certified(items: &str, function: &str) -> (Option<Apart>, String) {
    let (outcome, groups) = judged(&format!("{items}{MAIN}"));
    let functions = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
    let counted = only_loop(&functions, function);
    (counted.apart.clone(), format!("the active checker's outcome is {outcome}:\n{}", report(&functions, function)))
}

/// [PAR-3, PRF-1] a certificate with steps is judged in a state the fact
/// sources have been run over, which holds the requirements its steps name:
/// the steps are derived, each in the problem of the two iterations, and
/// added to the problem of each pair of accesses. The fixture is
/// `range4-pos-written-instances` with the bound its branch states; both
/// instances of `inv` are needed to prove the iterations' writes apart.
#[test]
fn a_certificate_with_steps_holds_where_its_steps_prove_the_pairs_apart() {
    let (apart, report) = certified(BOUNDED_APART, "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
    assert!(report.contains("the certificate holds"), "{report}");
}

/// [PAR-3] one step names both iterations: the instance of a fact of two
/// bound variables at `i` and `j`.
#[test]
fn a_step_may_name_both_iterations() {
    let (apart, report) = certified(UNIQUE_APART, "distinct_slots");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

/// [PAR-3, PRF-1] a step the certificate lacks leaves the pair of accesses
/// overlapping: the certificate rejects at its node with that pair, as the
/// same certificate without steps would.
#[test]
fn a_certificate_without_a_needed_step_rejects_with_the_pair_left_overlapping() {
    let (apart, report) = certified(&bounded_with("      use inv(i);\n"), "scatter_bounded");
    let Some(Apart::Rejects { overlapping, refuted, .. }) = apart else {
        panic!("the certificate rejects at the pair: {report}");
    };
    assert!(overlapping.first.kind.writes() && overlapping.second.kind.writes(), "{overlapping:?}");
    assert!(!refuted, "no pair is refuted: {report}");
}

/// [PRF-2] a step names the values of the instance, not the iterations: the
/// instances at two other values separate nothing.
#[test]
fn steps_at_other_values_do_not_separate_the_iterations() {
    let (apart, report) = certified(&bounded_with("      use inv(0_u64);\n      use inv(1_u64);\n"), "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// The loop runs over all of `idx`, and `inv` states its fact for the first
/// `short^.len` values only, which the requirement above them places within
/// `idx`.
const CLIPPED_APART: &str = "fn clipped_scatter(idx: &[u64], short: &[u64], pos: &[u64], out: &[u64]) -> result: unit reads(idx), writes(out) contract {\n  requires pos^.len == out^.len;\n  requires short^.len <= idx^.len;\n  requires forall bounded(k in 0_u64..idx^.len): idx^[k] < out^.len;\n  requires forall inv(k in 0_u64..short^.len) when idx^[k] < out^.len: pos^[idx^[k]] == k;\n} {\n  let count = idx^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use inv(i);\n      use inv(j);\n    }\n  ) {\n    let e = idx^[k];\n    set out^[e] = k;\n  }\n  return unit;\n}\n";

/// [PRF-2] the instance of a named fact states its fact only where its
/// arguments lie in the fact's range: with an iteration free to run beyond
/// the range, the instance at that iteration states nothing and the pair is
/// not separated, where the same loop within the range is.
#[test]
fn a_step_states_its_fact_only_within_the_facts_range() {
    let (apart, report) = certified(CLIPPED_APART, "clipped_scatter");
    let Some(Apart::Rejects { refuted, .. }) = apart else {
        panic!("the loop may run beyond the range of the fact: {apart:?}: {report}");
    };
    assert!(!refuted, "no pair is refuted: {report}");
    let within = CLIPPED_APART.replace("short^.len <= idx^.len", "short^.len == idx^.len");
    assert_ne!(within, CLIPPED_APART);
    let (apart, report) = certified(&within, "clipped_scatter");
    assert_eq!(apart, Some(Apart::Holds), "the loop within the range of the fact: {report}");
}

/// [PRF-1] the same instance written twice is a repeated step.
#[test]
fn a_repeated_step_rejects_the_certificate() {
    let (apart, report) = certified(
        &bounded_with("      use inv(i);\n      use inv(i);\n      use inv(j);\n"),
        "scatter_bounded",
    );
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
        panic!("the certificate is rejected: {report}");
    };
    assert!(matches!(payload.condition, Condition::Repeated { .. }), "{payload:?}");
}

/// [PRF-1] a certificate holds at most 4096 steps: the first beyond them
/// rejects, before any step's derivation.
#[test]
fn a_certificate_of_more_than_4096_steps_rejects_at_the_count() {
    let steps = format!("{}      use inv(j);\n", "      use inv(i);\n".repeat(4097));
    let (apart, report) = certified(&bounded_with(&steps), "scatter_bounded");
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
        panic!("the certificate is rejected: {report}");
    };
    assert!(matches!(payload.condition, Condition::Count { steps } if steps > 4096), "{payload:?}");
}

/// [PRF-1, PRF-2] a read an argument makes owes its definedness in the
/// entering state: a read at a subscript the problem does not bound is not
/// derived, and the step rejects with the disposition unproved; one whose
/// subscript is the length itself is refuted.
#[test]
fn an_argument_that_reads_where_it_may_not_be_defined_rejects_the_step() {
    for (step, disposition) in [
        ("      use inv(pos^[i]);\n      use inv(j);\n", Derived::Unproved),
        ("      use inv(order^[order^.len]);\n      use inv(j);\n", Derived::Refuted),
    ] {
        let (apart, report) = certified(&bounded_with(step), "scatter_bounded");
        let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
            panic!("the step {step:?} rejects the certificate: {apart:?}: {report}");
        };
        assert!(matches!(payload.condition, Condition::Derivation), "{step:?}: {payload:?}");
        assert_eq!(payload.derivation.as_ref().map(|derivation| derivation.disposition), Some(disposition), "{step:?}: {payload:?}");
    }
}

/// The loop writes where `idx` says, and `idx` is not rewritten.
const KEPT_INDEX_APART: &str = "fn keep_scatter(idx: &[u64], pos: &[u64], out: &[u64]) -> result: unit reads(idx), writes(out) contract {\n  requires pos^.len == out^.len;\n  requires forall bounded(k in 0_u64..idx^.len): idx^[k] < out^.len;\n  requires forall inv(k in 0_u64..idx^.len) when idx^[k] < out^.len: pos^[idx^[k]] == k;\n} {\n  let count = idx^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use inv(i);\n      use inv(j);\n    }\n  ) {\n    let e = idx^[k];\n    set out^[e] = k;\n  }\n  return unit;\n}\n";

/// Each iteration rewrites its slot of `idx` with the value `other` holds
/// there, and writes where it then reads `idx`: the instances of `inv` are
/// about the values `idx` held when the loop was entered.
const REWRITTEN_INDEX_APART: &str = "fn replace_scatter(idx: &[u64], other: &[u64], pos: &[u64], out: &[u64]) -> result: unit reads(other), writes(idx), writes(out) contract {\n  requires pos^.len == out^.len;\n  requires other^.len == idx^.len;\n  requires forall bounded(k in 0_u64..other^.len): other^[k] < out^.len;\n  requires forall inv(k in 0_u64..idx^.len) when idx^[k] < out^.len: pos^[idx^[k]] == k;\n} {\n  let count = idx^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use inv(i);\n      use inv(j);\n    }\n  ) {\n    set idx^[k] = other^[k];\n    let e = idx^[k];\n    set out^[e] = k;\n  }\n  return unit;\n}\n";

/// [PRF-1, STATE-1] a step reads the storage at the loop's entering state:
/// the instances of `inv` state where `idx` held its entry values, so an
/// iteration that rewrites its slot of `idx` before it reads the index to
/// write at is not separated by them, where the same loop that does not
/// rewrite it is.
#[test]
fn a_step_reads_the_version_the_loop_is_entered_with() {
    let (control, report) = certified(KEPT_INDEX_APART, "keep_scatter");
    assert_eq!(control, Some(Apart::Holds), "the loop that rewrites nothing: {report}");
    let (apart, report) = certified(REWRITTEN_INDEX_APART, "replace_scatter");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// [PAR-3, PAR-4] the accesses and accumulation marks of a certificate with
/// steps are those of the state of its own, where values are numbered
/// differently: the cell a loop accumulates by `+wrap` is no pair left
/// overlapping beside the writes the steps separate.
#[test]
fn a_certificate_with_steps_keeps_the_accumulating_pairs_of_its_loop() {
    let tallied = BOUNDED_APART
        .replace("-> result: unit reads(mirror)", "-> result: u64 reads(mirror)")
        .replace("  let count = mirror^.len;\n", "  let count = mirror^.len;\n  let sum = 0_u64;\n")
        .replace("    let e = mirror^[k];\n", "    set sum = sum +wrap k;\n    let e = mirror^[k];\n")
        .replace("  return unit;\n", "  return sum;\n");
    assert_ne!(tallied, BOUNDED_APART);
    let (apart, report) = certified(&tallied, "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

const REDUNDANT_APART: &str = "fn fill(out: &[u64]) -> result: unit writes(out) contract {\n  requires forall same(q in 0_u64..out^.len): out^[q] == out^[q];\n} {\n  let count = out^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use same(i);\n    }\n  ) {\n    set out^[k] = k;\n  }\n  return unit;\n}\n";

/// [PRF-1, DER-3] a certificate whose target the basis decides with no step
/// is redundant, and rejects: every iteration writes the slot its own binder
/// names, which two different binders do not share.
#[test]
fn a_step_the_target_does_not_need_makes_the_certificate_redundant() {
    let (apart, report) = certified(REDUNDANT_APART, "fill");
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
        panic!("the certificate is rejected: {report}");
    };
    assert!(matches!(payload.condition, Condition::Redundant), "{payload:?}");
}

/// Each iteration reads a slot below `first` by its own branch and writes the
/// slot its binder names, at or above `first`.
const BRANCH_APART: &str = "fn pull(first: u64, parents: &[u64], out: &[u64]) -> result: unit reads(parents), writes(out) contract {\n  requires forall same(q in 0_u64..parents^.len): parents^[q] == parents^[q];\n} {\n  let count = parents^.len;\n  for (\n    p in first..count,\n    apart(i, j) {\n      use same(i);\n    }\n  ) {\n    let raw = parents^[p];\n    if raw < first {\n      if raw < out^.len {\n        let value = out^[raw];\n        if p < out^.len {\n          set out^[p] = value;\n        }\n      }\n    }\n  }\n  return unit;\n}\n";

/// [PRF-1, PAR-1] the basis of a separation certificate reads the facts each
/// pair of accesses is judged under, so a step is redundant where the
/// branches the iterations take already keep the accesses apart; without the
/// step the certificate holds.
#[test]
fn a_step_beside_branches_that_separate_makes_the_certificate_redundant() {
    let (apart, report) = certified(BRANCH_APART, "pull");
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
        panic!("the certificate is rejected: {apart:?}: {report}");
    };
    assert!(matches!(payload.condition, Condition::Redundant), "{payload:?}");
    let without = BRANCH_APART.replace("      use same(i);\n", "");
    assert_ne!(without, BRANCH_APART);
    let (apart, report) = certified(&without, "pull");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

/// [PAR-3] a failure while a certificate with steps is judged in the state
/// of its own is that certificate's gap, and no failure of the function's
/// other judgments. `stepped` returns the verdict itself, not a `Result`, so
/// the failure cannot be passed on from it; no function the corpus holds
/// makes that state fail where the permission's own state does not, so the
/// failure is tested at the conversion.
#[test]
fn a_failure_of_the_state_of_a_certificate_is_its_gap() {
    assert_eq!(contained(Ok(Apart::Holds)), Apart::Holds);
    assert_eq!(
        contained(Err(StateFailure("a counted loop's header carries no binder".to_owned()))),
        Apart::Gap("a counted loop's header carries no binder".to_owned())
    );
}

fn site(at: u32, kind: AccessKind) -> AccessSite {
    AccessSite {
        node: NodePath { components: vec![at] },
        kind,
    }
}

fn overlapping(disposition: Disposition) -> Overlapping {
    Overlapping {
        first: site(1, AccessKind::Write),
        second: site(2, AccessKind::Read),
        disposition,
    }
}

fn redundant() -> Rejection {
    Rejection::Prf1(Prf1 {
        node: NodePath { components: vec![0] },
        step: None,
        condition: Condition::Redundant,
        derivation: None,
        repair: Vec::new(),
    })
}

fn too_many() -> Rejection {
    Rejection::Prf1(Prf1 {
        node: NodePath { components: vec![0] },
        step: Some("use same(i);".to_owned()),
        condition: Condition::Count { steps: 4097 },
        derivation: None,
        repair: Vec::new(),
    })
}

/// [PRF-1, PAR-3] where a source could not form a fact the state holds fewer
/// facts than the function's: a rejection that reads no fact stands, a
/// compiler gap is a gap, and what a further fact could change, whether the
/// certificate holds, is redundant or leaves a pair overlapping, is unproved.
/// With every fact formed the checker's outcomes are the verdicts.
#[test]
fn a_fact_not_formed_leaves_what_a_fact_could_change_unproved() {
    let node = NodePath { components: vec![9] };
    let pair = overlapping(Disposition::Open);
    let not_derived = || {
        certificate::Outcome::TargetNotDerived(Judged {
            outcome: derive::Outcome::Open { undecided: Vec::new() },
            residual: Vec::new(),
            endpoint: None,
            conclusion: None,
        })
    };
    let settle = |outcome, unformed: Option<&str>| {
        settled(outcome, unformed.map(str::to_owned), (&node, Some(pair.clone()), false))
    };
    assert_eq!(settle(certificate::Outcome::Holds, None), Apart::Holds);
    assert_eq!(settle(certificate::Outcome::Rejected(redundant()), None), Apart::Rejected(redundant()));
    assert_eq!(
        settle(not_derived(), None),
        Apart::Rejects { at: node.clone(), overlapping: pair.clone(), refuted: false }
    );
    let missing = Some("a requirement's relation does not form");
    for outcome in [certificate::Outcome::Holds, certificate::Outcome::Rejected(redundant()), not_derived()] {
        assert_eq!(
            settle(outcome.clone(), missing),
            Apart::Unproved("a requirement's relation does not form".to_owned()),
            "{outcome:?}"
        );
    }
    assert_eq!(settle(certificate::Outcome::Rejected(too_many()), missing), Apart::Rejected(too_many()));
    assert_eq!(
        settle(certificate::Outcome::Unsupported { stage: certificate::Stage::Derivation, why: "a gap".to_owned() }, missing),
        Apart::Gap("a gap".to_owned())
    );
    assert_eq!(
        settle(certificate::Outcome::Unsupported { stage: certificate::Stage::Derivation, why: "a gap".to_owned() }, None),
        Apart::Gap("a gap".to_owned())
    );
}

/// `BOUNDED_APART` over two more parameters whose requirement is a product of
/// two non-constants, which a relation does not state [REL-2]: the fact
/// source cannot form it, as the function's other requirements are formed.
fn unformed(source: &str) -> String {
    let widened = source
        .replace("out: &[u64]) -> result", "out: &[u64], p: u64, q: u64) -> result")
        .replace("  requires pos^.len == out^.len;\n", "  requires pos^.len == out^.len;\n  requires p * q <= out^.len;\n");
    assert_ne!(widened, source);
    widened
}

/// [PRF-1, PAR-3] a function with a requirement its fact source cannot form
/// leaves the certificate that holds without it unproved, and a repeated step
/// of the same function still rejects, since no further fact undoes a
/// repetition.
#[test]
fn a_requirement_the_sources_cannot_form_leaves_a_holding_certificate_unproved() {
    let (apart, report) = certified(BOUNDED_APART, "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "without the requirement: {report}");
    let (apart, report) = certified(&unformed(BOUNDED_APART), "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Unproved(_))), "{apart:?}: {report}");
    let repeated = unformed(&bounded_with("      use inv(i);\n      use inv(i);\n      use inv(j);\n"));
    let (apart, report) = certified(&repeated, "scatter_bounded");
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &apart else {
        panic!("a repeated step still rejects: {apart:?}: {report}");
    };
    assert!(matches!(payload.condition, Condition::Repeated { .. }), "{payload:?}");
}

/// The source of a new case of the draft (`tests/conformance/next/cases`).
fn next_case(name: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/cases")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{} reads: {error}", path.display()))
}

/// The draft's new permission cases (`tests/conformance/next/cases`), with
/// the permissions `research/investigations/spec-redesign/T7-TARGETS.md`
/// states: each `par2-run-` loop granted or not, and each `par3-`
/// certificate held or rejected.
#[test]
fn the_drafts_permission_cases_get_their_stated_permissions() {
    let loops = |name: &str, functions: &[&str]| {
        let (_, groups) = judged(&next_case(name));
        let records = concrete_of(groups);
        functions
            .iter()
            .map(|function| {
                let counted = only_loop(&records, function);
                (
                    kind(&counted.verdict),
                    counted.cells.len(),
                    counted.apart.clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    let natural = loops("par2-run-sum-counts-natural.wf", &["sum_scalars", "sum_fields"]);
    assert_eq!(natural, [("granted".to_owned(), 3, None), ("granted".to_owned(), 3, None)]);
    let another = loops("par2-run-sum-counts-reads-another-accumulator.wf", &["sum_scalars", "sum_fields"]);
    assert!(another.iter().all(|(verdict, _, _)| verdict != "granted"), "{another:?}");
    let fragments = loops("par2-run-emit-fragments-natural.wf", &["emit_fragments"]);
    assert_eq!(fragments, [("Refuted".to_owned(), 0, None)]);
    let previous = loops("par2-run-emit-fragments-reads-the-previous-slot.wf", &["emit_fragments"]);
    assert!(previous.iter().all(|(verdict, _, _)| verdict != "granted"), "{previous:?}");
    let ordered = loops("par3-pos-certificate-over-ordered-runs.wf", &["align_lines"]);
    assert_eq!(ordered, [("granted".to_owned(), 0, Some(Apart::Holds))]);
    let sorted = loops("par3-neg-certificate-over-sorted-starts.wf", &["align_lines"]);
    assert!(matches!(&sorted[..], [(_, _, Some(Apart::Rejects { .. }))]), "{sorted:?}");
}

/// [PRF-1, PRF-2, PAR-3] the one-object share2 case (`tests/conformance/next/
/// cases`) writes a step on its generic function's requirement. The loop
/// writes nothing, so its certificate is redundant, which is judged once, for
/// the written body [FN-2]. At the `Bool` instance the requirement is inactive
/// [REL-3]: the step states nothing and the certificate holds. The verdicts
/// are read here from the new permission, which no other comparison reaches.
#[test]
fn the_drafts_share2_certificate_is_judged_as_written() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/cases/share2-pos-binding-named-only-in-inactive-apart-use-one-object.wf");
    let source = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{} reads: {error}", path.display()));
    let (_, groups) = judged(&source);
    let (concrete, symbolic): (Vec<_>, Vec<_>) = groups.into_iter().partition(|group| group.old.is_some());
    let records = concrete_of(concrete);
    let counted = only_loop(&records, "probe");
    assert_eq!(counted.apart, Some(Apart::Holds), "{}", report(&records, "probe"));
    let records = symbolic.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
    let counted = only_loop(&records, "probe");
    let Some(Apart::Rejected(Rejection::Prf1(payload))) = &counted.apart else {
        panic!("{:?}\n{}", counted.apart, report(&records, "probe"));
    };
    assert_eq!(payload.condition, Condition::Redundant, "{payload:?}");
}

/// [PRF-1, PAR-3, DER-1] the share2 case whose separation certificate is
/// needed (`tests/conformance/next/cases`): for the written body, without
/// either step on `inv` the pair of writes is left overlapping, the automatic
/// instances included. The active checker refuses the case at the written
/// body, since its range judgment forgets every location at an atomic
/// statement, so no concrete instance is made.
#[test]
fn the_share2_apart_case_needs_its_written_instances() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/cases/share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object.wf");
    let source = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{} reads: {error}", path.display()));
    let verdict = |source: &str| {
        let (outcome, groups) = judged(source);
        let records = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
        assert!(records.iter().any(|record| record.function == "scatter"), "scatter is judged: {outcome}");
        let counted = only_loop(&records, "scatter");
        (counted.apart.clone(), format!("{outcome}\n{}", report(&records, "scatter")))
    };
    for step in ["        use inv(i);\n", "        use inv(j);\n"] {
        let without = source.replace(step, "");
        assert_ne!(without, source);
        let (apart, report) = verdict(&without);
        assert!(matches!(apart, Some(Apart::Rejects { refuted: false, .. })), "{apart:?}\n{report}");
    }
}

/// [PRF-1, REL-3, PAR-3] a separation certificate whose steps on `inv` are
/// needed and whose other step names a requirement inactive at `Bool`: it
/// holds for the written body and at the `Bool` instance, where that step
/// states nothing.
#[test]
fn an_inactive_step_leaves_a_needed_separation_certificate_holding() {
    let generic = |steps: &str| {
        let function = bounded_with(steps)
            .replacen("fn scatter_bounded(", "fn scatter_bounded<T: copy>(value: T, ", 1)
            .replacen(
                "\n} {\n",
                "\n  requires forall reflexive(q in 0_u64..1_u64): value <= value;\n} {\n",
                1,
            );
        let (header, _) = BOUNDED_APART.split_once("} {\n").expect("the contract ends before the body");
        let caller = header.replacen("fn scatter_bounded(", "fn caller(flag: Bool, ", 1);
        format!(
            "{function}\n{caller}}} {{\n  scatter_bounded::<Bool>(value: flag, order: order, twin: twin, mirror: mirror, pos: pos, out: out);\n  return unit;\n}}\n{MAIN}"
        )
    };
    let (outcome, groups) = judged(&generic(&format!("{BOUNDED_STEPS}      use reflexive(0_u64);\n")));
    assert_eq!(outcome, "accepted", "the fixture is accepted");
    let (concrete, symbolic): (Vec<_>, Vec<_>) = groups.into_iter().partition(|group| group.old.is_some());
    for groups in [concrete, symbolic] {
        let records = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
        let counted = only_loop(&records, "scatter_bounded");
        assert_eq!(counted.apart, Some(Apart::Holds), "{}", report(&records, "scatter_bounded"));
    }
}

/// [PRF-1, REL-3, PAR-3] a separation certificate whose needed steps name a
/// requirement on elements of the type parameter: at `u64` it holds, and at
/// `Bool`, where the requirement compares a truth value with an integer and
/// is inactive, the steps state nothing and the pair is left overlapping,
/// unproved and no gap of the compiler.
#[test]
fn a_separation_certificate_that_needs_an_inactive_step_leaves_the_pair_unproved() {
    let source = |argument: &str| {
        let function = BOUNDED_APART.replacen("fn scatter_bounded(", "fn scatter_bounded<T: copy>(", 1).replacen(
            "pos: &[u64]",
            "pos: &[T]",
            1,
        );
        let (header, _) = BOUNDED_APART.split_once("} {\n").expect("the contract ends before the body");
        let caller = header
            .replacen("fn scatter_bounded(", "fn caller(", 1)
            .replacen("pos: &[u64]", &format!("pos: &[{argument}]"), 1);
        let caller = if argument == "u64" {
            caller
        } else {
            let start = caller.find("  requires forall inv(").expect("the requirement on pos");
            caller[..start].to_owned()
        };
        format!(
            "{function}\n{caller}}} {{\n  scatter_bounded::<{argument}>(order: order, twin: twin, mirror: mirror, pos: pos, out: out);\n  return unit;\n}}\n{MAIN}"
        )
    };
    let verdict = |argument: &str| {
        let (outcome, groups) = judged(&source(argument));
        let records = concrete_of(groups);
        assert!(!records.is_empty(), "the concrete instances are judged: {outcome}");
        let counted = only_loop(&records, "scatter_bounded");
        (counted.apart.clone(), format!("{outcome}\n{}", report(&records, "scatter_bounded")))
    };
    let (apart, report) = verdict("u64");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
    let (apart, report) = verdict("Bool");
    assert!(matches!(apart, Some(Apart::Rejects { refuted: false, .. })), "{apart:?}\n{report}");
}

/// [PAR-1, PAR-4] a read is part of a pair of accumulating accesses of one
/// cell only where its value reaches that cell's accumulating writes: the
/// first statement reads `y` and writes `x`, and the second accumulates `y`.
/// Both bindings hold `seed`, so by value equality the first statement's
/// write accumulates `x` from the value it read from `y`; but its read of `y`
/// reaches no write of `y`, so `y` is no cell the first member accumulates
/// [PAR-4, "every other access of a member to an accumulated cell"], and the
/// read and the second statement's write of `y` are one path, not disjoint
/// [PAR-1]. In order `x` ends at `seed + 1`; with the second statement first
/// it would end at `seed + 6`. The function returns a constant so that no
/// later use names the two statements' values.
#[test]
fn a_read_whose_value_another_cell_accumulates_is_not_an_accumulation_of_its_own_cell() {
    let functions = concrete(
        "fn crossed(seed: u64) -> result: u64 pure {\n  let x = seed;\n  let y = seed;\n  set x = y +wrap 1_u64;\n  set y = y +wrap 5_u64;\n  return 0_u64;\n}\n",
    );
    let (record, permissions) = function(&functions, "crossed");
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).contains("set x = y +wrap 1_u64;"))
        .unwrap_or_else(|| panic!("the pair of the two `set` statements is judged:\n{}", report(&functions, "crossed")));
    assert!(
        record.spell(&pair.second).contains("set y = y +wrap 5_u64;"),
        "{}",
        report(&functions, "crossed")
    );
    assert_ne!(
        kind(&pair.verdict),
        "granted",
        "the read of `y` and the write of `y` overlap:\n{}",
        report(&functions, "crossed")
    );
}

const CALLED_APART: &str = "\nfn reduce(filters: &Array<u8, 4>) -> result: unit writes(filters) {\n  for (\n    row in 0_u64..4_u64,\n    apart(i, j) {\n    }\n  ) {\n    mark(flags: filters, bits: 3_u8);\n  }\n  return unit;\n}\n";

/// [PAR-3, PAR-2] a certificate's obligation counts a pair as accumulating
/// only where the reads and writes of its accumulation lie in the loop body
/// itself, so a call's accesses are its declared row and the callee's body
/// does not bear on the verdict [PAR-3]: the two iterations' calls of `mark`
/// write `filters` whole, which rejects the certificate with that pair as a
/// refuted overlap. The loop's permission [PAR-2] reads the callee's body
/// [PAR-4] and is granted, accumulating `filters` by `ior`. The array is a
/// parameter, so the function calls nothing that states a postcondition and
/// the certificate is posed.
#[test]
fn a_certificate_counts_no_accumulation_through_a_call() {
    let (_, groups) = judged(&format!("{MARK_HELPER}{CALLED_APART}{MAIN}"));
    let functions = concrete_of(groups);
    let (record, _) = function(&functions, "reduce");
    let counted = only_loop(&functions, "reduce");
    assert_eq!(kind(&counted.verdict), "granted", "{}", report(&functions, "reduce"));
    assert!(
        counted.cells.iter().any(|cell| cell.accumulation == Accumulation::Row("ior")),
        "{counted:?}"
    );
    let Some(Apart::Rejects { overlapping, refuted, .. }) = &counted.apart else {
        panic!("the certificate rejects: {}", report(&functions, "reduce"));
    };
    let rejected = payload(overlapping, |node| record.spell(node));
    assert!(
        record.spell(&overlapping.first.node).contains("mark(flags: filters, bits: 3_u8)")
            && record.spell(&overlapping.second.node).contains("mark(flags: filters, bits: 3_u8)"),
        "{}",
        rejected.pair
    );
    assert_eq!((overlapping.disposition, *refuted), (Disposition::Refuted, true), "{}", rejected.pair);
}

const ENDLESS_APART: &str = "fn spin(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^.inner[k] = k;\n      loop {\n        continue;\n      }\n    }\n  }\n  return unit;\n}\n";

/// [PAR-3, PAR-2] a certificate is a required obligation that holds or
/// rejects for any two distinct values of the binder within the range,
/// whether or not an iteration reaches its continuation [PAR-2: "when one
/// iteration does not reach its continuation"]: this loop's body writes the
/// element at its own index and then never completes, so no backedge returns
/// to the loop's test, and its two iterations' writes `cells^.inner[i]` and
/// `cells^.inner[j]` are disjoint. The certificate holds; the function's
/// judgment does not fail.
#[test]
fn a_certificate_on_a_loop_whose_body_never_completes_holds() {
    let (_, groups) = judged(&format!("{ENDLESS_APART}{MAIN}"));
    let functions = concrete_of(groups);
    let counted = only_loop(&functions, "spin");
    assert_eq!(counted.apart, Some(Apart::Holds), "{}", report(&functions, "spin"));
}

const ENDLESS_SLOTS: &str = "fn own_slot(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (k in 0_u64..4_u64) {\n      set cells^.inner[k] = k;\n      loop {\n        continue;\n      }\n    }\n  }\n  return unit;\n}\n\nfn first_slot(cells: &Box<Array<u64>>) -> result: unit writes(cells) {\n  if 4_u64 <= cells^.inner.len {\n    for (\n      k in 0_u64..4_u64,\n      apart(i, j) {\n      }\n    ) {\n      set cells^.inner[0_u64] = k;\n      loop {\n        continue;\n      }\n    }\n  }\n  return unit;\n}\n";

/// [PAR-2, PAR-3] two iterations of a loop no backedge returns to are judged
/// with each iteration's binder its own, though in order the binder only
/// ever holds the value it starts at: the iterations' writes at their own
/// index are apart, so the loop is granted, while the writes at the constant
/// the binder starts at are one place in both, so the loop is refused and
/// its certificate rejects with that pair refuted.
#[test]
fn a_loop_whose_body_never_completes_names_its_binder_apart_from_the_value_it_starts_at() {
    let (_, groups) = judged(&format!("{ENDLESS_SLOTS}{MAIN}"));
    let functions = concrete_of(groups);
    let own = only_loop(&functions, "own_slot");
    assert_eq!(
        (kind(&own.verdict), &own.apart),
        ("granted".to_owned(), &None),
        "{}",
        report(&functions, "own_slot")
    );
    let first = only_loop(&functions, "first_slot");
    assert_eq!(kind(&first.verdict), "Refuted", "{}", report(&functions, "first_slot"));
    assert!(
        matches!(
            &first.apart,
            Some(Apart::Rejects { overlapping, refuted: true, .. }) if overlapping.disposition == Disposition::Refuted
        ),
        "{}",
        report(&functions, "first_slot")
    );
}

const MARK_THEN_OVERWRITE_HELPER: &str = "fn mark(flags: &Array<u8, 4>, bits: u8) -> result: unit writes(flags) {\n  let old = flags^[0_u64];\n  let next = ior(old, bits);\n  set flags^[0_u64] = next;\n  let other = &flags^[1_u64];\n  set other^ = bits;\n  return unit;\n}\n";

/// [PAR-4] a call's accumulation reads every access of the callee's body to
/// the parameter's referent, one made through a reference variable the
/// callee forms included: `mark` accumulates element 0 by `ior` and then
/// overwrites element 1 through `other`, so it accumulates no cell, and the
/// caller's iterations' calls, each writing `filters` by `mark`'s row, meet.
#[test]
fn a_callee_write_through_its_own_reference_variable_removes_the_calls_accumulation() {
    let functions = concrete(&format!("{MARK_THEN_OVERWRITE_HELPER}{ROWS}"));
    let counted = only_loop(&functions, "reduce");
    assert_eq!(
        (kind(&counted.verdict), counted.cells.len()),
        ("Refuted".to_owned(), 0),
        "{}",
        report(&functions, "reduce")
    );
}

// ---------------------------------------------------------------------------
// Adversarial cases of the judgment of a certificate with steps [PAR-3,
// PRF-1, PRF-2]. Each states the verdict the draft's rules give, read from the
// rules and the program, and not from what the judgment answers.
// ---------------------------------------------------------------------------

/// Every counted loop's certificate verdict of `function` in `items`, in
/// source order, and the permission report.
fn certificates(items: &str, name: &str) -> (Vec<Option<Apart>>, String) {
    let (outcome, groups) = judged(&format!("{items}{MAIN}"));
    let functions = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
    let (_, permissions) = function(&functions, name);
    let mut loops = permissions.loops.clone();
    loops.sort_by_key(|counted| counted.node.components.clone());
    (
        loops.into_iter().map(|counted| counted.apart).collect(),
        format!("the active checker's outcome is {outcome}:\n{}", report(&functions, name)),
    )
}

/// `BOUNDED_APART` with the one loop it holds written twice, each with its own
/// steps.
fn two_loops(first: &str, second: &str) -> String {
    let (header, rest) = BOUNDED_APART.split_once("  for (\n").expect("the fixture has a loop");
    let (_, footer) = rest.split_once("  return unit;\n").expect("the fixture returns");
    let each = |steps: &str| {
        format!(
            "  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n{steps}    }}\n  ) {{\n    let e = mirror^[k];\n    if e < out^.len {{\n      set out^[e] = k;\n    }}\n  }}\n"
        )
    };
    format!("{header}{}{}  return unit;\n{footer}", each(first), each(second))
}

/// `BOUNDED_APART` with no requirement that bounds `mirror`, and with `inv`
/// stated of the elements within `pos`, which `relation` places beside `out`.
fn guarded_by_pos(relation: &str) -> String {
    let source = BOUNDED_APART
        .replace("  requires forall bounded(k in 0_u64..mirror^.len): mirror^[k] < out^.len;\n", "")
        .replace("requires pos^.len == out^.len;", &format!("requires pos^.len {relation} out^.len;"))
        .replace("when order^[k] < out^.len: pos", "when order^[k] < pos^.len: pos");
    assert!(!source.contains("bounded(k") && source.contains("when order^[k] < pos^.len"), "{source}");
    source
}

/// [PAR-1, PAR-3, PRF-2] an instance asserts its conclusion only where its
/// guard holds. The branch `if e < out^.len` gives the guard `order^[k] <
/// pos^.len` of `inv` where `pos` is as long as `out`, and does not where
/// `pos` may be shorter: two iterations may then write one element beyond
/// `pos`, and the pair stays overlapping.
#[test]
fn an_instance_whose_guard_is_not_known_separates_nothing() {
    let (apart, report) = certified(&guarded_by_pos("=="), "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "the branch gives the guard: {report}");
    let (apart, report) = certified(&guarded_by_pos("<="), "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { refuted: false, .. })), "{apart:?}: {report}");
}

/// [PRF-1] only the certificate as a whole is redundant, and no step beside
/// the ones the target needs is rejected for that: an instance at a constant
/// states a fact the problem may use or not.
#[test]
fn a_step_beside_the_needed_ones_leaves_the_certificate_holding() {
    let (apart, report) = certified(&bounded_with("      use inv(i);\n      use inv(j);\n      use inv(0_u64);\n"), "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

/// [PAR-3] the obligation names two iterations, i and j, and the instance of
/// each is needed: leaving out either one leaves the writes overlapping.
#[test]
fn each_of_the_two_iterations_needs_its_own_instance() {
    for steps in ["      use inv(i);\n", "      use inv(j);\n"] {
        let (apart, report) = certified(&bounded_with(steps), "scatter_bounded");
        assert!(matches!(apart, Some(Apart::Rejects { refuted: false, .. })), "{steps:?}: {apart:?}: {report}");
    }
}

/// [PRF-2] an instance at a value that is neither iteration states a fact no
/// iteration's write is related to: a local value, the length, or the other
/// instance repeated for the missing iteration separate nothing.
#[test]
fn instances_at_values_other_than_the_iterations_separate_nothing() {
    for steps in [
        "      use inv(i);\n      use inv(count);\n",
        "      use inv(count);\n      use inv(j);\n",
        "      use inv(order^.len);\n      use inv(j);\n",
    ] {
        let (apart, report) = certified(&bounded_with(steps), "scatter_bounded");
        assert!(matches!(apart, Some(Apart::Rejects { .. })), "{steps:?}: {apart:?}: {report}");
    }
}

/// [PRF-2] `unique(j, i)` is the instance `unique(i, j)` names with the
/// iterations the other way round, and separates them just the same.
#[test]
fn the_values_of_a_step_name_the_iterations_in_order() {
    let swapped = UNIQUE_APART.replace("use unique(i, j);", "use unique(j, i);");
    let (apart, report) = certified(&swapped, "distinct_slots");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

/// [PRF-1, PRF-2] the relation a step adds to the problem is the instance of
/// its fact: a fact that holds of every array, here `p < a^.len` for two
/// positions in range whatever the elements, separates no two iterations, so a
/// certificate whose steps state only it leaves the writes overlapping, for
/// the array `[0, 0]` and one slot satisfies every requirement.
#[test]
fn an_instance_of_a_fact_that_says_nothing_of_the_elements_separates_nothing() {
    let loose = UNIQUE_APART
        .replace("unique(p in 0_u64..a^.len, q in 0_u64..a^.len) when a^[p] == a^[q]: p == q;", "loose(p in 0_u64..a^.len, q in 0_u64..a^.len) when a^[p] == a^[q]: p < a^.len;")
        .replace("use unique(i, j);", "use loose(i, j);");
    assert_ne!(loose, UNIQUE_APART);
    let (apart, report) = certified(&loose, "distinct_slots");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// [PAR-3] each loop's certificate is judged with its own steps: of two loops
/// in one function one holds with its steps and the other rejects with the
/// instance of one iteration missing, whichever of them is written first.
#[test]
fn two_certificates_of_one_function_are_judged_each_with_its_own_steps() {
    let full = BOUNDED_STEPS;
    let missing = "      use inv(i);\n";
    let wrong = "      use inv(0_u64);\n      use inv(1_u64);\n";
    for (first, second, expected) in [
        (full, missing, ["Holds", "Rejects"]),
        (missing, full, ["Rejects", "Holds"]),
        (wrong, full, ["Rejects", "Holds"]),
        (full, wrong, ["Holds", "Rejects"]),
        (full, full, ["Holds", "Holds"]),
    ] {
        let (verdicts, report) = certificates(&two_loops(first, second), "scatter_bounded");
        let named = verdicts
            .iter()
            .map(|apart| match apart {
                Some(Apart::Holds) => "Holds".to_owned(),
                Some(Apart::Rejects { .. }) => "Rejects".to_owned(),
                other => format!("{other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(named, expected, "the first has {first:?} and the second {second:?}: {report}");
    }
}

/// [PAR-3, PAR-4] a cell written by a value that differs between iterations is
/// no accumulation: with every instance of the steps given, the pair of its
/// writes of the two iterations still leaves the certificate rejecting.
#[test]
fn a_plain_write_of_a_local_keeps_a_certificate_with_steps_rejecting() {
    let plain = BOUNDED_APART
        .replace("-> result: unit reads(mirror)", "-> result: u64 reads(mirror)")
        .replace("  let count = mirror^.len;\n", "  let count = mirror^.len;\n  let sum = 0_u64;\n")
        .replace("    let e = mirror^[k];\n", "    set sum = k;\n    let e = mirror^[k];\n")
        .replace("  return unit;\n", "  return sum;\n");
    assert_ne!(plain, BOUNDED_APART);
    let (apart, report) = certified(&plain, "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// [PAR-4] a read of the accumulated cell whose value reaches a write that is
/// no accumulation of it is no part of an accumulating pair: the pair of that
/// read and the cell's write of another iteration stays overlapping.
#[test]
fn a_read_of_an_accumulated_cell_reaching_another_write_keeps_a_certificate_with_steps_rejecting() {
    let leaked = BOUNDED_APART
        .replace("-> result: unit reads(mirror)", "-> result: u64 reads(mirror)")
        .replace("  let count = mirror^.len;\n", "  let count = mirror^.len;\n  let sum = 0_u64;\n")
        .replace(
            "    let e = mirror^[k];\n",
            "    let seen = sum;\n    set sum = sum +wrap k;\n    let e = mirror^[k];\n",
        )
        .replace("      set out^[e] = k;\n", "      set out^[e] = seen;\n")
        .replace("  return unit;\n", "  return sum;\n");
    assert_ne!(leaked, BOUNDED_APART);
    let (apart, report) = certified(&leaked, "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// [PAR-3, STATE-5] a loop whose body never completes has no backedge, and its
/// binder still holds a value of its own at the header, so the certificate with
/// steps holds where its steps separate the writes and rejects where one is
/// missing.
#[test]
fn a_certificate_with_steps_on_a_loop_whose_body_never_completes_is_judged_as_any_other() {
    let endless = |source: &str| {
        source.replace("      set out^[e] = k;\n    }\n  }\n", "      set out^[e] = k;\n    }\n    loop {\n      continue;\n    }\n  }\n")
    };
    let held = endless(BOUNDED_APART);
    assert_ne!(held, BOUNDED_APART);
    let (apart, report) = certified(&held, "scatter_bounded");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
    let (apart, report) = certified(&endless(&bounded_with("      use inv(i);\n")), "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// [PAR-3] a counted loop inside another is judged on its own: its certificate
/// holds with its steps and rejects without one of them, as it does outside the
/// outer loop, and the outer loop carries no certificate of its own.
#[test]
fn a_certificate_with_steps_on_a_loop_inside_a_loop_is_judged_on_its_own() {
    let nested = |source: &str| {
        let (header, rest) = source.split_once("  for (\n").expect("the fixture has a loop");
        let (inner, footer) = rest.split_once("  return unit;\n").expect("the fixture returns");
        let inner = format!("  for (\n{inner}")
            .lines()
            .map(|line| format!("  {line}\n"))
            .collect::<String>();
        format!("{header}  for (r in 0_u64..2_u64) {{\n{inner}  }}\n  return unit;\n{footer}")
    };
    let held = nested(BOUNDED_APART);
    assert_ne!(held, BOUNDED_APART);
    let (verdicts, report) = certificates(&held, "scatter_bounded");
    let apart = verdicts.iter().flatten().collect::<Vec<_>>();
    assert_eq!(apart.len(), 1, "one loop carries a certificate: {verdicts:?}: {report}");
    assert_eq!(apart[0], &Apart::Holds, "{report}");
    let (verdicts, report) = certificates(&nested(&bounded_with("      use inv(i);\n")), "scatter_bounded");
    let apart = verdicts.iter().flatten().collect::<Vec<_>>();
    assert_eq!(apart.len(), 1, "one loop carries a certificate: {verdicts:?}: {report}");
    assert!(matches!(apart[0], Apart::Rejects { .. }), "{apart:?}: {report}");
}

/// [PAR-3] a certificate without steps is judged with the function's facts as
/// one with steps is, and rejects where they leave a pair overlapping: the
/// certificate of `BOUNDED_APART` needs its steps.
#[test]
fn a_certificate_without_steps_is_judged_with_the_functions_facts() {
    let (apart, report) = certified(&bounded_with(""), "scatter_bounded");
    assert!(matches!(apart, Some(Apart::Rejects { refuted: false, .. })), "{apart:?}: {report}");
}

/// The core of `range5-pos-scatter-through-left-inverse`: `inv` tells two
/// iterations' elements apart only where each lies within `out`, which its
/// own branch says.
const GUARDED_SCATTER: &str = "fn guarded_scatter(order: &[u64], pos: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {\n  requires pos^.len == out^.len;\n  requires forall inv(k in 0_u64..order^.len) when order^[k] < out^.len: pos^[order^[k]] == k;\n} {\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n    }\n  ) {\n    let e = order^[k];\n    if e < out^.len {\n      set out^[e] = k;\n    }\n  }\n  return unit;\n}\n";

/// [PAR-2, PAR-3] a holding certificate establishes the disjointness the
/// loop's permission asks for, so the permission is granted with it. One
/// that rejects grants nothing, and a loop an iteration of which may leave it
/// has no permission whatever its certificate says.
#[test]
fn a_holding_certificate_grants_its_loops_accesses() {
    let verdicts = |source: &str| {
        let (_, groups) = judged(&format!("{source}{MAIN}"));
        let functions = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
        let counted = only_loop(&functions, "guarded_scatter");
        (kind(&counted.verdict), counted.apart.clone(), report(&functions, "guarded_scatter"))
    };
    let (permission, apart, shown) = verdicts(GUARDED_SCATTER);
    assert_eq!((permission.as_str(), apart), ("granted", Some(Apart::Holds)), "{shown}");

    let apart_unknown = GUARDED_SCATTER.replace("  requires forall inv(k in 0_u64..order^.len) when order^[k] < out^.len: pos^[order^[k]] == k;\n", "");
    assert_ne!(apart_unknown, GUARDED_SCATTER);
    let (permission, apart, shown) = verdicts(&apart_unknown);
    assert_eq!(permission, "Open", "{shown}");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{shown}");

    let leaving = GUARDED_SCATTER.replace("    let e = order^[k];\n", "    if k == 7_u64 {\n      return unit;\n    }\n    let e = order^[k];\n");
    assert_ne!(leaving, GUARDED_SCATTER);
    let (permission, apart, shown) = verdicts(&leaving);
    assert_eq!((permission.as_str(), apart), ("Leaves", Some(Apart::Holds)), "{shown}");
}

/// `KEPT_INDEX_APART` after a statement that copies the second element of
/// `idx` over the first: the loop then reads an `idx` that holds one slot twice.
const COPIED_INDEX_APART: &str = "fn copy_scatter(idx: &[u64], pos: &[u64], out: &[u64]) -> result: unit writes(idx), writes(out) contract {\n  requires 2_u64 <= idx^.len;\n  requires pos^.len == out^.len;\n  requires forall bounded(k in 0_u64..idx^.len): idx^[k] < out^.len;\n  requires forall inv(k in 0_u64..idx^.len) when idx^[k] < out^.len: pos^[idx^[k]] == k;\n} {\n  set idx^[0_u64] = idx^[1_u64];\n  let count = idx^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n      use inv(i);\n      use inv(j);\n    }\n  ) {\n    let e = idx^[k];\n    set out^[e] = k;\n  }\n  return unit;\n}\n";

/// [PRF-1, STATE-1] a step reads the storage in the loop's entering state: the
/// instances of `inv` are about the `idx` the function was entered with, and
/// the statement before the loop gives the iterations 0 and 1 one slot to write,
/// so no step separates them. The certificate holds only if a step is read at
/// a version that is not the one the loop reads; the new checker rejects it
/// as the active checker does.
#[test]
fn a_write_before_the_loop_leaves_the_steps_unable_to_separate_what_it_reads() {
    let (apart, report) = certified(COPIED_INDEX_APART, "copy_scatter");
    // The active checker rejects the program at this certificate too (RANGE-5,
    // an undischarged `apart`), so the two checkers agree.
    assert!(report.contains("UndischargedApart"), "the active checker rejects the certificate: {report}");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}: {report}");
}

/// The accesses of the active checker's footprints of `name` that its access
/// list does not cover, each with its statement.
fn uncovered(functions: &[FunctionRecord], name: &str) -> Vec<String> {
    let (record, _) = function(functions, name);
    let coverage = record
        .coverage
        .as_ref()
        .unwrap_or_else(|| panic!("{name}'s footprints were recorded"))
        .as_ref()
        .unwrap_or_else(|failure| panic!("{name}'s access list forms: {}", failure.0));
    assert!(coverage.covered > 0, "{name} has accesses to cover");
    coverage
        .missing
        .iter()
        .map(|missing| format!("{} {}", missing.access, record.spell(&missing.statement)))
        .collect()
}

/// A loop that writes `flags^[i]` and then matches the flag `scrutinee`
/// names after `binding`.
fn matching_loop(binding: &str, scrutinee: &str) -> String {
    format!(
        "enum Flag {{\n  Off();\n  On();\n}}\n\nfn probe(flags: &Array<Flag, 5>, out: &Array<u64, 5>) -> result: unit writes(flags), writes(out) {{\n  for (i in 0_u64..4_u64) {{\n    set flags^[i] = Flag::On();\n{binding}    match {scrutinee} {{\n      Off() => {{\n        set out^[i] = i;\n      }}\n      On() => {{\n        set out^[i] = i +wrap 1_u64;\n      }}\n    }}\n  }}\n  return unit;\n}}\n"
    )
}

/// [PAR-2, GRAM-13, REF-1] a `match` on a reference reads the tag of the
/// place the reference names, so an iteration that matches an element another
/// iteration writes is not apart from it, whether the reference is written
/// out or held by a variable; matching the iteration's own element is.
#[test]
fn a_match_on_a_reference_reads_the_tag_of_its_referent() {
    let element = |at: &str| format!("    let selected = &flags^[{at}];\n");
    for (binding, scrutinee, granted) in [
        (element("0_u64"), "&selected^", false),
        (format!("    let next = i + 1_u64;\n{}", element("next")), "&selected^", false),
        (String::new(), "&flags^[0_u64]", false),
        (element("i"), "&selected^", true),
        (String::new(), "&flags^[i]", true),
    ] {
        let functions = concrete(&matching_loop(&binding, scrutinee));
        let verdict = kind(&only_loop(&functions, "probe").verdict);
        assert_eq!(
            verdict == "granted",
            granted,
            "{binding}{scrutinee}: {}",
            report(&functions, "probe")
        );
        assert_eq!(uncovered(&functions, "probe"), Vec::<String>::new(), "{binding}{scrutinee}");
    }
}

/// [PAR-1, REF-1] a use through a reference variable reads the variable,
/// which a `set` that rebinds it writes: the two cannot change order. Two
/// uses through one unchanged variable stay apart where their places are.
#[test]
fn a_use_through_a_reference_variable_reads_the_variable() {
    let functions = concrete(
        "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nfn written(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {\n  let p = &a^;\n  set p^ = 3_u64;\n  set p = &b^;\n  set p^ = 1_u64;\n  return unit;\n}\n\nfn loaded(a: &u64, b: &u64) -> result: u64 reads(a), reads(b) {\n  let p = &a^;\n  let before = p^;\n  set p = &b^;\n  let after = p^;\n  return before +wrap after;\n}\n\nfn borrowed(a: &u64, b: &u64) -> result: u64 reads(a), reads(b) {\n  let p = &a^;\n  let before = p^;\n  set p = &b^;\n  let q = &p^;\n  return before +wrap q^;\n}\n\nfn kept(pair: &Pair) -> result: unit writes(pair) {\n  let p = &pair^;\n  set p^.left = 3_u64;\n  set p^.right = 1_u64;\n  return unit;\n}\n",
    );
    for (name, first, second, granted) in [
        ("written", "set p = &b^", "set p^ = 1_u64", false),
        ("written", "set p^ = 3_u64", "set p = &b^", false),
        ("loaded", "set p = &b^", "let after = p^", false),
        ("loaded", "let before = p^", "set p = &b^", false),
        ("borrowed", "set p = &b^", "let q = &p^", false),
        ("kept", "set p^.left", "set p^.right", true),
    ] {
        assert_eq!(
            grants(&functions, name, first, second),
            granted,
            "{first} and {second}: {}",
            report(&functions, name)
        );
        assert_eq!(uncovered(&functions, name), Vec::<String>::new(), "{name}");
    }
}

/// Whether the pair `first`, `second` of `name` is granted.
fn grants(functions: &[FunctionRecord], name: &str, first: &str, second: &str) -> bool {
    let (record, permissions) = function(functions, name);
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).contains(first) && record.spell(&pair.second).contains(second))
        .unwrap_or_else(|| panic!("{first} and {second} are a pair: {}", report(functions, name)));
    kind(&pair.verdict) == "granted"
}

/// [PAR-1, REF-4] forming a page reference reads the length its extent is
/// taken from, so it cannot change order with an append, which writes that
/// length. A write of another storage stays apart.
#[test]
fn a_page_reference_reads_the_length_its_extent_is_taken_from() {
    let functions = concrete(
        "fn extend(p: &Paged<u64>, other: &u64) -> result: unit writes(p), writes(other) contract {\n  requires 0_u64 < p^.pages.len;\n  requires p^.len < p^.cap;\n} {\n  set other^ = 2_u64;\n  let page = &p^.pages[0_u64];\n  place_back(window: p, value: 1_u64);\n  return unit;\n}\n",
    );
    for (first, second, granted) in [
        ("set other^", "let page", true),
        ("let page", "place_back", false),
    ] {
        assert_eq!(grants(&functions, "extend", first, second), granted, "{}", report(&functions, "extend"));
    }
    assert_eq!(uncovered(&functions, "extend"), Vec::<String>::new());
}

/// [PAR-1, OP-4, SHARE-1] finding an entry of a shared map reads the bytes
/// its key names, so it cannot change order with a write of them. A write of
/// another storage stays apart.
#[test]
fn an_entry_of_a_shared_map_reads_the_bytes_of_its_key() {
    let functions = concrete(
        "fn find(map: &ConcurrentHashMap<u8>, key: &[u8], other: &u64) -> result: u8 reads(map), writes(key), writes(other) {\n  let seen = 0_u8;\n  if 0_u64 < key^.len {\n    set other^ = 1_u64;\n    match map^[key] {\n      Some(value: found) => {\n        set seen = found^;\n      }\n      None() => {\n      }\n    }\n    set key^[0_u64] = 1_u8;\n  }\n  return seen;\n}\n",
    );
    for (first, second, granted) in [
        ("set other^", "match map^[key]", true),
        ("match map^[key]", "set key^[0_u64]", false),
    ] {
        assert_eq!(grants(&functions, "find", first, second), granted, "{}", report(&functions, "find"));
    }
    assert_eq!(uncovered(&functions, "find"), Vec::<String>::new());
}

/// [PAR-1, OP-4, SHARE-1] the same reads where the entries are selected in a
/// call's argument, by bytes or by a key set.
#[test]
fn a_call_that_selects_entries_reads_their_keys() {
    let functions = concrete(super::permission::KEYED_CALLS);
    for (name, first, second, granted) in [
        ("bytes_first", "spell(", "let count = seen(", false),
        ("bytes_after", "let count = seen(", "spell(", false),
        ("set_first", "fill(", "let count = total(", false),
        ("set_after", "let count = total(", "fill(", false),
        ("other_set", "fill(", "let count = total(", true),
    ] {
        assert_eq!(grants(&functions, name, first, second), granted, "{}", report(&functions, name));
        assert_eq!(uncovered(&functions, name), Vec::<String>::new(), "{name}");
    }
}

/// [PAR-1, OP-4, REF-1] the same reads through a moved reference variable and
/// a struct's key set, and of a store to an entry.
#[test]
fn a_statement_reads_the_key_of_its_entry_through_every_name() {
    use super::permission::{KEYED_STATEMENT_VERDICTS, KEYED_STATEMENTS};
    let functions = concrete(KEYED_STATEMENTS);
    for (name, first, second, granted) in KEYED_STATEMENT_VERDICTS {
        assert_eq!(grants(&functions, name, first, second), granted, "{}", report(&functions, name));
    }
}

/// [REF-1] a statement whose subscript goes through a reference variable of
/// several places reads the one the variable names there: the active
/// checker's other places are counted as its others and are no missing
/// access, in a `set` target as in a value.
#[test]
fn a_moved_variable_in_a_target_s_subscript_leaves_no_access_uncovered() {
    let functions = concrete(&format!(
        "{}\nfn moved_index(xs: &[u64], a: &u64, b: &u64) -> result: unit reads(a), reads(b), writes(xs) {{\n  let first = a^;\n  let p = &a^;\n  set p = &b^;\n  if p^ < xs^.len {{\n    set xs^[p^] = 1_u64;\n  }}\n  return unit;\n}}\n\nfn moved_read(xs: &[u64], a: &u64, b: &u64) -> result: u64 reads(xs), reads(a), reads(b) {{\n  let first = a^;\n  let p = &a^;\n  set p = &b^;\n  if p^ < xs^.len {{\n    return xs^[p^];\n  }}\n  return first;\n}}\n",
        super::permission::KEYED_STATEMENTS
    ));
    let missing = ["beside_key", "store_first", "own_keys", "own_count", "moved_read", "moved_key", "moved_index"]
        .into_iter()
        .flat_map(|name| uncovered(&functions, name).into_iter().map(move |one| format!("{name}: {one}")))
        .collect::<Vec<_>>();
    assert!(missing.is_empty(), "{}", missing.join("\n"));
}

/// [PAR-2, OP-4] the same reads in a counted loop, where another iteration
/// may write the key.
#[test]
fn a_loop_reads_the_keys_that_select_its_entries() {
    use super::loop_permission::keys::{KEYED_LOOP_VERDICTS, KEYED_LOOPS};
    let functions = concrete(KEYED_LOOPS);
    for (name, granted) in KEYED_LOOP_VERDICTS.into_iter().chain([("own_set", true)]) {
        let verdict = kind(&only_loop(&functions, name).verdict);
        assert_eq!(verdict == "granted", granted, "{}", report(&functions, name));
        assert_eq!(uncovered(&functions, name), Vec::<String>::new(), "{name}");
    }
}

/// [PAR-2, TYPE-9] a counted loop whose iterations each write their own
/// element of a `Paged` is apart under a length read before it, and not where
/// an iteration also reads the next one's element.
#[test]
fn a_paged_loop_is_apart_until_it_reads_the_next_element() {
    for (source, granted) in [
        (
            include_str!("../../../../tests/conformance/cases/par2-pos-paged-loop-with-its-length-read-outside.wf"),
            true,
        ),
        (
            include_str!("../../../../tests/conformance/cases/par2-neg-paged-loop-reads-the-next-element.wf"),
            false,
        ),
    ] {
        let items = source.split("\nfn main").next().expect("the case has items");
        let functions = concrete(items);
        let verdict = kind(&only_loop(&functions, "probe").verdict);
        assert_eq!(verdict == "granted", granted, "{}", report(&functions, "probe"));
    }
}

/// Each separation certificate's verdict in the conformance case `id`, by the
/// function that carries it, over every inventory.
fn case_certificates(id: &str) -> Vec<(String, Apart)> {
    source_certificates(&case_source(id))
}

/// The source of the conformance case `id`.
fn case_source(id: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/cases")
        .join(format!("{id}.wf"));
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{} reads: {error}", path.display()))
}

fn source_certificates(source: &str) -> Vec<(String, Apart)> {
    let (_, groups) = judged(source);
    groups
        .into_iter()
        .flat_map(|group| group.functions)
        .flat_map(|record| {
            let permissions = record
                .permissions
                .unwrap_or_else(|failure| panic!("{}'s permission is judged: {}", record.function, failure.0));
            let function = record.function;
            permissions
                .loops
                .into_iter()
                .filter_map(move |counted| Some((function.clone(), counted.apart?)))
        })
        .collect()
}

/// [PAR-1, PAR-3] the separation certificates that hold only by what each
/// iteration itself tests: the write of each lies in a branch whose condition
/// bounds the element it names, and the function's requirements separate two
/// elements so bounded.
#[test]
fn a_certificate_reads_the_branches_each_iteration_takes() {
    let failing = [
        "range3-pos-second-round-instance",
        "range4-pos-generic-use",
        "range4-pos-written-instances",
        "range5-pos-children-fresh-values",
        "range5-pos-level-cascade",
        "range5-pos-paged-certified-scatter-test-undecided",
        "range5-pos-scatter-through-left-inverse",
        "range5-pos-scatter-through-paged-reference",
        "range5-pos-scatter-through-slots-reference",
        "range5-pos-shared-store-across-variants",
        "range5-pos-slots-window-scatter-test-undecided",
        "range5-pos-stored-inverse-field",
    ]
    .iter()
    .flat_map(|id| {
        let certificates = case_certificates(id);
        let none = certificates.is_empty().then(|| format!("{id}: no certificate is judged"));
        certificates
            .into_iter()
            .filter(|(_, apart)| *apart != Apart::Holds)
            .map(move |(function, apart)| format!("{id}: {function}: {apart:?}"))
            .chain(none)
    })
    .collect::<Vec<_>>();
    assert!(failing.is_empty(), "{} certificates do not hold:\n{}", failing.len(), failing.join("\n"));
}

/// [PAR-3] a certificate whose accesses the facts leave overlapping stays
/// rejected where each iteration's own tests are facts as well.
#[test]
fn a_certificate_the_branches_do_not_separate_is_rejected() {
    let passing = [
        "range5-neg-chained-instance-not-formed",
        "range5-neg-fact-does-not-separate",
        "range5-neg-parent-read-without-depth",
        "range5-neg-unplaced-call",
        "range5-neg-wrong-variant",
    ]
    .iter()
    .flat_map(|id| {
        let certificates = case_certificates(id);
        let none = certificates.is_empty().then(|| format!("{id}: no certificate is judged"));
        certificates
            .into_iter()
            .filter(|(_, apart)| !matches!(apart, Apart::Rejects { .. } | Apart::Rejected(_)))
            .map(move |(function, apart)| format!("{id}: {function}: {apart:?}"))
            .chain(none)
    })
    .collect::<Vec<_>>();
    assert!(passing.is_empty(), "{} certificates are not rejected:\n{}", passing.len(), passing.join("\n"));
}

/// [PAR-3, OWN-7, PAR-4] two cases the active rules reject hold under the
/// draft's, and for no branch condition: the iterations of the first write
/// `rows^[0].entries[i]` and `rows^[0].entries[j]`, two places wherever i and
/// j differ, and those of the second all write one constant, a mark.
#[test]
fn two_certificates_the_active_rules_reject_hold_under_the_drafts() {
    for id in ["range5-neg-nested-access-outer-element", "range5-neg-order-changed-old-inverse"] {
        let certificates = case_certificates(id);
        assert!(!certificates.is_empty(), "{id}: no certificate is judged");
        assert!(certificates.iter().all(|(_, apart)| *apart == Apart::Holds), "{id}: {certificates:?}");
    }
}

/// [PAR-3, STATE-1] the inverse stated at entry says nothing of an `order`
/// that a statement before the loop changed: where each iteration writes its
/// own number, which is no mark, two iterations with one target are not
/// separated.
#[test]
fn an_inverse_of_an_order_since_changed_separates_no_two_values() {
    let certificates = source_certificates(&next_case("par3-neg-order-changed-distinct-values.wf"));
    assert!(!certificates.is_empty(), "a certificate is judged");
    assert!(certificates.iter().all(|(_, apart)| matches!(apart, Apart::Rejects { refuted: false, .. })), "{certificates:?}");
}

/// The loops of Snowghost's level pass (`inherit_level`, `inherit_pseudos`
/// of `renderer/style/levels.wf`) and of its prototype (`cascade_level` of
/// `renderer/proto/style/shapes.wf`), with fewer arrays: each iteration reads
/// its parent's slot and writes its own, both in branches that bound them.
const LEVEL_PASSES: &str = r"nocopy struct Styles {
  fonts: Box<Array<u64>>;
  sets: Box<Array<u32>>;
}

fn fast_node(font: u64, position: u64) -> (plain: Bool, values: u64) pure {
  let mixed = font +wrap position;
  let plain = font < position;
  return plain, mixed;
}

fn inherit_level(slots: &[u64], positions: &[u64], depths: &[u32], parents: &[u32], flags: &[u8], state: &Styles, level: u32) -> result: unit reads(slots), reads(parents), writes(flags), writes(state) contract {
  requires positions^.len == parents^.len;
  requires depths^.len == parents^.len;
  requires forall listed(k in 0_u64..slots^.len) when slots^[k] < parents^.len: positions^[slots^[k]] == k, depths^[slots^[k]] == level;
  requires forall up(e in 0_u64..parents^.len) when parents^[e] < parents^.len: depths^[parents^[e]] + 1_u32 == depths^[e];
} {
  let count = slots^.len;
  let n = parents^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let at = slots^[k];
    let element = at < n;
    let flagged = at < flags^.len;
    let present = band(element, flagged);
    if present {
      if flags^[at] == 0_u8 {
        let raw = cvt::<u32, u64>(parents^[at]);
        let has_parent = raw < n;
        let parent_fonts = raw < state^.fonts.inner.len;
        let parent_sets = raw < state^.sets.inner.len;
        let readable = band(parent_fonts, parent_sets);
        let usable = band(has_parent, readable);
        if usable {
          let font = state^.fonts.inner[raw];
          let parent_set = state^.sets.inner[raw];
          let (plain, values) = fast_node(font: font, position: at);
          if plain {
            if at < state^.fonts.inner.len {
              set state^.fonts.inner[at] = values;
            }
            if at < state^.sets.inner.len {
              set state^.sets.inner[at] = parent_set;
            }
          } else {
            set flags^[at] = 1_u8;
          }
        } else {
          set flags^[at] = 1_u8;
        }
      }
    }
  }
  return unit;
}

fn inherit_pseudos(first: u64, parents: &[u32], flags: &[u8], state: &Styles) -> result: unit reads(parents), writes(flags), writes(state) {
  let count = parents^.len;
  for (
    p in first..count,
    apart(i, j) {
    }
  ) {
    let flagged = p < flags^.len;
    if flagged {
      if flags^[p] == 0_u8 {
        let raw = cvt::<u32, u64>(parents^[p]);
        let has_parent = raw < first;
        let parent_fonts = raw < state^.fonts.inner.len;
        let usable = band(has_parent, parent_fonts);
        if usable {
          let font = state^.fonts.inner[raw];
          let (plain, values) = fast_node(font: font, position: p);
          if plain {
            if p < state^.fonts.inner.len {
              set state^.fonts.inner[p] = values;
            }
          } else {
            set flags^[p] = 1_u8;
          }
        } else {
          set flags^[p] = 1_u8;
        }
      }
    }
  }
  return unit;
}

fn cascade_into(bits: &[u64], parent: u64, slot: &u64) -> known: Bool reads(bits), writes(slot) {
  set slot^ = parent +wrap bits^.len;
  return True();
}

fn cascade_level(slots: &[u64], positions: &[u64], depths: &[u64], parents: &[u32], bits: &[u64], words: u64, out: &[u64], level: u64) -> consistent: Bool reads(slots), reads(parents), reads(bits), writes(out) contract {
  requires parents^.len == out^.len;
  requires positions^.len == out^.len;
  requires depths^.len == out^.len;
  requires forall listed(k in 0_u64..slots^.len) when slots^[k] < out^.len: positions^[slots^[k]] == k, depths^[slots^[k]] == level;
  requires forall up(e in 0_u64..parents^.len) when parents^[e] < parents^.len: depths^[parents^[e]] + 1_u64 == depths^[e];
} {
  let count = slots^.len;
  let total = out^.len;
  let few_words = words <= 1024_u64;
  let few_elements = total <= 4294967296_u64;
  let small = band(few_words, few_elements);
  if small {
  } else {
    return False();
  }
  let size = words * total;
  let exact = bits^.len == size;
  if exact {
  } else {
    return False();
  }
  let consistent = True();
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let at = slots^[k];
    if at < total {
      let start = words * at;
      let end = start + words;
      invariant within: end <= size {
        use words times (at + 1_u64 <= total);
      }
      let raw = cvt::<u32, u64>(parents^[at]);
      let parent = if raw < total {
        give out^[raw];
      } else {
        give 0_u64;
      }
      let known = cascade_into(bits: &bits^[start..end], parent: parent, slot: &out^[at]);
      set consistent = band(consistent, known);
    }
  }
  return consistent;
}
";

/// [PAR-1, PAR-3] Snowghost's three level loops hold: the parent an iteration
/// reads and the element it writes are bounded by its own branches.
#[test]
fn a_level_pass_reads_its_parents_apart_from_its_elements() {
    let source = format!("{LEVEL_PASSES}{MAIN}");
    let (outcome, _) = judged(&source);
    let certificates = source_certificates(&source);
    let names = certificates.iter().map(|(function, _)| function.as_str()).collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names.len(), 3, "three loops carry a certificate, the active checker answering {outcome}: {certificates:?}");
    assert!(certificates.iter().all(|(_, apart)| *apart == Apart::Holds), "{certificates:#?}");
}

/// [PAR-1, PAR-2] a loop's header invariant holds at an iteration because the
/// iterations before it completed, so it separates no two iterations: each
/// iteration judged alone starts with `filled` at its value before the loop,
/// where `filled == k` holds of one `k` at most, so with the invariant as a
/// fact of both iterations any two accesses would be apart. Two iterations
/// may read one target from `order`; `filled` is accumulated, so their writes
/// of `out` alone are left. An invariant of the body derived from the
/// header's is no fact either.
#[test]
fn a_certificate_reads_no_header_invariant_of_its_own_loop() {
    for local in ["", "    invariant placed: filled == k;\n"] {
        let source = format!(
            "fn fill(order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) {{\n  let count = order^.len;\n  let filled = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: filled == k,\n    apart(i, j) {{\n    }}\n  ) {{\n{local}    let at = order^[k];\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n    set filled = filled +wrap 1_u64;\n  }}\n  return filled;\n}}\n{MAIN}"
        );
        let certificates = source_certificates(&source);
        assert!(!certificates.is_empty(), "the loop's certificate is judged");
        assert!(
            certificates.iter().all(|(_, apart)| matches!(apart, Apart::Rejects { refuted: false, .. })),
            "{local:?}: {certificates:#?}"
        );
    }
}

/// [PAR-1, REL-3] a range fact an iteration establishes itself is one of that
/// iteration's own values: `stamp` ensures that every element of the
/// iteration's `cell` is its number, so the targets two iterations read from
/// their cells differ. Without the postcondition nothing separates them.
#[test]
fn a_certificate_reads_a_range_fact_each_iteration_establishes() {
    let stamped = format!(
        "fn stamp(cell: &Array<u64, 2>, value: u64) -> result: unit writes(cell) contract {{\n  ensures forall stamped(q in 0_u64..2_u64): cell^[q] == value;\n}} {{\n  set cell^[0_u64] = value;\n  set cell^[1_u64] = value;\n  return unit;\n}}\n\nfn scatter(count: u64, out: &[u64]) -> result: unit writes(out) {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let cell = array_filled::<u64, 2>(value: 0_u64);\n    stamp(cell: &cell, value: k);\n    let at = cell[1_u64];\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n  }}\n  return unit;\n}}\n{MAIN}"
    );
    let certificates = source_certificates(&stamped);
    assert_eq!(certificates, [("scatter".to_owned(), Apart::Holds)]);

    let silent = stamped.replace(" contract {\n  ensures forall stamped(q in 0_u64..2_u64): cell^[q] == value;\n}", "");
    assert_ne!(silent, stamped);
    let certificates = source_certificates(&silent);
    assert!(
        matches!(&certificates[..], [(_, Apart::Rejects { refuted: false, .. })]),
        "{certificates:#?}"
    );
}

// ---------------------------------------------------------------------------
// Adversarial cases of the facts each of two iterations is judged under
// [PAR-1, PAR-2, PAR-3]. Each expected verdict is read from the draft's rules
// and from two iterations that do, or cannot, reach one element.
// ---------------------------------------------------------------------------

/// The permission and the certificate of the one loop of `name` that carries
/// a certificate, and the permission report.
fn certified_loop(items: &str, name: &str) -> (String, Apart, String) {
    let (outcome, groups) = judged(&format!("{items}{MAIN}"));
    let functions = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
    let (_, permissions) = function(&functions, name);
    let shown = format!("the active checker's outcome is {outcome}:\n{}", report(&functions, name));
    let carrying = permissions.loops.iter().filter(|counted| counted.apart.is_some()).collect::<Vec<_>>();
    let [counted] = carrying.as_slice() else {
        panic!("one loop of {name} carries a certificate: {shown}");
    };
    (kind(&counted.verdict), counted.apart.clone().expect("the loop carries one"), shown)
}

/// The certificate holds and the loop's permission is granted with it.
fn assert_holds(items: &str, name: &str) {
    let (permission, apart, shown) = certified_loop(items, name);
    assert_eq!((permission.as_str(), apart), ("granted", Apart::Holds), "{shown}");
}

/// The certificate holds, and the loop has no permission for what the
/// iteration owes and does not derive, `owed` [PAR-1].
fn assert_rests_and_holds(items: &str, name: &str, owed: &str) {
    let (permission, apart, shown) = certified_loop(items, name);
    assert_eq!(apart, Apart::Holds, "{shown}");
    assert!(permission.starts_with("Obligation") && permission.contains(owed), "{owed}: {permission}: {shown}");
}

/// The certificate rejects at a pair of accesses, and the loop has no
/// permission.
fn assert_overlaps(items: &str, name: &str) {
    let (permission, apart, shown) = certified_loop(items, name);
    assert!(matches!(apart, Apart::Rejects { .. }), "{apart:?}: {shown}");
    assert_ne!(permission, "granted", "{shown}");
}

/// The inner loop keeps `y` at or below `done`. Where the inner loop is
/// entered `y` is 0, but its next round needs `k <= done`, which the outer
/// loop's `done == k` alone gives.
const TRAILING: &str = "fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {\n  requires count <= 1000_u64;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= done\n    ) {\n      let at = k +wrap y;\n      if at < out^.len {\n        set out^[at] = k;\n      }\n      set y = k;\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// The same loops, each iteration writing at `order[k]`, only once `y` is above
/// 0, which it is from the second round on.
const TRAILING_GUARDED: &str = "fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {\n  requires count <= order^.len;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= done\n    ) {\n      if 0_u64 < y {\n        let at = order^[k];\n        if at < out^.len {\n          set out^[at] = k;\n        }\n      }\n      set y = k;\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// [PAR-1, PAR-2] an inner loop's invariant that is preserved only by the
/// judged loop's header invariant is a fact earlier iterations establish.
/// The iteration at 1 writes `out[1]` and then `out[2]`, and the one at 2
/// writes `out[2]` and then `out[4]`, so the two overlap. Judged alone, each
/// has `done` at its entered value 0, where `y <= done` would give `y == 0`
/// and with it two distinct elements. In the guarded form `order` may be
/// `[0, 7, 7]`, and the iterations at 1 and 2 both write `out[7]` in their
/// second round, where `y == 0` would contradict the branch they are in; the
/// nested form does the same one loop further in, and the last two write the
/// inner loop as a plain one and its invariant as a range clause. Each loop
/// without its certificate is accepted, so its invariants hold in order.
#[test]
fn an_inner_invariant_resting_on_the_loops_header_separates_no_iterations() {
    let plain_loop = TRAILING_GUARDED
        .replace("    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n", "    let y = 0_u64;\n    let turns = 0_u64;\n    loop @again (\n")
        .replace("      if 0_u64 < y {\n", "      if 2_u64 <= turns {\n        break @again;\n      }\n      set turns = turns +wrap 1_u64;\n      if 0_u64 < y {\n");
    let ranged = TRAILING_GUARDED.replace("invariant behind: y <= done", "invariant forall behind(q in 0_u64..2_u64): y <= done");
    assert!(plain_loop.contains("loop @again") && plain_loop.contains("break @again") && ranged != TRAILING_GUARDED);
    for source in [TRAILING, TRAILING_GUARDED, TRAILING_NESTED, &plain_loop, &ranged] {
        let plain = source.replace("    invariant counted: done == k,\n    apart(i, j) {\n    }\n", "    invariant counted: done == k\n");
        assert_ne!(plain, source);
        let (outcome, _) = judged(&format!("{plain}{MAIN}"));
        assert_eq!(outcome, "accepted", "the invariants hold in order: {plain}");
        assert_overlaps(source, "trail");
    }
}

/// Each iteration writes at `k` plus the difference of two products that are
/// one value only where the join between them keeps `k`: at 7 and above the
/// branch calls a function whose postconditions contradict its argument.
const NEVER_RETURNS: &str = "fn stop(x: u64) -> r: u64 pure contract {\n  ensures r > x;\n  ensures r <= 7_u64;\n} {\n  if x < 7_u64 {\n    return 7_u64;\n  }\n  loop {\n    continue;\n  }\n}\n\nfn spread(count: u64, w: u64, out: &[u64]) -> result: unit writes(out) contract {\n  requires count <= 1000_u64;\n} {\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n    }\n  ) {\n    let before = k *wrap w;\n    let y = k;\n    if k >= 7_u64 {\n      set y = stop(x: k);\n    }\n    let after = y *wrap w;\n    let gap = before - after;\n    let at = k + gap;\n    if at < out^.len {\n      set out^[at] = k;\n    }\n  }\n  return unit;\n}\n";

/// [PRF-1, STATE-4, DER-3] a certificate's judgment leaves out the input of a
/// join in the body that the basis finds contradictory, as the function's own
/// does. Without the callee's bound on its result the branch may return, and
/// the iterations are not separated.
#[test]
fn a_certificate_leaves_out_a_join_input_the_basis_finds_contradictory() {
    assert_holds(NEVER_RETURNS, "spread");
    let returning = NEVER_RETURNS.replace("  ensures r <= 7_u64;\n", "");
    assert_ne!(returning, NEVER_RETURNS);
    assert_overlaps(&returning, "spread");
}

/// `TRAILING_GUARDED` with the write after the branch, at `k` or, where `y` is
/// above 0, at `order[k]`.
const TRAILING_JOINED: &str = "fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {\n  requires count <= order^.len;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= done\n    ) {\n      let at = k;\n      if 0_u64 < y {\n        set at = order^[k];\n      }\n      if at < out^.len {\n        set out^[at] = k;\n      }\n      set y = k;\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// `NEVER_RETURNS` inside a loop of the iteration, its call contradictory only
/// with `y <= k`. A pass keeps that through `u <= done` and the header's
/// `done == k`, so an iteration by itself does not.
const TRAILING_NEVER: &str = "fn pick(low: u64, high: u64) -> r: u64 pure contract {\n  ensures r > low;\n  ensures r <= high;\n} {\n  if low < high {\n    return high;\n  }\n  loop {\n    continue;\n  }\n}\n\nfn trail(count: u64, w: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {\n  requires count <= order^.len;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = 0_u64;\n    let u = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: u <= done,\n      invariant within: y <= k\n    ) {\n      let before = k *wrap w;\n      let z = k;\n      if order^[k] > 5_u64 {\n        set z = pick(low: k, high: y);\n      }\n      let after = z *wrap w;\n      let at = k;\n      if before != after {\n        set at = order^[k];\n      }\n      if at < out^.len {\n        set out^[at] = k;\n      }\n      set y = u;\n      set u = k;\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// [PAR-1, PAR-2, STATE-4] a join leaves no input out on the word of an
/// invariant that rests on earlier iterations. Judged alone an iteration has
/// `done` at its entered value 0, where `y <= done` would contradict the
/// branch and leave every write at `k`; with `order` `[0, 7, 7]` the
/// iterations at 1 and 2 both write `out[7]`. Where the inner loop keeps `y`
/// at 0 the invariant holds alone, and no write meets another. In
/// `TRAILING_NEVER` the function's own state leaves the call's branch out, and
/// the certificate's keeps it; it is left out there too where the invariant is
/// of the iteration's own values.
#[test]
fn a_certificate_keeps_a_join_input_that_only_a_withheld_invariant_contradicts() {
    let plain = TRAILING_JOINED.replace("    invariant counted: done == k,\n    apart(i, j) {\n    }\n", "    invariant counted: done == k\n");
    assert_ne!(plain, TRAILING_JOINED);
    let (outcome, _) = judged(&format!("{plain}{MAIN}"));
    assert_eq!(outcome, "accepted", "the invariants hold in order: {plain}");
    assert_overlaps(TRAILING_JOINED, "trail");
    let alone = TRAILING_JOINED.replace("      set y = k;\n", "      set y = 0_u64;\n");
    assert_ne!(alone, TRAILING_JOINED);
    assert_holds(&alone, "trail");
    let plain = TRAILING_NEVER.replace("    invariant counted: done == k,\n    apart(i, j) {\n    }\n", "    invariant counted: done == k\n");
    assert_ne!(plain, TRAILING_NEVER);
    let (outcome, _) = judged(&format!("{plain}{MAIN}"));
    assert_eq!(outcome, "accepted", "the invariants hold in order: {plain}");
    assert_overlaps(TRAILING_NEVER, "trail");
    let alone = TRAILING_NEVER.replace("invariant behind: u <= done,", "invariant behind: u <= k,");
    assert_ne!(alone, TRAILING_NEVER);
    assert_holds(&alone, "trail");
}

/// `TRAILING_GUARDED` with a loop inside the inner one that copies `y` to `w`
/// and writes once `w` is above 0: `under` is preserved by `behind` alone, so
/// it is no fact of an iteration either once `behind` is none.
const TRAILING_NESTED: &str = "fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {\n  requires count <= order^.len;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= done\n    ) {\n      let w = 0_u64;\n      for (\n        s in 0_u64..2_u64,\n        invariant under: w <= done\n      ) {\n        if 0_u64 < w {\n          let at = order^[k];\n          if at < out^.len {\n            set out^[at] = k;\n          }\n        }\n        set w = y;\n      }\n      set y = k;\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// An iteration that calls with a reference to `done`, whose value the call
/// requires to be `k` or more and does not read at run time, and that writes
/// at `order[k]` once the call's result is above 0.
const LEVELLED: &str = "fn level(value: u64, limit: &u64) -> slot: u64 pure contract {\n  requires value <= limit^;\n  ensures slot <= limit^;\n  ensures slot == value;\n} {\n  return value;\n}\n\nfn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {\n  requires count <= order^.len;\n} {\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {\n    }\n  ) {\n    let y = level(value: k, limit: &done);\n    if 0_u64 < y {\n      let at = order^[k];\n      if at < out^.len {\n        set out^[at] = k;\n      }\n    }\n    set done = done +wrap 1_u64;\n  }\n  return done;\n}\n";

/// [PAR-1, CALL-6] what a call ensures is an iteration's own fact only where
/// the iteration derives the call's requirements itself. `k <= done` holds in
/// order by the header's invariant alone, and `slot <= done` with `done` at 0
/// would contradict the branch `0 < y`, where two iterations write one
/// element of `out` when `order` names it twice. The call only names `done` in
/// its contract, which is no access [EFF-5], so those writes are the pair left
/// overlapping. A call whose requirement the iteration derives gives its fact.
#[test]
fn what_a_call_ensures_rests_on_its_requirements() {
    let plain = LEVELLED.replace("    invariant counted: done == k,\n    apart(i, j) {\n    }\n", "    invariant counted: done == k\n");
    assert_ne!(plain, LEVELLED);
    let (outcome, _) = judged(&format!("{plain}{MAIN}"));
    assert_eq!(outcome, "accepted", "the requirement holds in order");
    assert_overlaps(LEVELLED, "trail");
    let own = LEVELLED
        .replace("    let y = level(value: k, limit: &done);\n", "    let top = k;\n    let y = level(value: k, limit: &top);\n")
        .replace("let at = order^[k];", "let at = y;")
        .replace("reads(order), ", "");
    assert_ne!(own, LEVELLED);
    assert_holds(&own, "trail");
}

/// [PAR-1, PAR-3] what a call ensures is a fact not formed, not one the
/// iteration fails to establish, where the call's requirement is a product the
/// walk cannot form: the certificate that only this fact could make hold is
/// unproved, not rejected. A second requirement that is judged and not
/// derived leaves the guarantee out whatever the first one says, so there the
/// certificate rejects.
#[test]
fn a_call_whose_requirement_cannot_be_formed_leaves_its_certificate_unproved() {
    let source = |requires: &str| {
        format!("fn level(value: u64, p: u64, q: u64, top: u64) -> slot: u64 pure contract {{\n{requires}  ensures slot == value;\n}} {{\n  return value;\n}}\n\nfn placed(count: u64, p: u64, q: u64, top: u64, out: &[u64]) -> result: unit writes(out) {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let y = level(value: k, p: p, q: q, top: top);\n    if y < out^.len {{\n      set out^[y] = k;\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_holds(&source(""), "placed");
    let (_, apart, shown) = certified_loop(&source("  requires p * q <= top;\n"), "placed");
    assert!(matches!(apart, Apart::Unproved(_)), "{apart:?}: {shown}");
    assert_overlaps(&source("  requires p * q <= top;\n  requires value <= top;\n"), "placed");
    // A call that ensures nothing leaves no fact out.
    let silent = source("  requires p * q <= top;\n").replace("  ensures slot == value;\n", "").replace("if y < out^.len {\n      set out^[y] = k;", "if k < out^.len {\n      set out^[k] = y;");
    assert_holds(&silent, "placed");
}

/// [PAR-1, PAR-3] a local invariant whose certificate the walk does not judge,
/// here for a decimal multiplicity, which the draft's grammar does not admit,
/// is a fact not formed as well: the certificate that rejects without the
/// invariant is unproved with it.
#[test]
fn a_local_invariant_not_judged_leaves_the_certificate_unproved() {
    let source = |scaled: &str| {
        format!("fn placed(count: u64, first: u64, first_limit: u64, second: u64, second_limit: u64, order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {{\n  requires count <= order^.len;\n  requires first <= first_limit;\n  requires second <= second_limit;\n}} {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n{scaled}    let at = order^[k];\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_overlaps(&source(""), "placed");
    let scaled = "    invariant scaled: 3_u64 * first + 3_u64 * second <= 3_u64 * first_limit + 3_u64 * second_limit {\n      use 3 times (first + second <= first_limit + second_limit);\n    }\n";
    let (_, apart, shown) = certified_loop(&source(scaled), "placed");
    assert!(matches!(apart, Apart::Unproved(_)), "{apart:?}: {shown}");
}

/// [PAR-1, STATE-5] an inner loop's invariant that the iteration derives
/// itself at every input stays a fact beside one it does not. The one it does
/// not is owed by the iteration too, so the loop has no permission.
#[test]
fn an_inner_invariant_an_iteration_derives_itself_separates_beside_one_it_does_not() {
    let source = |placed: &str| {
        format!("fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {{\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {{\n    }}\n  ) {{\n    let y = 0_u64;\n    let z = k;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= done{placed}\n    ) {{\n      if z < out^.len {{\n        set out^[z] = k;\n      }}\n      set y = k;\n      set z = k;\n    }}\n    set done = done +wrap 1_u64;\n  }}\n  return done;\n}}\n")
    };
    assert_rests_and_holds(&source(",\n      invariant placed: z == k"), "trail", "an invariant of an inner loop");
    assert_overlaps(&source(""), "trail");
}

/// [PAR-1] each access is judged with its own iteration's branch: the
/// iterations at 0 and at `half` write `out[0]`, one in each arm, whichever
/// arm is written first.
#[test]
fn opposite_branches_of_two_iterations_may_reach_one_element() {
    let low = "      set out^[k] = k;\n";
    let high = "      let at = k - half;\n      set out^[at] = k;\n";
    for (test, first, second) in [("k < half", low, high), ("half <= k", high, low)] {
        assert_overlaps(
            &format!("fn halves(half: u64, out: &[u64]) -> result: unit writes(out) {{\n  let count = out^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    if {test} {{\n{first}    }} else {{\n{second}    }}\n  }}\n  return unit;\n}}\n"),
            "halves",
        );
    }
}

/// [PAR-1] an access is judged with the facts up to it: a test that tells the
/// iterations' elements apart separates writes made under it, and not writes
/// made before it or after its branch.
#[test]
fn a_test_separates_the_writes_after_it_and_none_before_it() {
    let source = |body: &str| {
        format!("fn owned(order: &[u64], pos: &[u64], out: &[u64]) -> result: u64 reads(order), reads(pos), writes(out) {{\n  let count = order^.len;\n  let hits = 0_u64;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let e = order^[k];\n    if e < out^.len {{\n{body}    }}\n  }}\n  return hits;\n}}\n")
    };
    assert_holds(
        &source("      if e < pos^.len {\n        if pos^[e] == k {\n          set out^[e] = k;\n          set hits = hits +wrap 1_u64;\n        }\n      }\n"),
        "owned",
    );
    assert_overlaps(
        &source("      set out^[e] = k;\n      if e < pos^.len {\n        if pos^[e] == k {\n          set hits = hits +wrap 1_u64;\n        }\n      }\n"),
        "owned",
    );
    // Both writes name one element, and only the first is under the test.
    assert_overlaps(
        &source("      if e < pos^.len {\n        if pos^[e] == k {\n          set out^[e] = k;\n          set hits = hits +wrap 1_u64;\n        }\n      }\n      set out^[e] = k;\n"),
        "owned",
    );
}

/// [PAR-1] a read made before the test it feeds is judged without that test.
/// With `order` `[5, 5]` and `owner[5]` 0, the iteration at 0 writes the
/// element the one at 1 reads, and changes what it reads.
#[test]
fn the_read_a_test_needs_overlaps_the_write_the_test_guards() {
    assert_overlaps(
        "fn pass(order: &[u64], owner: &[u64]) -> result: unit reads(order), writes(owner) {\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {\n    }\n  ) {\n    let e = order^[k];\n    if e < owner^.len {\n      let who = owner^[e];\n      if who == k {\n        set owner^[e] = k +wrap 1_u64;\n      }\n    }\n  }\n  return unit;\n}\n",
        "pass",
    );
}

/// [PAR-1, STATE-4] an index a join chose is chosen in each iteration apart:
/// `k` in one arm and `k + count` in the other never meet, and the test of the
/// index tells which arm each iteration took, which may be another in each;
/// `k` and `count - 1 - k` meet for the iterations at 0 and at `count - 1`.
/// Without such a test no join is decided, and none is split [DER-1].
#[test]
fn two_iterations_choose_a_joined_index_each_by_its_own_arm() {
    let source = |other: &str| {
        format!("fn joined(count: u64, flags: &[Bool], out: &[u64]) -> result: unit reads(flags), writes(out) contract {{\n  requires count <= 1000_u64;\n  requires count <= flags^.len;\n}} {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let at = if flags^[k] {{\n      give k;\n    }} else {{\n{other}    }}\n    if at < out^.len {{\n      if at < count {{\n        set out^[at] = k;\n      }} else {{\n        set out^[at] = count;\n      }}\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_holds(&source("      give k + count;\n"), "joined");
    assert_overlaps(&source("      let last = count - 1_u64;\n      give last - k;\n"), "joined");
}

/// [PAR-2] an inner loop's binder is each outer iteration's own: tested equal
/// to the outer binder it separates the outer iterations, and tested at or
/// below it, it leaves element 0 to all of them.
#[test]
fn an_inner_binder_separates_outer_iterations_only_by_its_own_test() {
    let source = |test: &str| {
        format!("fn nested(count: u64, out: &[u64]) -> result: unit writes(out) {{\n  let width = out^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    for (r in 0_u64..width) {{\n      if {test} {{\n        set out^[r] = k;\n      }}\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_holds(&source("r == k"), "nested");
    assert_overlaps(&source("r <= k"), "nested");
}

/// [PAR-2] only the judged loop's own header invariants rest on another of
/// its iterations: the invariant of a loop around it is a fact of the state
/// before the first of them. Each iteration reads below `t` and writes at or
/// above `base`, which `ahead` places at `t`; without it they may meet.
#[test]
fn an_invariant_of_a_loop_around_the_certified_one_is_a_fact_of_both_iterations() {
    let source = "fn rounds(turns: u64, parents: &[u64], out: &[u64]) -> result: unit reads(parents), writes(out) {\n  let count = parents^.len;\n  let base = 0_u64;\n  for (\n    t in 0_u64..turns,\n    invariant ahead: base == t\n  ) {\n    for (\n      p in base..count,\n      apart(i, j) {\n      }\n    ) {\n      let raw = parents^[p];\n      if raw < t {\n        if raw < out^.len {\n          let value = out^[raw];\n          if p < out^.len {\n            set out^[p] = value;\n          }\n        }\n      }\n    }\n    set base = base +wrap 1_u64;\n  }\n  return unit;\n}\n";
    assert_holds(source, "rounds");
    let without = source.replace("  for (\n    t in 0_u64..turns,\n    invariant ahead: base == t\n  ) {\n", "  for (t in 0_u64..turns) {\n");
    assert_ne!(without, source);
    assert_overlaps(&without, "rounds");
}

/// [PAR-2] a loop no backedge returns to keeps its header invariants out of
/// its iterations too: `k == 0` holds in order, where only the first
/// iteration runs, and would make any two iterations' facts contradictory.
#[test]
fn a_header_invariant_of_a_loop_whose_body_never_completes_separates_nothing() {
    assert_overlaps(
        "fn stall(order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) {\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    invariant first: k == 0_u64,\n    apart(i, j) {\n    }\n  ) {\n    let at = order^[k];\n    if at < out^.len {\n      set out^[at] = k;\n    }\n    loop {\n      continue;\n    }\n  }\n  return unit;\n}\n",
        "stall",
    );
}

/// [PAR-1, CALL-6] what a call ensures of its result is a fact of the
/// iteration that made the call: a result equal to the binder separates the
/// iterations, and one at or below it does not.
#[test]
fn a_calls_result_separates_iterations_by_what_the_callee_ensures() {
    let source = |relation: &str| {
        format!("fn pick(value: u64) -> slot: u64 pure contract {{\n  ensures slot {relation} value;\n}} {{\n  return value;\n}}\n\nfn placed(count: u64, out: &[u64]) -> result: unit writes(out) {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let at = pick(value: k);\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_holds(&source("=="), "placed");
    assert_overlaps(&source("<="), "placed");
}

/// [PAR-3, PAR-4] a cell accumulated inside the branch that guards the write
/// is no pair left overlapping, and a plain write of it there is.
#[test]
fn a_cell_accumulated_in_the_guarding_branch_leaves_the_certificate_holding() {
    let counted = |update: &str| {
        let source = GUARDED_SCATTER
            .replace("-> result: unit reads(order)", "-> result: u64 reads(order)")
            .replace("  let count = order^.len;\n", "  let count = order^.len;\n  let sum = 0_u64;\n")
            .replace("      set out^[e] = k;\n", &format!("      set out^[e] = k;\n      {update}\n"))
            .replace("  return unit;\n", "  return sum;\n");
        assert_ne!(source, GUARDED_SCATTER);
        source
    };
    assert_holds(&counted("set sum = sum +wrap e;"), "guarded_scatter");
    assert_overlaps(&counted("set sum = e;"), "guarded_scatter");
}

/// A loop whose header states `k == 0`, which holds in order because the first
/// iteration never completes. `body` runs in an iteration before that; its
/// `WRITE` is a write at `order[k]`.
fn first_alone(items: &str, body: &str) -> String {
    let write = "let at = order^[k];\n    if at < out^.len {\n      set out^[at] = k;\n    }\n";
    let body = body.replace("WRITE\n", write);
    format!("{items}fn stall(order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {{\n  requires order^.len <= 1000_u64;\n}} {{\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    invariant first: k == 0_u64,\n    apart(i, j) {{\n    }}\n  ) {{\n{body}    loop {{\n      continue;\n    }}\n  }}\n  return unit;\n}}\n")
}

/// [PAR-1, PAR-2, OP-17, REF-4, REL-6] whatever kind of fact rests on
/// an obligation that only the judged loop's header invariant derives, it is
/// no fact of an iteration judged alone. Each body is accepted in order, and
/// each of its facts would give `k == 0` in both iterations, and so separate
/// any two writes; `order` may name one element of `out` at 1 and at 2.
#[test]
fn no_kind_of_fact_resting_on_the_loops_header_separates_its_iterations() {
    let small = "struct Small {\n  amount: u64;\n  invariant low(small): small.amount == 0_u64;\n}\n\n";
    let read = format!("{small}fn amount_of(small: &Small) -> slot: u64 reads(small.amount) contract {{\n  ensures slot == small^.amount;\n  ensures slot == 0_u64;\n}} {{\n  return small^.amount;\n}}\n\n");
    let make = format!("{small}fn make(value: u64) -> made: Small pure contract {{\n  requires value == 0_u64;\n  ensures made.amount == value;\n}} {{\n  return Small(amount: value);\n}}\n\n");
    let failures = [
        ("an exact operation", "", "    let room = 0_u64 - k;\n    WRITE\n".to_owned()),
        ("an exact conversion", "", "    let wide = k + 255_u64;\n    let tight = cvt::<u64, u8>(wide);\n    WRITE\n".to_owned()),
        ("a range's length", "", "    let part = &order^[k..0_u64];\n    let length = part^.len;\n    WRITE\n".to_owned()),
        ("a local invariant", "", "    invariant none: k == 0_u64;\n    WRITE\n".to_owned()),
        ("a call whose argument's type carries its requirement", read.as_str(), "    let small = Small(amount: k);\n    let got = amount_of(small: &small);\n    WRITE\n".to_owned()),
        ("the invariant a call's result carries", make.as_str(), "    let small = make(value: k);\n    let got = small.amount;\n    WRITE\n".to_owned()),
    ]
    .into_iter()
    .filter_map(|(what, items, body)| {
        let source = first_alone(items, &body);
        let plain = source.replace("    invariant first: k == 0_u64,\n    apart(i, j) {\n    }\n", "    invariant first: k == 0_u64\n");
        assert_ne!(plain, source);
        let (outcome, _) = judged(&format!("{plain}{MAIN}"));
        if outcome != "accepted" {
            return Some(format!("{what}: not accepted in order: {outcome}"));
        }
        let (permission, apart, shown) = certified_loop(&source, "stall");
        (!matches!(apart, Apart::Rejects { .. }) || permission == "granted").then(|| format!("{what}: {permission}, {apart:?}: {shown}"))
    })
    .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// [PAR-1, INV-2, CALL-6] the invariant a call's result carries is a fact of
/// the iteration that made the call where the call's requirements are derived
/// there: `made.at == made.key` places each iteration's element at its own
/// key. Without the invariant nothing says where the element is.
#[test]
fn the_invariant_a_calls_result_carries_separates_iterations() {
    let source = |invariant: &str| {
        format!("struct Slot {{\n  at: u64;\n  key: u64;\n{invariant}}}\n\nfn make(value: u64) -> made: Slot pure contract {{\n  ensures made.key == value;\n}} {{\n  return Slot(at: value, key: value);\n}}\n\nfn placed(count: u64, out: &[u64]) -> result: unit writes(out) {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let slot = make(value: k);\n    let at = slot.at;\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n  }}\n  return unit;\n}}\n")
    };
    assert_holds(&source("  invariant placed(slot): slot.at == slot.key;\n"), "placed");
    assert_overlaps(&source(""), "placed");
}

/// [PAR-2, PAR-3, PRF-1, PRF-2] a local invariant whose step names the judged
/// loop's own range invariant is not derived in an iteration judged alone,
/// where that invariant is no fact. It is judged and not derived, so it only
/// leaves its fact out: writes at `out[k]` need no fact and stay disjoint
/// [PAR-3], and writes at `order[k]` stay overlapping. The step that names
/// the requirement instead is the control.
#[test]
fn a_local_step_naming_the_loops_own_range_invariant_leaves_only_its_fact_out() {
    let source = |named: &str, index: &str| {
        format!("fn placed(order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) contract {{\n  requires order^.len <= out^.len;\n  requires 9_u64 <= out^.len;\n  requires forall valid(q in 0_u64..order^.len): order^[q] < 9_u64;\n}} {{\n  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    invariant forall kept(q in 0_u64..order^.len): order^[q] < 9_u64,\n    apart(i, j) {{\n    }}\n  ) {{\n    let at = order^[k];\n    invariant bounded: at < 9_u64 {{\n      use {named}(k);\n    }}\n    set out^[{index}] = k;\n  }}\n  return unit;\n}}\n")
    };
    for named in ["valid", "kept"] {
        let plain = source(named, "k").replace("order^[q] < 9_u64,\n    apart(i, j) {\n    }\n", "order^[q] < 9_u64\n");
        assert_ne!(plain, source(named, "k"));
        let (outcome, _) = judged(&format!("{plain}{MAIN}"));
        assert_eq!(outcome, "accepted", "the step {named} is derived in order");
    }
    let verdict = |named: &str, index: &str| {
        let (_, apart, shown) = certified_loop(&source(named, index), "placed");
        let holds = match &apart {
            Apart::Holds => Some(true),
            Apart::Rejects { .. } => Some(false),
            _ => None,
        };
        (holds, format!("use {named}(k) and out[{index}]: {apart:?}: {shown}"))
    };
    let verdicts = [("valid", "k"), ("valid", "at"), ("kept", "k"), ("kept", "at")].map(|(named, index)| verdict(named, index));
    let shown = verdicts.iter().map(|(_, shown)| shown.as_str()).collect::<Vec<_>>().join("\n\n");
    assert_eq!(verdicts.map(|(holds, _)| holds), [Some(true), Some(false), Some(true), Some(false)], "{shown}");
}

/// [PAR-1, PRF-1, PRF-2] the same for a step that names an inner loop's range
/// invariant. `near` needs `k <= done` at the inner loop's next round, which
/// only the judged loop's `counted` gives, so it is no fact of an iteration
/// judged alone, and `low`, derived from it in order, is not derived there.
/// `near` is an obligation of the iteration, so the loop whose certificate
/// needs no fact of it still has no permission; `low` is none [PAR-1].
#[test]
fn a_local_step_naming_a_withheld_inner_range_invariant_leaves_only_its_fact_out() {
    let source = |index: &str| {
        format!("fn trail(order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {{\n  requires forall valid(q in 0_u64..order^.len): order^[q] < 9_u64;\n}} {{\n  let count = order^.len;\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k,\n    apart(i, j) {{\n    }}\n  ) {{\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant forall near(q in 0_u64..order^.len): order^[q] + y <= 9_u64 + done\n    ) {{\n      let at = order^[k];\n      invariant low: at + y <= 9_u64 + done {{\n        use near(k);\n      }}\n      if {index} < out^.len {{\n        set out^[{index}] = k;\n      }}\n      set y = k;\n    }}\n    set done = done +wrap 1_u64;\n  }}\n  return done;\n}}\n")
    };
    let plain = source("k").replace("done == k,\n    apart(i, j) {\n    }\n", "done == k\n");
    assert_ne!(plain, source("k"));
    let (outcome, _) = judged(&format!("{plain}{MAIN}"));
    assert_eq!(outcome, "accepted", "the step is derived in order");
    assert_rests_and_holds(&source("k"), "trail", "an invariant of an inner loop");
    assert_overlaps(&source("at"), "trail");
}

/// [PAR-1, REL-4] an inner loop's invariant rests on the bound of each
/// subscript it reads too, a read its sides cancel included. `twice` lies
/// below the four rows in order, where the header states `k == 0`, and not in
/// an iteration judged alone, so there `placed` is no fact and nothing places
/// the writes at `z`; `k` lies below them in every iteration.
#[test]
fn an_inner_invariant_whose_subscript_an_iteration_does_not_bound_separates_nothing() {
    let source = |index: &str| {
        first_alone(
            "",
            &format!("    let seen = order^[k];\n    let twice = k + k;\n    let z = k;\n    for (\n      r in 0_u64..2_u64,\n      invariant placed: z + rows^[{index}].len == k + rows^[{index}].len\n    ) {{\n      if z < out^.len {{\n        set out^[z] = seen;\n      }}\n      set z = k;\n    }}\n"),
        )
        .replace("stall(order: &[u64]", "stall(rows: &Array<Slots<u8, 8>, 4>, order: &[u64]")
        .replace("order^.len <= 1000_u64", "order^.len <= 4_u64")
    };
    for index in ["k", "twice"] {
        let plain = source(index).replace("k == 0_u64,\n    apart(i, j) {\n    }\n", "k == 0_u64\n");
        assert_ne!(plain, source(index));
        let (outcome, _) = judged(&format!("{plain}{MAIN}"));
        assert_eq!(outcome, "accepted", "the invariant holds in order at {index}");
    }
    let (_, apart, shown) = certified_loop(&source("k"), "stall");
    assert_eq!(apart, Apart::Holds, "{shown}");
    assert_overlaps(&source("twice"), "stall");
}

/// [PAR-3, PRF-1, SHARE-2] the two steps on `inv` separate the iterations,
/// and the step whose instance is inactive at `Bool`, which alone names the
/// atomic target, states nothing: the certificate holds.
#[test]
fn a_needed_certificate_may_name_an_atomic_target_in_an_inactive_step() {
    let source = include_str!("../../../../tests/conformance/next/cases/share2-pos-binding-named-only-in-needed-inactive-apart-use-one-object.wf");
    let items = source.split("\nfn main()").next().expect("the case has a main");
    let (apart, report) = certified(items, "scatter");
    assert_eq!(apart, Some(Apart::Holds), "{report}");
}

/// [PAR-2, PAR-3, SHARE-3] each iteration holds a state of its own: the
/// object may hold 0 in the iteration at 0 and 1 in the one at 1, as another
/// context changes it between them, and with `order` `[0, 0]` both then write
/// `out[0]`. A held value that were one in both iterations would make their
/// branches contradict each other, as one read before the loop does.
#[test]
fn two_iterations_read_a_held_state_apart() {
    let items = |before: &str, inside: &str| {
        format!(
            "fn stamp(cell: Shared<u64>, order: &[u64], out: &[u64]) -> result: unit reads(order), writes(out) waits {{\n  let at = 0_u64;\n{before}  let count = order^.len;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let here = at;\n{inside}    if here == k {{\n      let e = order^[k];\n      if e < out^.len {{\n        set out^[e] = k;\n      }}\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    let (apart, shown) = certified(&items("  atomic t = &cell {\n    set at = t^;\n  }\n", ""), "stamp");
    assert_eq!(apart, Some(Apart::Holds), "{shown}");
    let (apart, shown) = certified(&items("", "    atomic t = &cell {\n      set here = t^;\n    }\n"), "stamp");
    assert!(matches!(apart, Some(Apart::Rejects { .. })), "{apart:?}\n{shown}");
}

/// A page formed before two uses beside its window's next slot: a statement
/// beside an append, and one call that takes the page and appends.
const PAGE_BESIDE_NEXT: &str = "fn first_of(run: &[u64]) -> result: u64 reads(run) {\n  if run^.len > 0_u64 {\n    return run^[0_u64];\n  }\n  return 0_u64;\n}\n\nfn add(window: &Paged<u64>, run: &[u64]) -> result: unit reads(run), writes(window.next), writes(window.len) contract {\n  requires window^.len < window^.cap;\n} {\n  let value = first_of(run: run);\n  place_back(window: window, value: value);\n  return unit;\n}\n\nfn cut(window: &Paged<u64>) -> result: unit writes(window.last), writes(window.len) {\n  if window^.len > 0_u64 {\n    let old = take_back(window: window);\n  }\n  return unit;\n}\n\nfn aside(window: &Paged<u64>) -> result: u64 writes(window) contract {\n  requires 0_u64 < window^.pages.len;\n} {\n  let page = &window^.pages[0_u64];\n  if window^.len < window^.cap {\n    let seen = first_of(run: page);\n    place_back(window: window, value: 1_u64);\n    return seen;\n  }\n  return 0_u64;\n}\n\nfn together(window: &Paged<u64>) -> result: unit writes(window) contract {\n  requires 0_u64 < window^.pages.len;\n} {\n  let page = &window^.pages[0_u64];\n  if window^.len < window^.cap {\n    add(window: window, run: page);\n  }\n  return unit;\n}\n";

/// [WIN-2, EFF-5, PAR-1] a page and its window's `next` stand to each other
/// in one way, whichever judgment asks: apart where the page was formed under
/// the length the window still has, and open for both where a call may have
/// shortened the window since.
#[test]
fn a_page_beside_next_has_one_answer_for_a_call_and_for_two_statements() {
    let answers = |source: &str| {
        let (_, groups) = judged(source);
        let functions = groups.into_iter().flat_map(|group| group.functions).collect::<Vec<_>>();
        let (record, permissions) = function(&functions, "aside");
        // The arm's statements are the last the function has a pair of.
        let [.., pair, _] = permissions.pairs.as_slice() else {
            panic!("the arm's two pairs: {permissions:?}");
        };
        let spelled = (record.spell(&pair.first), record.spell(&pair.second));
        let statements = kind(&pair.verdict) == "granted";

        let relations = Relations::start();
        let states = States::keeping(&["together"]);
        with_semantics(source.as_bytes(), |_| ());
        let (_, kept) = states.finish();
        drop(relations.finish());
        let form = kept.first().expect("the calling function is kept");
        let mut state = form.state().expect("the state forms");
        let mut one = One::new(Shortcuts::On);
        form.sources(&mut state, &mut one).expect("the sources form");
        let (at, call) = form
            .form
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(block, body)| body.instructions.iter().enumerate().map(move |(index, one)| (block, index, one)))
            .find_map(|(block, index, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) if call.arguments.len() == 2 => {
                    Some((Point::at(block, index).expect("a point"), call))
                }
                _ => None,
            })
            .expect("the call of two arguments");
        let next = Step::Part { part: WindowPart::Next, length: None };
        let mut side = |position, below: &[Step]| {
            state.argument_side(call, position, below, at).expect("the side is read").expect("the side is known")
        };
        let (next, page) = (side(0, &[next]), side(1, &[]));
        let mut answers = Answers::default();
        let together = found(&mut state, Question::Overlap, (&next, &page), at, &mut |state, condition| {
            answers.get((condition, (0, 0)), &[], |((condition, _), _)| one.meeting(state, at, condition).map(Some))
                .map(|(answer, _)| answer)
        })
        .expect("the places are compared")
        .0;
        (spelled, statements, !together.open)
    };
    let source = format!("{PAGE_BESIDE_NEXT}{MAIN}");
    let ((first, second), statements, call) = answers(&source);
    assert!(first.contains("let seen") && second.contains("place_back"), "{first} beside {second}");
    assert_eq!((statements, call), (true, true), "a page formed under the window's length");

    let formed = "  let page = &window^.pages[0_u64];\n";
    let shortened = source.replace(formed, &format!("{formed}  cut(window: window);\n"));
    let (_, statements, call) = answers(&shortened);
    assert_eq!((statements, call), (false, false), "a page formed before the window was shortened");
}

/// `helpers`, then a function `loops` whose one counted loop runs `body` over
/// `cells`, a reference of type `ty`: its verdict and what each cell of it
/// accumulates by, with the report.
fn helper_loop(helpers: &str, ty: &str, body: &str) -> (String, Vec<Accumulation>, String) {
    let functions = concrete(&format!(
        "{helpers}\nfn loops(cells: &{ty}, n: u64) -> result: unit writes(cells) {{\n  for (i in 0_u64..n) {{\n{body}  }}\n  return unit;\n}}\n"
    ));
    let counted = only_loop(&functions, "loops");
    (
        kind(&counted.verdict),
        counted.cells.iter().map(|cell| cell.accumulation.clone()).collect(),
        report(&functions, "loops"),
    )
}

/// [PAR-4] a helper that reads the length of what it accumulates into, before
/// each accumulation, accumulates for its caller: no iteration's write
/// changes the length.
#[test]
fn a_helper_that_reads_a_length_accumulates_for_its_caller() {
    let added = "fn add(cells: &[u64], at: u64, value: u64) -> result: unit writes(cells) {\n  if at < cells^.len {\n    set cells^[at] = cells^[at] +wrap value;\n  }\n  return unit;\n}\n";
    let (verdict, cells, report) = helper_loop(added, "[u64]", "    add(cells: cells, at: 0_u64, value: i);\n");
    assert_eq!((verdict.as_str(), &cells[..]), ("granted", &[Accumulation::Row("+wrap")][..]), "{report}");
    let marked = "fn mark(cells: &[u64], at: u64) -> result: unit writes(cells) {\n  if at < cells^.len {\n    set cells^[at] = 7_u64;\n  }\n  return unit;\n}\n";
    let (verdict, cells, report) = helper_loop(marked, "[u64]", "    mark(cells: cells, at: 0_u64);\n");
    assert_eq!(verdict, "granted", "{report}");
    assert!(matches!(&cells[..], [Accumulation::Mark(_)]), "{cells:?}\n{report}");
}

/// [PAR-4] what the length read does not admit: a helper that also changes
/// the length, and one that also reads another element.
#[test]
fn a_helper_that_changes_the_length_or_reads_another_element_accumulates_nothing() {
    let grown = "fn add(cells: &Slots<u64, 8>, value: u64) -> result: unit writes(cells) {\n  if 0_u64 < cells^.len {\n    set cells^[0_u64] = cells^[0_u64] +wrap value;\n  }\n  if cells^.len < cells^.cap {\n    place_back(window: cells, value: 0_u64);\n  }\n  return unit;\n}\n";
    let (verdict, cells, report) = helper_loop(grown, "Slots<u64, 8>", "    add(cells: cells, value: i);\n");
    assert_ne!(verdict, "granted", "{report}");
    assert_eq!(cells, [], "{report}");
    let read = "fn add(cells: &[u64], value: u64) -> result: unit writes(cells) {\n  if 1_u64 < cells^.len {\n    if cells^[1_u64] == 0_u64 {\n      set cells^[0_u64] = cells^[0_u64] +wrap value;\n    }\n  }\n  return unit;\n}\n";
    let (verdict, cells, report) = helper_loop(read, "[u64]", "    add(cells: cells, value: i);\n");
    assert_ne!(verdict, "granted", "{report}");
    assert_eq!(cells, [], "{report}");
}

/// [PAR-4, TYPE-12] a helper whose mark writes a value that has a measure
/// accumulates for its caller only where it reads no measure: a mark of a
/// whole window gives the window the length the mark's value has, which a read
/// in another iteration would see.
#[test]
fn a_helper_that_marks_a_value_with_a_measure_and_reads_one_accumulates_nothing() {
    let windows = "fn empty(cells: &Array<Slots<u64, 8>, 2>) -> result: unit writes(cells) {\n  if 0_u64 < cells^[0_u64].len {\n    let none = slots_new::<u64, 8>();\n    set cells^[0_u64] = move none;\n  }\n  return unit;\n}\n";
    let (verdict, cells, printed) = helper_loop(windows, "Array<Slots<u64, 8>, 2>", "    empty(cells: cells);\n");
    assert_ne!(verdict, "granted", "{printed}");
    assert_eq!(cells, [], "{printed}");
    let rows = |test: &str| {
        let functions = concrete(&format!(
            "const zeros: Array<u64, 2> =[0_u64, 0_u64];\n\nfn wipe(cells: &[Array<u64, 2>], at: u64) -> result: unit writes(cells) contract {{\n  requires at < cells^.len;\n}} {{\n{test}  set cells^[at] = zeros;\n  return unit;\n}}\n\nfn loops(cells: &[Array<u64, 2>], n: u64) -> result: unit writes(cells) contract {{\n  requires 0_u64 < cells^.len;\n}} {{\n  for (i in 0_u64..n) {{\n    wipe(cells: cells, at: 0_u64);\n  }}\n  return unit;\n}}\n"
        ));
        let counted = only_loop(&functions, "loops");
        (kind(&counted.verdict), counted.cells.len(), report(&functions, "loops"))
    };
    let (verdict, cells, report) = rows("");
    assert_eq!((verdict.as_str(), cells), ("granted", 1), "{report}");
    // The length of a slice is a value of the reference [REF-4], which no
    // mark of an element changes, whatever measure the element has.
    let (verdict, cells, report) = rows("  let length = cells^.len;\n");
    assert_eq!((verdict.as_str(), cells), ("granted", 1), "{report}");
}

/// [PAR-4] marks made through calls pair only where they write one value:
/// two helpers that write one constant accumulate together, a helper beside a
/// mark of the loop's own body does, and two of different constants do not.
#[test]
fn marks_through_two_helpers_accumulate_only_with_one_value() {
    let marks = |second: &str| {
        format!(
            "fn first(cells: &[u64]) -> result: unit writes(cells) {{\n  if 0_u64 < cells^.len {{\n    set cells^[0_u64] = 7_u64;\n  }}\n  return unit;\n}}\n\nfn second(cells: &[u64]) -> result: unit writes(cells) {{\n  if 0_u64 < cells^.len {{\n    set cells^[0_u64] = {second};\n  }}\n  return unit;\n}}\n"
        )
    };
    let both = "    first(cells: cells);\n    second(cells: cells);\n";
    let (verdict, _, report) = helper_loop(&marks("7_u64"), "[u64]", both);
    assert_eq!(verdict, "granted", "{report}");
    let (verdict, _, report) = helper_loop(&marks("8_u64"), "[u64]", both);
    assert_ne!(verdict, "granted", "{report}");
    let first = "fn first(cells: &Array<u64, 4>) -> result: unit writes(cells) {\n  set cells^[0_u64] = 7_u64;\n  return unit;\n}\n";
    let beside = |value: &str| format!("    first(cells: cells);\n    set cells^[0_u64] = {value};\n");
    let (verdict, _, report) = helper_loop(first, "Array<u64, 4>", &beside("7_u64"));
    assert_eq!(verdict, "granted", "{report}");
    let (verdict, _, report) = helper_loop(first, "Array<u64, 4>", &beside("8_u64"));
    assert_ne!(verdict, "granted", "{report}");
}

/// [PAR-4] a helper whose own loop marks at places it reads elsewhere, each
/// tested against the length first, accumulates for its caller, whether the
/// length is a range reference's or that of an array in a box.
#[test]
fn a_helper_that_tests_each_place_against_a_length_accumulates_through_a_slice_and_a_box() {
    for (ty, cells, passed) in [
        ("[u64]", "words^", "&words.inner[0_u64..64_u64]"),
        ("Box<Array<u64>>", "words^.inner", "&words"),
    ] {
        let functions = concrete(&format!(
            "fn mark(ids: &[u64], words: &{ty}, bit: u64) -> result: unit reads(ids), writes(words) {{\n  for (step in 0_u64..ids^.len) {{\n    let slot = ids^[step];\n    if slot < {cells}.len {{\n      let old = {cells}[slot];\n      let marked = ior(old, bit);\n      set {cells}[slot] = marked;\n    }}\n  }}\n  return unit;\n}}\n\nfn loops(ids: &[u64], rounds: u64) -> result: Box<Array<u64>> reads(ids) {{\n  let words = box_array_filled::<u64>(count: 64_u64, value: 0_u64);\n  for (round in 0_u64..rounds) {{\n    mark(ids: ids, words: {passed}, bit: round);\n  }}\n  return move words;\n}}\n"
        ));
        assert_eq!(kind(&only_loop(&functions, "loops").verdict), "granted", "{ty}: {}", report(&functions, "loops"));
    }
}

/// [PAR-4] a call's row does not say what its body accumulates, so the body
/// is read for every other access: two helpers of one row, each accumulating
/// the field the other reads, accumulate nothing for their caller.
#[test]
fn two_helpers_that_each_read_what_the_other_accumulates_accumulate_nothing() {
    let helpers = "struct Cell {\n  a: u64;\n  b: u64;\n}\n\nfn first(cell: &Cell) -> result: unit writes(cell) {\n  set cell^.a = cell^.a +wrap cell^.b;\n  return unit;\n}\n\nfn second(cell: &Cell) -> result: unit writes(cell) {\n  set cell^.b = cell^.b +wrap cell^.a;\n  return unit;\n}\n";
    let (verdict, cells, report) = helper_loop(helpers, "Cell", "    first(cell: cells);\n    second(cell: cells);\n");
    assert_ne!(verdict, "granted", "{report}");
    assert_eq!(cells, [], "{report}");
}

/// [PAR-2, PAR-4] a helper that reads a length accumulates for its caller, and
/// a statement beside the call that changes the length still overlaps it.
#[test]
fn a_statement_that_changes_the_length_overlaps_a_helper_that_reads_it() {
    let added = "fn add(cells: &Slots<u64, 8>, value: u64) -> result: unit writes(cells) {\n  if 0_u64 < cells^.len {\n    set cells^[0_u64] = cells^[0_u64] +wrap value;\n  }\n  return unit;\n}\n";
    let call = "    add(cells: cells, value: i);\n";
    let (verdict, _, report) = helper_loop(added, "Slots<u64, 8>", call);
    assert_eq!(verdict, "granted", "{report}");
    let grown = format!("{call}    if cells^.len < cells^.cap {{\n      place_back(window: cells, value: 0_u64);\n    }}\n");
    let (verdict, _, report) = helper_loop(added, "Slots<u64, 8>", &grown);
    assert_ne!(verdict, "granted", "{report}");
}

/// [PAR-4] the loop of `call_marks` marks three arrays through helpers that
/// each test their array's length and write one constant.
#[test]
fn a_loop_that_marks_through_length_reading_helpers_is_granted() {
    let (outcome, groups) = judged(include_str!("../../../../tests/programs/parallel/indexed_calls.wf"));
    assert_eq!(outcome, "accepted");
    let functions = concrete_of(groups);
    let (_, permissions) = function(&functions, "call_marks");
    let marking = &permissions.loops[0];
    assert_eq!(kind(&marking.verdict), "granted", "{}", report(&functions, "call_marks"));
    assert_eq!(marking.cells.len(), 3, "{}", report(&functions, "call_marks"));
    assert!(marking.cells.iter().all(|cell| matches!(cell.accumulation, Accumulation::Mark(_))));
}

/// [PAR-4, EFF-1] a call accesses what its row states, not what its body
/// does: a row that names a whole struct overlaps the accumulation of the
/// field the helper leaves alone, and a row as narrow as the body does not.
#[test]
fn a_call_overlaps_by_its_row_and_not_by_its_body() {
    let helper = |row: &str| {
        format!(
            "struct Cell {{\n  sum: u64;\n  product: u64;\n}}\n\nfn add(cell: &Cell) -> result: unit writes({row}) {{\n  set cell^.sum = cell^.sum +wrap 1_u64;\n  return unit;\n}}\n"
        )
    };
    let body = "    add(cell: cells);\n    set cells^.product = cells^.product *wrap 2_u64;\n";
    let (verdict, _, report) = helper_loop(&helper("cell"), "Cell", body);
    assert_ne!(verdict, "granted", "{report}");
    let (verdict, cells, report) = helper_loop(&helper("cell.sum"), "Cell", body);
    assert_eq!(verdict, "granted", "{report}");
    assert_eq!(cells.len(), 2, "{report}");
}

/// [PAR-2] a loop that appends is no loop of independent iterations, each
/// append writing the window's length and the slot the length names; the loop
/// that writes each element at its own index is.
#[test]
fn an_append_overlaps_across_iterations_and_a_write_at_the_index_does_not() {
    let functions = concrete(
        "fn push_all(out: &Slots<u64, 8>) -> result: unit writes(out) contract {\n  requires out^.len == 0_u64;\n} {\n  for (\n    k in 0_u64..8_u64,\n    invariant filled: out^.len == k\n  ) {\n    place_back(window: out, value: k);\n  }\n  return unit;\n}\n\nfn fill(out: &Slots<u64, 8>) -> result: unit writes(out) contract {\n  requires out^.len == 8_u64;\n} {\n  for (k in 0_u64..8_u64) {\n    set out^[k] = k;\n  }\n  return unit;\n}\n",
    );
    assert_ne!(kind(&only_loop(&functions, "push_all").verdict), "granted", "{}", report(&functions, "push_all"));
    assert_eq!(kind(&only_loop(&functions, "fill").verdict), "granted", "{}", report(&functions, "fill"));
}

/// [PAR-1, SHARE-2] a statement reads the key sets the references it names
/// depend on and the bytes of a map key it evaluates, so a neighbour that
/// writes them is not apart from it; readers of one set and a writer of
/// another set are.
#[test]
fn a_statement_reads_the_key_sets_and_key_bytes_its_references_need() {
    let functions = concrete(super::permission::KEY_SET_STATEMENTS);
    let verdicts = super::permission::KEY_SET_PAIRS.map(|(name, first, second, ..)| {
        let (record, permissions) = function(&functions, name);
        let pair = permissions
            .pairs
            .iter()
            .find(|pair| record.spell(&pair.first).contains(first) && record.spell(&pair.second).contains(second))
            .unwrap_or_else(|| panic!("{name}: the two calls are a pair: {}", report(&functions, name)));
        (name, kind(&pair.verdict) == "granted")
    });
    let expected = super::permission::KEY_SET_PAIRS.map(|(name, .., granted)| (name, granted));
    assert_eq!(verdicts, expected);
}

/// [PAR-2, SHARE-2] the key set of a reference formed before the loop is
/// another element than each iteration writes, and one formed in an iteration
/// is that iteration's own.
#[test]
fn a_loop_reads_the_key_sets_of_the_references_it_uses() {
    let functions = concrete(super::loop_permission::key_sets::ENTRIES_LOOPS);
    for name in ["outer_set", "own_set_formed"] {
        let verdict = kind(&only_loop(&functions, name).verdict);
        assert_eq!(verdict, "granted", "{}", report(&functions, name));
    }
    let certified = super::loop_permission::key_sets::ENTRIES_LOOPS.replace(
        "for (at in 0_u64..last)",
        "for (\n    at in 0_u64..last,\n    apart(i, j) {\n    }\n  )",
    );
    let (_, apart, shown) = certified_loop(&certified, "outer_set");
    assert_eq!(apart, Apart::Holds, "{shown}");
}

/// [DER-1 step 1, PAR-3] two iterations read one path below an element a
/// callee keeps `unchanged`, at each one's own subscript, and each of the two
/// reads equals the read along that path before the call. The element the
/// callee writes has no such equality.
#[test]
fn two_iterations_each_read_below_an_unchanged_element() {
    for (row, expected) in [(1, true), (0, false)] {
        let items = format!(
            "struct Row {{
  cells: Array<u64, 8>;
  spare: u64;
}}

fn keep(rows: &Array<Row, 4>, with: &Row) -> result: unit reads(with), writes(rows) contract {{
  ensures forall kept(k in 0_u64..4_u64) when k != 0_u64: rows^[k] unchanged;
}} {{
  set rows^[0_u64] = with^;
  return unit;
}}

fn over(rows: &Array<Row, 4>, with: &Row, out: &[u64]) -> result: unit reads(with), writes(rows), writes(out) contract {{
  requires forall sorted(a in 0_u64..8_u64, b in 0_u64..8_u64) when a < b: rows^[{row}_u64].cells[a] < rows^[{row}_u64].cells[b];
}} {{
  keep(rows: rows, with: with);
  for (
    k in 0_u64..8_u64,
    apart(i, j) {{
    }}
  ) {{
    let at = rows^[{row}_u64].cells[k];
    if at < out^.len {{
      set out^[at] = k;
    }}
  }}
  return unit;
}}
"
        );
        let (apart, said) = certified(&items, "over");
        assert_eq!(apart == Some(Apart::Holds), expected, "row {row}: {apart:?}, {said}");
    }
}
