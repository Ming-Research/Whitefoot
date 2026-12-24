//! [PAR-1, PAR-2, SHARE-1] a member that writes or consumes an outside place
//! whose type holds a shared handle, judged by both checkers: the last handle
//! to end decides which context's close receives the object's state, so no
//! such member overlaps another.
//!
//! Each fixture puts one statement beside a call that touches nothing else,
//! or puts it in a loop, so the statement alone decides the verdict.

use crate::SemanticOutcome;
use crate::semantic::tests::with_semantics;

use super::{MAIN, concrete, function, kind, report};

/// What the fixtures call. `beside` reads and writes nothing a member could.
const ITEMS: &str = "struct Holder {
  handle: Shared<u8>;
  count: u8;
}

struct Parts {
  plain: Box<u8>;
  handle: Shared<u8>;
}

fn beside(n: u64) -> result: u64 pure {
  return n;
}

fn end<T: drop>(value: T) -> result: u64 pure {
  return 0_u64;
}

fn peek(handle: &Shared<u8>) -> result: u64 reads(handle) {
  let again = shared_share::<u8>(shared: handle);
  return 0_u64;
}

fn renew(slot: &Shared<u8>) -> result: unit writes(slot) {
  set slot^ = shared_new::<u8>(value: 1_u8);
  return unit;
}

fn bump(holder: &Holder) -> result: unit writes(holder.count) {
  set holder^.count = 3_u8;
  return unit;
}

fn maybe(n: u64) -> result: Option<Shared<u8>> pure {
  if n == 0_u64 {
    return None<Shared<u8>>();
  }
  let made = shared_new::<u8>(value: 1_u8);
  return Some<Shared<u8>>(value: move made);
}

fn through<fn act(slot: &Shared<u8>) -> result: unit writes(slot)>(slot: &Shared<u8>) -> result: u64 writes(slot) {
  act(slot: slot);
  let other = beside(n: 1_u64);
  return other;
}
";

/// The two checkers' verdicts, the active one's first.
type Verdicts = [String; 2];

/// Either checker's verdict where the statement may end a shared handle.
const ENDS: [&str; 2] = ["SharedHandle", "SharedHandle"];
const GRANTED: [&str; 2] = ["granted", "granted"];

/// The active checker's verdict: `granted`, or its denial's name.
fn active(granted: bool, verdict: &impl std::fmt::Debug) -> String {
    if granted {
        return "granted".to_owned();
    }
    let shown = format!("{verdict:?}");
    let named = shown.trim_start_matches("Denied(");
    named.split([' ', '(', '{']).next().unwrap_or_default().to_owned()
}

/// The verdicts on the pair of `probe`'s call of `beside` and the statement
/// before it, in a program of `items`.
fn pair_in(items: &str, probe: &str) -> Verdicts {
    let source = format!("{ITEMS}\n{items}{MAIN}");
    let old = with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("the fixture is accepted: {outcome:?}\n{source}");
        };
        let table = program.data.permission.named(probe).expect("the probe is judged");
        let pair = table
            .pairs
            .iter()
            .find(|pair| pair.second.callee_name == "beside")
            .unwrap_or_else(|| panic!("a statement stands before the call: {:?}", table.pairs));
        active(pair.verdict.is_eligible(), &pair.verdict)
    });
    let functions = concrete(&format!("{ITEMS}\n{items}"));
    let (record, permissions) = function(&functions, probe);
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.second).contains("= beside("))
        .unwrap_or_else(|| panic!("a statement stands before the call: {}", report(&functions, probe)));
    [old, kind(&pair.verdict)]
}

/// A function `probe` of `parameters` and `row` that runs `body` and then
/// calls `beside`.
fn probe(parameters: &str, row: &str, body: &str) -> String {
    format!(
        "fn probe({parameters}) -> result: u64 {row} {{\n{body}  let other = beside(n: 1_u64);\n  return other;\n}}\n"
    )
}

fn pair(parameters: &str, row: &str, body: &str) -> Verdicts {
    pair_in(&probe(parameters, row, body), "probe")
}

/// The verdicts on `probe`'s one counted loop.
fn counted(items: &str) -> Verdicts {
    let source = format!("{ITEMS}\n{items}{MAIN}");
    let old = with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("the fixture is accepted: {outcome:?}\n{source}");
        };
        let table = program.data.permission.named("probe").expect("the probe is judged");
        let [counted] = table.loops.as_slice() else {
            panic!("the probe has one loop: {:?}", table.loops);
        };
        active(counted.verdict.is_permitted(), &counted.verdict)
    });
    let functions = concrete(&format!("{ITEMS}\n{items}"));
    [old, kind(&super::only_loop(&functions, "probe").verdict)]
}

#[test]
fn a_statement_that_consumes_a_shared_handle_does_not_overlap() {
    assert_eq!(pair("handle: Shared<u8>", "pure", "  let ended = end::<Shared<u8>>(value: move handle);\n"), ENDS);
}

#[test]
fn a_statement_that_consumes_a_read_only_view_does_not_overlap() {
    assert_eq!(
        pair("handle: SharedRead<u8>", "pure", "  let ended = end::<SharedRead<u8>>(value: move handle);\n"),
        ENDS
    );
}

#[test]
fn a_statement_that_replaces_a_shared_handle_does_not_overlap() {
    assert_eq!(pair("slot: &Shared<u8>", "writes(slot)", "  set slot^ = shared_new::<u8>(value: 1_u8);\n"), ENDS);
    assert_eq!(pair("slot: &Shared<u8>", "writes(slot)", "  renew(slot: slot);\n"), ENDS);
}

#[test]
fn a_statement_that_exchanges_two_shared_handles_does_not_overlap() {
    assert_eq!(
        pair(
            "one: &Shared<u8>, two: &Shared<u8>",
            "writes(one), writes(two)",
            "  swap(first: one, second: two);\n"
        ),
        ENDS
    );
}

#[test]
fn a_statement_that_writes_a_field_holding_a_shared_handle_does_not_overlap() {
    assert_eq!(
        pair("holder: &Holder", "writes(holder.handle)", "  set holder^.handle = shared_new::<u8>(value: 1_u8);\n"),
        ENDS
    );
    assert_eq!(pair("holder: Holder", "pure", "  let ended = end::<Holder>(value: move holder);\n"), ENDS);
}

#[test]
fn a_statement_that_consumes_a_payload_holding_a_shared_handle_does_not_overlap() {
    assert_eq!(
        pair(
            "found: Option<Shared<u8>>",
            "pure",
            "  let ended = end::<Option<Shared<u8>>>(value: move found);\n"
        ),
        ENDS
    );
}

#[test]
fn a_statement_that_writes_an_element_holding_a_shared_handle_does_not_overlap() {
    assert_eq!(
        pair(
            "slots: &Array<Shared<u8>, 2>",
            "writes(slots)",
            "  set slots^[0_u64] = shared_new::<u8>(value: 1_u8);\n"
        ),
        ENDS
    );
}

#[test]
fn a_statement_that_consumes_a_box_holding_a_shared_handle_does_not_overlap() {
    assert_eq!(
        pair("boxed: Box<Shared<u8>>", "pure", "  let ended = end::<Box<Shared<u8>>>(value: move boxed);\n"),
        ENDS
    );
}

#[test]
fn a_statement_that_consumes_a_window_of_shared_handles_does_not_overlap() {
    assert_eq!(
        pair(
            "slots: Slots<Shared<u8>, 4>",
            "pure",
            "  let ended = end::<Slots<Shared<u8>, 4>>(value: move slots);\n"
        ),
        ENDS
    );
}

#[test]
fn a_statement_that_closes_a_cancellation_handle_does_not_overlap() {
    assert_eq!(
        pair("watch: std::time::CancelWatch", "pure", "  std::time::close_cancel_watch(watch: move watch);\n"),
        ENDS
    );
}

/// [WIN-3] moving one field out releases the rest of its owner, so a move of
/// a field that holds no handle ends the handle beside it.
#[test]
fn a_statement_that_moves_a_field_out_beside_a_shared_handle_does_not_overlap() {
    assert_eq!(pair("parts: Parts", "pure", "  let ended = end::<Box<u8>>(value: move parts.plain);\n"), ENDS);
}

/// The row of a function parameter names the place its actual writes.
#[test]
fn a_function_parameter_that_writes_a_shared_handle_does_not_overlap() {
    let items = "fn call(slot: &Shared<u8>) -> result: u64 writes(slot) {\n  return through::<fn renew>(slot: slot);\n}\n";
    assert_eq!(pair_in(items, "through"), ENDS);
}

/// [PAR-1] a `let` defines storage its statement creates, so making handles
/// in adjacent statements is no end of one, and neither is reading one.
#[test]
fn statements_that_only_make_shared_handles_overlap() {
    assert_eq!(
        pair("handle: &Shared<u8>", "reads(handle)", "  let made = shared_share::<u8>(shared: handle);\n"),
        GRANTED
    );
    assert_eq!(pair("n: u64", "pure", "  let made = shared_new::<u8>(value: 1_u8);\n"), GRANTED);
    assert_eq!(pair("handle: &Shared<u8>", "reads(handle)", "  let seen = peek(handle: handle);\n"), GRANTED);
}

/// The definition of a binding stays a write to every other member: a call
/// that reads the handle a statement makes does not overlap it.
#[test]
fn a_statement_that_reads_the_handle_the_last_one_made_does_not_overlap_it() {
    let items = "fn probe(handle: &Shared<u8>) -> result: u64 reads(handle) {\n  let made = shared_share::<u8>(shared: handle);\n  let seen = peek(handle: &made);\n  let other = beside(n: seen);\n  return other;\n}\n";
    let source = format!("{ITEMS}\n{items}{MAIN}");
    let old = with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("the fixture is accepted: {outcome:?}");
        };
        let table = program.data.permission.named("probe").expect("the probe is judged");
        let pair = table.pairs.iter().find(|pair| pair.second.callee_name == "peek").expect("the pair is judged");
        active(pair.verdict.is_eligible(), &pair.verdict)
    });
    assert_eq!(old, "Footprint");
    let functions = concrete(&format!("{ITEMS}\n{items}"));
    let (record, permissions) = function(&functions, "probe");
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.second).contains("= peek("))
        .expect("the pair is judged");
    assert_eq!(kind(&pair.verdict), "Refuted");
}

/// [REF-1] a reference variable that is rebound stores a path and no handle.
#[test]
fn a_statement_that_only_rebinds_a_reference_to_a_shared_handle_overlaps() {
    let items = "fn probe(one: &Shared<u8>, two: &Shared<u8>) -> result: u64 reads(two) {\n  let named = &one^;\n  set named = &two^;\n  let other = beside(n: 1_u64);\n  let seen = peek(handle: named);\n  return other;\n}\n";
    assert_eq!(pair_in(items, "probe"), GRANTED);
}

/// [SHARE-1] nothing closes a frozen object, so no context sees which of its
/// handles ends last.
#[test]
fn a_statement_that_uses_or_ends_a_frozen_handle_overlaps() {
    assert_eq!(
        pair("frozen: &Frozen<u8>", "reads(frozen)", "  let made = frozen_share::<u8>(frozen: frozen);\n"),
        GRANTED
    );
    assert_eq!(pair("frozen: Frozen<u8>", "pure", "  let ended = end::<Frozen<u8>>(value: move frozen);\n"), GRANTED);
}

/// The object a statement creates is its own, and so is what an arm of it
/// binds: ending either leaves the overlap permitted.
#[test]
fn a_statement_that_ends_only_a_handle_it_made_overlaps() {
    assert_eq!(
        pair(
            "n: u64",
            "pure",
            "  match maybe(n: n) {\n    Some(value: found) => {\n      let ended = end::<Shared<u8>>(value: move found);\n    }\n    None() => {\n    }\n  }\n"
        ),
        GRANTED
    );
}

/// The condition reads the type of the place written and not of its owner.
#[test]
fn a_statement_that_writes_a_plain_field_beside_a_shared_handle_overlaps() {
    assert_eq!(pair("holder: &Holder", "writes(holder.count)", "  bump(holder: holder);\n"), GRANTED);
}

/// [PAR-2] the iterations write distinct elements, and each still ends the
/// handle its element held, with a separation certificate that holds or
/// without one [PAR-3].
#[test]
fn a_loop_that_replaces_shared_handles_does_not_overlap() {
    for header in ["k in 0_u64..8_u64", "\n    k in 0_u64..8_u64,\n    apart(i, j) {\n    }\n  "] {
        let items = format!(
            "fn probe(slots: &Array<Shared<u8>, 8>) -> result: unit writes(slots) {{\n  for ({header}) {{\n    let fresh = shared_new::<u8>(value: 1_u8);\n    set slots^[k] = move fresh;\n  }}\n  return unit;\n}}\n"
        );
        assert_eq!(counted(&items), ENDS, "{header:?}");
    }
    let items = "fn probe(slots: &Array<Shared<u8>, 8>) -> result: unit writes(slots) {\n  for (k in 0_u64..8_u64) {\n    renew(slot: &slots^[k]);\n  }\n  return unit;\n}\n";
    assert_eq!(counted(items), ENDS);
}

/// [PAR-2] an iteration that ends a handle it made, and one that only reads
/// an outside handle, keep the loop's permission.
#[test]
fn a_loop_whose_iterations_end_only_their_own_shared_handles_overlaps() {
    let items = "fn probe(handle: &Shared<u8>, sums: &Array<u64, 8>) -> result: unit reads(handle), writes(sums) {\n  for (k in 0_u64..8_u64) {\n    let fresh = shared_share::<u8>(shared: handle);\n    set sums^[k] = end::<Shared<u8>>(value: move fresh);\n  }\n  return unit;\n}\n";
    assert_eq!(counted(items), GRANTED);
}

/// The verdicts of every probe that differs from `expected`, by its name.
fn differing(cases: &[(&str, &str, &str, &str)], expected: [&str; 2]) -> Vec<(String, Verdicts)> {
    cases
        .iter()
        .map(|(name, parameters, row, body)| ((*name).to_owned(), pair(parameters, row, body)))
        .filter(|(_, verdicts)| *verdicts != expected)
        .collect()
}

/// [PAR-1, OWN-1] a move that no call receives consumes its place as an
/// argument does, whether a binding or a constructed value takes the handle.
#[test]
fn a_statement_that_moves_a_shared_handle_without_a_call_does_not_overlap() {
    let cases = [
        ("a binding", "handle: Shared<u8>", "pure", "  let kept = move handle;\n"),
        ("a payload", "handle: Shared<u8>", "pure", "  let kept = Some<Shared<u8>>(value: move handle);\n"),
        ("a field", "handle: Shared<u8>", "pure", "  let kept = Holder(handle: move handle, count: 1_u8);\n"),
        ("out of a box", "boxed: Box<Shared<u8>>", "pure", "  let kept = move boxed.inner;\n"),
        ("the release", "handle: Shared<u8>", "pure", "  release::<Shared<u8>>(value: move handle);\n"),
    ];
    assert_eq!(differing(&cases, ENDS), []);
}

/// [PAR-1, REF-1] a write through a reference variable is of the place its
/// path names, and the arms of a conditional or a match are the statement's.
#[test]
fn a_shared_handle_replaced_through_a_reference_or_in_an_arm_does_not_overlap() {
    let cases = [
        (
            "a local reference",
            "slot: &Shared<u8>",
            "writes(slot)",
            "  let named = &slot^;\n  set named^ = shared_new::<u8>(value: 1_u8);\n",
        ),
        (
            "a guarded call",
            "slot: &Shared<u8>, n: u64",
            "writes(slot)",
            "  if n == 0_u64 {\n    renew(slot: slot);\n  }\n",
        ),
        (
            "an arm",
            "slot: &Shared<u8>, n: u64",
            "writes(slot)",
            "  match maybe(n: n) {\n    Some(value: found) => {\n      set slot^ = move found;\n    }\n    None() => {\n    }\n  }\n",
        ),
        (
            "an arm's reference",
            "slot: &Shared<u8>, n: u64",
            "writes(slot)",
            "  match maybe(n: n) {\n    Some(value: found) => {\n      let named = &slot^;\n      set named^ = move found;\n    }\n    None() => {\n    }\n  }\n",
        ),
    ];
    assert_eq!(differing(&cases, ENDS), []);
}

/// [PAR-1, OP-11] a window operation's row names a part of the window, whose
/// slots have the element's type, and a range reference names a run of them.
#[test]
fn a_statement_that_writes_part_of_a_run_of_shared_handles_does_not_overlap() {
    let cases = [
        (
            "clear",
            "slots: &Slots<Shared<u8>, 4>",
            "writes(slots.filled), writes(slots.len)",
            "  clear(window: slots);\n",
        ),
        (
            "take_back",
            "slots: &Slots<Shared<u8>, 4>",
            "writes(slots.last), writes(slots.len) contract {\n  requires slots^.len > 0_u64;\n}",
            "  let taken = take_back(window: slots);\n",
        ),
        (
            "a range reference",
            "slots: &[Shared<u8>]",
            "writes(slots) contract {\n  requires slots^.len > 0_u64;\n}",
            "  set slots^[0_u64] = shared_new::<u8>(value: 1_u8);\n",
        ),
    ];
    assert_eq!(differing(&cases, ENDS), []);
}

/// [PAR-1, SHARE-1] an entry of a concurrent map is a part of the map, so
/// clearing a map of handles, or replacing one entry, may end one; a map of
/// bytes holds none.
#[test]
fn a_statement_that_writes_map_entries_overlaps_only_where_they_hold_no_shared_handle() {
    let holding = [
        ("clear", "map: &ConcurrentHashMap<Shared<u8>>", "writes(map)", "  map_clear(map: map);\n"),
        (
            "an entry",
            "map: &ConcurrentHashMap<Shared<u8>>, key: &[u8]",
            "reads(key), writes(map)",
            "  set map^[key] = None<Shared<u8>>();\n",
        ),
    ];
    assert_eq!(differing(&holding, ENDS), []);
    let plain = [
        ("clear", "map: &ConcurrentHashMap<u8>", "writes(map)", "  map_clear(map: map);\n"),
        (
            "an entry",
            "map: &ConcurrentHashMap<u8>, key: &[u8]",
            "reads(key), writes(map)",
            "  set map^[key] = None<u8>();\n",
        ),
    ];
    assert_eq!(differing(&plain, GRANTED), []);
}

/// [PAR-1] the walk goes through a type that contains itself and reads past
/// the part that does.
#[test]
fn a_recursive_type_holds_a_shared_handle_only_where_one_of_its_parts_does() {
    let items = "struct Link {
  next: Option<Box<Link>>;
  handle: Shared<u8>;
}

struct Plain {
  next: Option<Box<Plain>>;
  count: Box<u8>;
}

fn linked(link: Link) -> result: u64 pure {
  let ended = end::<Link>(value: move link);
  let other = beside(n: 1_u64);
  return other;
}

fn plain(link: Plain) -> result: u64 pure {
  let ended = end::<Plain>(value: move link);
  let other = beside(n: 1_u64);
  return other;
}
";
    assert_eq!(pair_in(items, "linked"), ENDS);
    assert_eq!(pair_in(items, "plain"), GRANTED);
}

/// [PAR-1] the type read is that of the place written, below a `Box` too.
#[test]
fn a_write_below_a_box_overlaps_only_where_its_own_place_holds_no_shared_handle() {
    let boxed = "boxed: &Box<Holder>";
    let handle = "  set boxed^.inner.handle = shared_new::<u8>(value: 1_u8);\n";
    assert_eq!(pair(boxed, "writes(boxed.inner.handle)", handle), ENDS);
    assert_eq!(pair(boxed, "writes(boxed.inner.count)", "  set boxed^.inner.count = 3_u8;\n"), GRANTED);
}

/// [SHARE-3] a decision cell is no shared object: no close gives its verdict
/// to the last handle, so moving one leaves the overlap.
#[test]
fn a_statement_that_moves_a_decision_cell_overlaps() {
    assert_eq!(pair("cell: DecisionCell", "pure", "  let kept = move cell;\n"), GRANTED);
}

/// [PAR-1] the condition is on each statement alone, so it holds of the
/// second one of a pair as of the first.
#[test]
fn a_second_statement_that_ends_a_shared_handle_does_not_overlap_the_first() {
    let items = "fn probe(handle: Shared<u8>) -> result: u64 pure {\n  let other = beside(n: 1_u64);\n  let ended = end::<Shared<u8>>(value: move handle);\n  return other;\n}\n";
    let source = format!("{ITEMS}\n{items}{MAIN}");
    let old = with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Complete(program) = outcome else {
            panic!("the fixture is accepted: {outcome:?}");
        };
        let table = program.data.permission.named("probe").expect("the probe is judged");
        let pair = table.pairs.iter().find(|pair| pair.first.callee_name == "beside").expect("the pair is judged");
        active(pair.verdict.is_eligible(), &pair.verdict)
    });
    let functions = concrete(&format!("{ITEMS}\n{items}"));
    let (record, permissions) = function(&functions, "probe");
    let pair = permissions
        .pairs
        .iter()
        .find(|pair| record.spell(&pair.first).contains("= beside("))
        .expect("the pair is judged");
    assert_eq!([old, kind(&pair.verdict)], ENDS);
}

/// A `probe` of one loop over eight iterations, `body` in each.
fn looped(parameters: &str, row: &str, body: &str) -> Verdicts {
    counted(&format!(
        "fn probe({parameters}) -> result: unit {row} {{\n  for (k in 0_u64..8_u64) {{\n{body}  }}\n  return unit;\n}}\n"
    ))
}

/// [PAR-2, REF-1] a reference an iteration binds is its own storage, and the
/// element the reference names is not.
#[test]
fn a_loop_that_replaces_shared_handles_through_its_own_references_does_not_overlap() {
    assert_eq!(
        looped(
            "slots: &Array<Shared<u8>, 8>",
            "writes(slots)",
            "    let named = &slots^[k];\n    set named^ = shared_new::<u8>(value: 1_u8);\n"
        ),
        ENDS
    );
    assert_eq!(
        looped(
            "slots: &Array<Option<Shared<u8>>, 8>",
            "writes(slots)",
            "    match slots^[k] {\n      Some(value: inner) => {\n        set inner^ = shared_new::<u8>(value: 1_u8);\n      }\n      None() => {\n      }\n    }\n"
        ),
        ENDS
    );
}

/// [PAR-2] what an iteration creates it may write, directly, through a
/// reference and as an operation's window, and a plain field of an element
/// that holds a handle beside it is written as before.
#[test]
fn a_loop_that_writes_only_its_own_handles_or_plain_fields_overlaps() {
    assert_eq!(
        looped(
            "n: u64",
            "pure",
            "    let fresh = shared_new::<u8>(value: 1_u8);\n    let named = &fresh;\n    set named^ = shared_new::<u8>(value: 2_u8);\n"
        ),
        GRANTED,
        "through a reference"
    );
    assert_eq!(
        looped(
            "n: u64",
            "pure",
            "    let fresh = shared_new::<u8>(value: 1_u8);\n    let held = slots_new::<Shared<u8>, 2>();\n    place_back(window: &held, value: move fresh);\n"
        ),
        GRANTED,
        "a window"
    );
    assert_eq!(
        looped(
            "n: u64",
            "pure",
            "    match maybe(n: k) {\n      Some(value: found) => {\n        let ended = end::<Shared<u8>>(value: move found);\n      }\n      None() => {\n      }\n    }\n"
        ),
        GRANTED,
        "a payload"
    );
    assert_eq!(
        looped("slots: &Array<Holder, 8>", "writes(slots)", "    set slots^[k].count = 3_u8;\n"),
        GRANTED,
        "a plain field"
    );
}
