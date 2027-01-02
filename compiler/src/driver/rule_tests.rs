#![allow(clippy::panic)]
//! Rules of shared state and of the formation of relations: each source has
//! the verdict its rules give.

use std::collections::HashMap;
use std::ops::Range;

mod boxed_contents;
mod carried_limit;
mod carried_limit_corners;
mod carried_positions;
mod certificates;
mod changed_places;
mod computed_values;
mod condition_corners;
mod conditions;
mod constant_product_corners;
mod constants;
mod contract_check_corners;
mod contract_subscript_corners;
mod contradictory_contracts;
mod corners;
mod declared_contracts;
mod effect_order;
mod expansion;
mod function_parameters;
mod given_and_ranged;
mod join_part_places;
mod join_parts;
mod joined_references;
mod library;
mod library_programs;
mod lock_units;
mod map_key_sets;
mod map_overlap;
mod measures;
mod misplaced_types;
mod moved_clause_corners;
mod moved_clauses;
mod nested_definitions;
mod nested_invariants;
mod nested_map_key_sets;
mod nested_subscripts;
mod node_forms;
mod node_limit;
mod permissions;
mod postcondition_subscripts;
mod products;
mod range_clauses;
mod range_disequalities;
mod range_relation_corners;
mod range_relations;
mod receipts;
mod refusals;
mod relation_place_corners;
mod relation_places;
mod relation_shape_corners;
mod relation_subscripts;
mod requirement_subscripts;
mod result_names;
mod ring_element_corners;
mod ring_elements;
mod row_length_corners;
mod row_lengths;
mod self_containment;
mod sources;
mod supplied_function_corners;
mod truth_values;
mod type_invariants;
mod value_equality;
mod value_equality_corners;
mod variants;
mod window_measures;
mod withheld_answers;

use super::check;
use crate::semantic::overlap::FunctionOverlap;
use crate::{CompilationFailure, CompilationStage, CompilerLimits, SourceInput};

fn judge(source: &str) -> Result<(), CompilationFailure> {
    check(
        &[SourceInput::new("probe.wf", source.as_bytes())],
        CompilerLimits::default(),
    )
}

/// The table lowering reads for each function of `checked`, by its name.
fn overlap_by_name(checked: &crate::CheckedProgram) -> HashMap<String, FunctionOverlap> {
    let data = &checked.data;
    data.functions
        .iter()
        .zip(&data.overlap.functions)
        .map(|(function, overlap)| (function.name.clone(), overlap.clone()))
        .collect()
}

/// The bytes `failure` cites of the one source it was checked from.
fn span(failure: &CompilationFailure) -> Range<usize> {
    let coordinate = failure
        .source_coordinate()
        .expect("a source rejection cites the source");
    let start = usize::try_from(coordinate.start().value()).expect("offset fits");
    let end = usize::try_from(coordinate.end().value()).expect("offset fits");
    start..end
}

/// The rejection `source` meets, with the bytes it cites.
fn rejected(source: &str) -> (CompilationFailure, &str) {
    let failure = judge(source).expect_err("the source is rejected");
    let cited = &source[span(&failure)];
    (failure, cited)
}

fn assert_accepted(source: &str) {
    if let Err(failure) = judge(source) {
        panic!("expected acceptance, got {failure}");
    }
}

// [REF-1, REF-2] On the third pass the first element of the new range
// replaces the parent of the field selected in the previous pass.
const STALE_TARGET: &str =
    include_str!("../../../tests/conformance/cases/ref2-neg-loop-new-root-stale-target.wf");

#[test]
fn a_stale_projection_on_a_new_loop_root_is_rejected() {
    let (failure, at) = rejected(STALE_TARGET);
    assert_eq!(failure.rule_id(), Some("REF-2"), "{failure}");
    assert_eq!(
        failure.kind_name(),
        Some("InvalidReferenceUse"),
        "{failure}"
    );
    assert_eq!(at, "y^", "{failure}");
}

fn read_before_write() -> String {
    STALE_TARGET.replace(
        "    set x^[0_u64] = replacement;\n    let observed = y^;",
        "    let observed = y^;\n    set x^[0_u64] = replacement;",
    )
}

#[test]
fn reading_the_projection_before_replacing_the_parent_is_valid() {
    let early = read_before_write();
    assert_ne!(early, STALE_TARGET);
    assert_accepted(&early);
}

#[test]
fn a_new_loop_root_keeps_a_static_whole_target() {
    // Writing a whole target does not invalidate a reference to that target.
    let source = "struct Row {
  value: u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let a = Row(value: 0_u64);
  let b = Row(value: 1_u64);
  let x = &a;
  for (i in 0_u64..2_u64) {
    set b = Row(value: 2_u64);
    let observed = x^;
    set x = &b;
  }
  return std::process::exit_status(code: 0_u8);
}
";
    assert_accepted(source);
}

/// [REF-1] The header's description of `x` holds what reaches the header: the
/// backedge delivers `e`, and `y`, which the last rebinding replaces before
/// the backedge, is no location of `x` there.
#[test]
fn a_rebinding_replaced_before_the_backedge_adds_nothing_to_the_header() {
    for use_of_x in ["set total = x^;", "set x^ = 1_u64;"] {
        let source = format!(
            "fn probe(e: &u64) -> result: u64 writes(e) {{
  let total = 0_u64;
  let x = &e^;
  for (j in 0_u64..2_u64) {{
    {use_of_x}
    let y = 5_u64;
    set x = &y;
    set x = &e^;
  }}
  set e^ = total;
  return total;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        assert_accepted(&source);
    }
}

/// [REF-1, REF-2] The same rebinding does reach the header along a `continue`
/// before the next one. `y`'s scope ends on that edge, so `x` is not valid at
/// the header.
#[test]
fn a_rebinding_that_a_continue_carries_reaches_the_header() {
    let source = "fn probe(e: &u64) -> result: u64 writes(e) {
  let total = 0_u64;
  let x = &e^;
  for (j in 0_u64..2_u64) {
    set total = x^;
    let y = 5_u64;
    set x = &y;
    if total == 0_u64 {
      continue;
    }
    set x = &e^;
  }
  set e^ = total;
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let (failure, at) = rejected(source);
    assert_eq!(failure.rule_id(), Some("REF-2"), "{failure}");
    assert_eq!(at, "x^", "{failure}");
}

/// [REF-2] The use is rejected at the whole `place` that holds it.
fn assert_invalid_use_at(source: &str, place: &str) {
    let (failure, at) = rejected(source);
    assert_eq!(failure.rule_id(), Some("REF-2"), "{failure}");
    assert_eq!(
        failure.kind_name(),
        Some("InvalidReferenceUse"),
        "{failure}"
    );
    assert_eq!(at, place, "{failure}");
}

/// A function whose first loop leaves `cursor` as a `root^.**` cover with
/// that loop's target identity [REF-1], so the second loop's `saved`, which
/// enters on `spare`, first meets the root through a projection below
/// another holder's cover. `body` is the second loop's body.
fn cursor_source(node: &str, spare: &str, holders: &str, body: &str) -> String {
    format!(
        "struct Node {{
{node}
  next: Option<Box<Node>>;
}}

fn inspect(root: &Node) -> result: u64 writes(root) {{
  {spare}
  let cursor = root;
  for (i in 0_u64..2_u64) {{
    match cursor^.next {{
      Some(value: child) => {{
        set cursor = &child^.inner;
      }}
      None() => {{
        break;
      }}
    }}
  }}
{holders}
  for (round in 0_u64..3_u64) {{
{body}
  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    )
}

const VALUE: &str = "  value: u64;";
const SPARE: &str = "let spare = 0_u64;";
const SAVED: &str = "  let saved = &spare;";
const REPLACE: &str = "    let empty = None<Box<Node>>();
    set cursor^ = Node(value: round, next: move empty);";
const CUT: &str = "    set cursor^.next = None<Box<Node>>();";
const SAVE: &str = "    set saved = &cursor^.value;";

#[test]
fn a_projection_below_an_earlier_cover_sees_its_node_replaced() {
    // [REF-1, REF-2] On the second pass `saved` is the field of the node
    // `cursor` names and the whole node is replaced before the read.
    let body = [REPLACE, "    let observed = saved^;", SAVE].join("\n");
    assert_invalid_use_at(&cursor_source(VALUE, SPARE, SAVED, &body), "saved^");
}

#[test]
fn a_new_root_cover_does_not_share_the_sender_target() {
    // [REF-1] The backedge gives `saved` the cover `root^.**` with its own
    // target identity, not `cursor`'s identity and the suffix `.value`. The
    // structural write of the sibling `next` is not proved at or below that
    // target nor disjoint from the cover, so it invalidates `saved` [REF-2].
    let body = [CUT, "    let observed = saved^;", SAVE].join("\n");
    assert_invalid_use_at(&cursor_source(VALUE, SPARE, SAVED, &body), "saved^");
    let early = ["    let observed = saved^;", CUT, SAVE].join("\n");
    let control = cursor_source(VALUE, SPARE, SAVED, &early);
    assert_accepted(&control);
}

#[test]
fn a_holder_copied_from_a_new_root_cover_sees_its_node_replaced() {
    // [REF-1] `copied` receives `saved`'s cover through a rebinding to an
    // alias, so it meets the root as a cover too. On the second pass it
    // names the field of the node replaced before the read [REF-2].
    let holders = "  let saved = &spare;\n  let copied = &spare;";
    let late = [
        "    set copied = saved;",
        REPLACE,
        "    let observed = copied^;",
        SAVE,
    ]
    .join("\n");
    assert_invalid_use_at(&cursor_source(VALUE, SPARE, holders, &late), "copied^");
    let early = [
        "    set copied = saved;",
        "    let observed = copied^;",
        REPLACE,
        SAVE,
    ]
    .join("\n");
    let control = cursor_source(VALUE, SPARE, holders, &early);
    assert_accepted(&control);
}

#[test]
fn a_projection_saved_in_a_nested_loop_sees_its_node_replaced() {
    // [REF-1] `saved` meets the root in the inner loop and reaches the
    // outer header through the inner loop's exit; the outer write replaces
    // the node it names before the next read [REF-2]. The inner loop is an
    // ordinary one, whose body runs before its only exit, so the control's
    // `saved` is formed again after every write; a counted inner loop would
    // also exit with no trip and keep the replaced node's field.
    let nested = "    loop {
      set saved = &cursor^.value;
      if root^.value <= round {
        break;
      }
    }";
    let late = [REPLACE, "    let observed = saved^;", nested].join("\n");
    assert_invalid_use_at(&cursor_source(VALUE, SPARE, SAVED, &late), "saved^");
    let early = ["    let observed = saved^;", REPLACE, nested].join("\n");
    let control = cursor_source(VALUE, SPARE, SAVED, &early);
    assert_accepted(&control);
}

#[test]
fn a_range_below_a_new_root_cover_sees_its_node_replaced() {
    // [REF-1] A range holder takes the cover with its own range kind; its
    // measure read after the node is replaced is the rejected use [REF-2].
    let node = "  values: Array<u64, 2>;";
    let spare = "let spare = array_filled::<u64, 2>(value: 0_u64);";
    let holders = "  let saved = &spare[0_u64..2_u64];";
    let replace = "    let fresh = array_filled::<u64, 2>(value: round);
    let empty = None<Box<Node>>();
    set cursor^ = Node(values: fresh, next: move empty);";
    let save = "    set saved = &cursor^.values[0_u64..2_u64];";
    let late = [replace, "    let observed = saved^.len;", save].join("\n");
    assert_invalid_use_at(&cursor_source(node, spare, holders, &late), "saved^.len");
    let early = ["    let observed = saved^.len;", replace, save].join("\n");
    let control = cursor_source(node, spare, holders, &early);
    assert_accepted(&control);
}

#[test]
fn a_write_through_the_stale_projection_is_rejected_at_its_place() {
    // [REF-2] A store through the invalid reference is a use too, and the
    // offending place is `y^.value`, not its caret [DIAG-1].
    let written = STALE_TARGET.replace("    let observed = y^;", "    set y^.value = 7_u64;");
    assert_ne!(written, STALE_TARGET);
    assert_invalid_use_at(&written, "y^.value");
}

/// [REL-3, REL-5] Even a type bound must wait for the executable join.
#[test]
fn a_proof_read_before_its_join_fails_at_the_read() {
    let source = include_str!("../../../tests/conformance/cases/wait3-neg-proof-does-not-join.wf");
    let (failure, at) = rejected(source);
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-5"), "{text}");
    assert_eq!(at, "pending", "{text}");
    let read = source.find("pending >= 0_u8").unwrap();
    assert_eq!(
        failure.source_coordinate().unwrap().start().value(),
        read as u64
    );
    assert!(text.contains("binding: pending"), "{text}");
    assert!(text.contains("let pending = spawn gate(x: a);"), "{text}");
    assert!(text.contains("let seen = pending;"), "{text}");
    assert!(text.contains("a proof does not join"), "{text}");
}

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const TWO_TARGETS: &str =
    "fn bump(first: Shared<u8>, second: Shared<u8>) -> result: unit pure waits {
  atomic a = &first, b = &second {
    set a^ = a^ +wrap 1_u8;
    set b^ = b^ +wrap 1_u8;
  }
  return unit;
}
";

const ENTRY_TARGET: &str = "const names: Array<u8, 1> =[97_u8];

fn bump(counts: Shared<ConcurrentHashMap<u8>>) -> result: unit pure waits {
  let name = &names[0_u64..1_u64];
  atomic slot = &counts[name] {
    set slot^ = Some<u8>(value: 1_u8);
  }
  return unit;
}
";

const KEY_SET_TARGET: &str =
    "fn fill(counts: Shared<ConcurrentHashMap<u8>>, keys: KeySet) -> result: unit pure waits {
  atomic entries = &counts[keys] {
    for @put (at in 0_u64..keys.len) {
      set entries^[at] = Some<u8>(value: 1_u8);
    }
  }
  return unit;
}
";

/// [SHARE-2] a statement names one target whose state
/// may change more than once, each target a handle place alone: a second such
/// target is refused at its place, and an entry or a
/// key-set target at its index atom.
#[test]
fn a_second_target_and_a_target_that_names_entries_are_refused() {
    for (header, cited) in [
        (TWO_TARGETS, "second"),
        (ENTRY_TARGET, "name"),
        (KEY_SET_TARGET, "keys"),
    ] {
        let source = format!("{header}{MAIN}");
        let (failure, at) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("SHARE-2"), "{failure}");
        assert_eq!(
            failure.kind_name(),
            Some("AtomicTargetNotShared"),
            "{failure}"
        );
        assert_eq!(at, cited, "{failure}");
    }
}

/// A shared state with a map field, whose entries a block selects by key set
/// and by key.
const STORE_WITH_A_MAP_FIELD: &str = "const names: Array<u8, 2> =[97_u8, 98_u8];

struct Store {
  table: ConcurrentHashMap<u64>;
  updates: u64;
}

fn fill(store: &Shared<Store>, keys: &KeySet) -> result: unit reads(store), reads(keys) waits {
  atomic s = &store^ {
    let entries = &s^.table[keys^];
    for @put (at in 0_u64..entries^.len) {
      set entries^[at] = Some<u64>(value: at);
    }
    set s^.updates = s^.updates +wrap 1_u64;
  }
  return unit;
}

fn read(store: &Shared<Store>, key: &[u8]) -> found: u64 reads(store), reads(key) waits {
  let seen = 0_u64;
  atomic s = &store^ {
    match s^.table[key] {
      Some(value: observed) => {
        set seen = observed^;
      }
      None() => {
      }
    }
  }
  return seen;
}
";

/// A `main` that makes the store's map as a local with `map_new`.
const MAIN_MAKING_THE_STORE: &str = "
fn main() -> status: std::process::ExitStatus pure waits {
  let table = map_new::<u64>(capacity: 2_u64);
  let state = Store(table: move table, updates: 0_u64);
  let store = shared_new::<Store>(value: move state);
  let keys = key_set_new(capacity: 2_u64);
  let first = key_set_insert(keys: &keys, key: &names[0_u64..1_u64]);
  let second = key_set_insert(keys: &keys, key: &names[1_u64..2_u64]);
  fill(store: &store, keys: &keys);
  let seen = read(store: &store, key: &names[1_u64..2_u64]);
  if seen != second {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
";

/// [TYPE-9, OP-4] a map is an ordinary value: a field of a shared state,
/// whose entries the block selects by key and by key set, and a local made by
/// `map_new`.
#[test]
fn a_map_is_placed_as_an_ordinary_value() {
    assert_accepted(&format!("{STORE_WITH_A_MAP_FIELD}{MAIN_MAKING_THE_STORE}"));
    // A program of maps in every position: an array field of a shared state, a
    // local, an Option payload, a Box, another map's entry and a frozen object.
    let every_position = include_str!("../../../tests/programs/map_values.wf");
    assert_accepted(every_position);
}

/// [PRE-1] the prelude makes a map with `map_new` and has no
/// `shared_map_new`.
#[test]
fn the_prelude_makes_a_map_with_map_new_alone() {
    let shared = format!(
        "fn make() -> result: Shared<ConcurrentHashMap<u8>> pure {{
  let made = shared_map_new::<u8>(capacity: 1_u64);
  return move made;
}}
{MAIN}"
    );
    let plain = format!(
        "fn make() -> result: ConcurrentHashMap<u8> pure {{
  let made = map_new::<u8>(capacity: 1_u64);
  return move made;
}}
{MAIN}"
    );
    assert_accepted(&plain);
    let (failure, at) = rejected(&shared);
    assert_eq!(failure.stage(), CompilationStage::Resolution, "{failure}");
    assert_eq!(failure.kind_name(), Some("UnresolvedUse"), "{failure}");
    assert!(at.starts_with("shared_map_new"), "{failure}");
}

const REBOUND_AFFINE: &str = "struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: unit pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  atomic a = &state {
    let top = a^.high;
    set a^.low = top;
    set a = &fresh;
    set a^.low = 0_u64;
    set a^.high = 1_u64;
  }
  return unit;
}
";

const REBOUND_RANGE: &str = "struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c.cells.len): c.cells[k] == 0_u64;
}

fn update(state: Shared<Zeroes>) -> result: unit pure waits {
  let cells = array_filled::<u64, 1>(value: 0_u64);
  let fresh = Zeroes(cells: cells);
  atomic a = &state {
    set a^.cells[0_u64] = 1_u64;
    set a = &fresh;
    set a^.cells[0_u64] = 0_u64;
  }
  return unit;
}
";

/// [REL-6, STATE-3] the state an atomic statement holds is a root of its own,
/// so a block that breaks it and then rebinds the binding leaves it broken:
/// the affine witness and the range witness are both refused at the statement [REL-6], with the
/// broken instance. A block that rebinds its binding and leaves the state
/// whole is accepted.
#[test]
fn the_state_is_owed_its_invariant_after_a_rebinding() {
    for witness in [REBOUND_AFFINE, REBOUND_RANGE] {
        let source = format!("{witness}{MAIN}");
        let (failure, at) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert!(at.starts_with("atomic a = &state {"), "{failure}");
    }
    let affine = format!("{REBOUND_AFFINE}{MAIN}");
    let (failure, _) = rejected(&affine);
    assert_eq!(
        failure.kind_name(),
        Some("UndischargedRelation"),
        "{failure}"
    );
    let text = failure.to_string();
    for field in [
        "\n  place: TypeInvariant\n",
        "\n  instance: a^.low < a^.high\n",
        "\n  atom: a^.low < a^.high\n",
        "\n  disposition: Refuted\n",
    ] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    assert!(text.contains("\n  clause: "), "{text}");
    // The state mended before the rebinding, and a block that never breaks it.
    let mended = affine.replace(
        "    set a = &fresh;",
        "    set a^.low = 0_u64;\n    set a^.high = 1_u64;\n    set a = &fresh;",
    );
    let whole = affine.replace("    let top = a^.high;\n    set a^.low = top;\n", "");
    assert_accepted(&mended);
    assert_accepted(&whole);
    // The control: the same block over a state with no type invariant.
    let control = REBOUND_AFFINE.replace("  invariant ordered(pair): pair.low < pair.high;\n", "");
    assert_accepted(&format!("{control}{MAIN}"));
}

/// [REL-6] the state's invariant is owed where the
/// block leaves it once the binding is rebound, and [REF-1] makes a reference
/// variable's target at a join the union of what its incoming edges name, so
/// a block that breaks the state and then rebinds on both arms of an `if`
/// leaves the state as unproved as the straight-line witness does.
#[test]
fn the_state_is_owed_its_invariant_after_a_rebinding_on_every_arm() {
    let source = format!(
        "{}{MAIN}",
        "struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>, flag: Bool) -> result: unit pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  let other = Ordered(low: 0_u64, high: 1_u64);
  atomic a = &state {
    let top = a^.high;
    set a^.low = top;
    if flag {
      set a = &fresh;
    } else {
      set a = &other;
    }
    set a^.low = 0_u64;
    set a^.high = 1_u64;
  }
  return unit;
}
"
    );
    let (failure, at) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert!(at.starts_with("atomic a = &state {"), "{failure}");
}

/// [REL-6, STATE-3] each edge leaving the block owes the invariant of the
/// binding's referent, the state, whose values a write may change. A write through a copy of the binding breaks the state as a write
/// through the binding does, whether or not the copy is rebound afterwards,
/// so it is refused: the binding itself is never rebound here.
#[test]
fn a_write_through_a_rebound_copy_of_the_binding_breaks_the_state() {
    let source = format!(
        "{}{MAIN}",
        "struct Ordered {
  low: u64;
  high: u64;
  invariant ordered(pair): pair.low < pair.high;
}

fn update(state: Shared<Ordered>) -> result: unit pure waits {
  let fresh = Ordered(low: 0_u64, high: 1_u64);
  atomic a = &state {
    let b = a;
    let top = b^.high;
    set b^.low = top;
    set b = &fresh;
    set b^.low = 0_u64;
    set b^.high = 1_u64;
  }
  return unit;
}
"
    );
    let (failure, at) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert!(at.starts_with("atomic a = &state {"), "{failure}");
}

const ENTRY_MATCHED_THROUGH_A_REFERENCE: &str = "const names: Array<u8, 1> =[97_u8];

fn peek(map: &ConcurrentHashMap<Box<u64>>, key: &[u8]) -> value: u64 reads(map), reads(key) {
  match map^[key] {
    Some(value: kept) => {
      return kept^.inner;
    }
    None() => {
      return 0_u64;
    }
  }
}

fn bump(store: Shared<ConcurrentHashMap<Box<u64>>>) -> result: u64 pure waits {
  let key = &names[0_u64..1_u64];
  let seen = 0_u64;
  atomic t = &store {
    match t^[key] {
      Some(value: kept) => {
        set kept^.inner = kept^.inner +wrap 1_u64;
      }
      None() => {
      }
    }
    set seen = peek(map: t, key: key);
  }
  return seen;
}
";

const ENTRY_MATCHED_AS_AN_OWN_PLACE: &str = "const names: Array<u8, 1> =[97_u8];

fn main() -> status: std::process::ExitStatus pure {
  let table = map_new::<Box<u64>>(capacity: 1_u64);
  let a = &names[0_u64..1_u64];
  let first = box_new::<u64>(value: 7_u64);
  set table[a] = Some<Box<u64>>(value: move first);
  let code = 0_u8;
  match table[a] {
    Some(value: kept) => {
      set code = 1_u8;
    }
    None() => {
    }
  }
  return std::process::exit_status(code: code);
}
";

/// [OWN-13] a match through a reference reads a map entry whose value is not
/// copy in place and binds its payload as a reference, in a statement's
/// block and in a callee; a match on a local map's
/// entry is an own-mode place, whose bare use [OWN-16] refuses since it would
/// take the value out of the map.
#[test]
fn a_match_through_a_reference_reads_an_entry_in_place() {
    let source = format!("{ENTRY_MATCHED_THROUGH_A_REFERENCE}{MAIN}");
    assert_accepted(&source);
    let (failure, at) = rejected(ENTRY_MATCHED_AS_AN_OWN_PLACE);
    assert_eq!(failure.rule_id(), Some("OWN-16"), "{failure}");
    assert!(at.starts_with("table[a]"), "{failure}");
}

/// [REL-5] each relation below fails a condition the formation judges on the
/// relation alone, and is rejected at the refused node with the place, the
/// condition, the reason and the form.
#[test]
fn a_relation_not_formed_is_rejected_with_its_condition() {
    let cases: [(&str, &str, u32, &str); 14] = [
        (
            include_str!("../../../tests/conformance/cases/range1-neg-three-binders.wf"),
            "Requirement",
            5,
            "ManyBinders",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-vacuous-guard-variant.wf"),
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!(
                "../../../tests/conformance/cases/range1-neg-vacuous-not-guard-variant.wf"
            ),
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-vacuous-two-variants.wf"),
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../tests/conformance/cases/type11-neg-no-binder-datum.wf"),
            "TypeInvariant",
            4,
            "BinderUnread",
        ),
        (
            include_str!(
                "../../../tests/conformance/cases/range1-neg-unchanged-readonly-parameter.wf"
            ),
            "Postcondition",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-unchanged-loop-invariant.wf"),
            "LoopHeaderInvariant",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-unchanged-requirement.wf"),
            "Requirement",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-unchanged-type-invariant.wf"),
            "TypeInvariant",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-unchanged-result-rooted.wf"),
            "Postcondition",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-variant-integer-operand.wf"),
            "Requirement",
            2,
            "NotAVariant",
        ),
        (
            include_str!("../../../tests/conformance/cases/range1-neg-variant-undeclared.wf"),
            "Requirement",
            2,
            "NotAVariant",
        ),
        (
            include_str!(
                "../../../tests/conformance/cases/range2-neg-bool-guard-undefined-payload.wf"
            ),
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../tests/conformance/cases/op5-neg-unused-formal-formation-3.wf"),
            "Requirement",
            1,
            "NotARelation",
        ),
    ];
    for (source, place, condition, reason) in cases {
        let (failure, cited) = rejected(source);
        assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
        assert_eq!(failure.kind_name(), Some("RelationNotFormed"), "{failure}");
        let text = format!("{failure}\n");
        for field in [
            format!("\n  place: {place}\n"),
            format!("\n  condition: {condition}\n"),
            format!("\n  reason: {reason}\n"),
        ] {
            assert!(text.contains(&field), "{field:?} in {text}");
        }
        assert!(!cited.is_empty(), "{text}");
    }
}

/// [REL-2, REL-5] a truth value written alone is no
/// relation, as a clause, as a truth row's operand or through a definition's
/// name, and is refused where it is written with no repair; a definition that
/// names a comparison stays a relation, and two truth values compare.
#[test]
fn a_bare_truth_value_in_a_contract_is_refused() {
    let source = |contract: &str| {
        format!(
            "fn guarded(flag: Bool, other: Bool, low: u64, high: u64) -> result: u64 pure contract {{\n{contract}}} {{\n  return 0_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    for (contract, form) in [
        ("  requires flag;\n", "flag"),
        (
            "  define both = bor(flag, other);\n  requires both;\n",
            "flag",
        ),
        (
            "  define below = low < high;\n  define both = band(below, other);\n  requires both;\n",
            "other",
        ),
        ("  define off = bnot(other);\n  requires off;\n", "other"),
        ("  define named = flag;\n  requires named;\n", "named"),
        ("  ensures flag;\n", "flag"),
    ] {
        let source = source(contract);
        let (failure, cited) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-5"), "{contract}{failure}");
        let text = format!("{failure}\n");
        assert!(
            text.contains("\n  condition: 1\n  reason: BareTruth\n"),
            "{text}"
        );
        assert!(
            text.contains("\n  mechanical_fix: name the truth value the relation states: "),
            "{text}"
        );
        assert_eq!(cited, form, "{contract}{text}");
    }
    for contract in [
        "  define below = low < high;\n  requires below;\n",
        "  define below = low < high;\n  define off = bnot(below);\n  requires off;\n",
        "  requires flag == other;\n",
    ] {
        assert_accepted(&source(contract));
    }
}

/// [REL-1, REL-2, REL-5] a truth value a clause reads is no relation however
/// its read is written: behind a reference, a field or an element, or in a
/// type invariant.
#[test]
fn the_rules_refuse_a_bare_truth_value_read_through_a_path() {
    for (items, form) in [
        (
            "fn probe(flag: &Bool) -> result: unit reads(flag) contract {\n  requires flag^;\n} {\n  let seen = flag^;\n  return unit;\n}\n",
            "flag^",
        ),
        (
            "struct Pair {\n  low: u64;\n  on: Bool;\n}\n\nfn probe(pair: Pair) -> result: unit pure contract {\n  requires pair.on;\n} {\n  return unit;\n}\n",
            "pair.on",
        ),
        (
            "fn probe(flags: &Array<Bool, 4>) -> result: unit reads(flags) contract {\n  requires bnot(flags^[1_u64]);\n} {\n  let seen = flags^[1_u64];\n  return unit;\n}\n",
            "flags^[1_u64]",
        ),
        (
            "struct Switch {\n  serial: u64;\n  on: Bool;\n  invariant lit(switch): switch.on;\n}\n",
            "switch.on",
        ),
    ] {
        let source = format!(
            "{items}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        let (failure, cited) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-5"), "{items}{failure}");
        let text = format!("{failure}\n");
        assert!(text.contains("\n  reason: BareTruth\n"), "{text}");
        assert!(
            text.contains("\n  mechanical_fix: name the truth value the relation states: "),
            "{text}"
        );
        assert_eq!(cited, form, "{text}");
    }
}

/// [REL-3, REL-4, MSR-3, REL-6] the subscript of an entry read is proved at
/// each exit that selects the clause, against the entry length: a guard
/// tested after the append bounds the subscript by the longer length alone,
/// and a guard before one of two selected returns proves nothing at the
/// other.
#[test]
fn the_rules_prove_an_entry_subscript_at_every_selected_exit() {
    let source = |body: &str| {
        format!(
            "fn append_row(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> writes(rows.len), writes(rows.next) contract {{\n  requires rows^.len < rows^.cap;\n  ensures when Some(value: v): v <= entry(rows)^[i].len;\n}} {{\n{body}}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    let append =
        "    let fresh = slots_new::<u8, 8>();\n    place_back(window: rows, value: move fresh);\n";
    let some = "return Some<u64>(value: 0_u64);\n";
    let none = "return None<u64>();\n";
    let before = format!("  if i < rows^.len {{\n{append}    {some}  }}\n  {none}");
    assert_accepted(&source(&before));
    let after = format!(
        "{}  if i < rows^.len {{\n    {some}  }}\n  {none}",
        append.replace("    ", "  ")
    );
    let two = format!("  if i < rows^.len {{\n{append}    {some}  }}\n  {some}");
    for body in [after, two] {
        let source = source(&body);
        let (failure, cited) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{body}{failure}");
        assert!(cited.contains('i'), "{cited}: {failure}");
    }
}

/// [REL-1, OP-16] `!=` of two Bools in a range relation is the complement of
/// their equality, so the relation forms.
#[test]
fn the_rules_form_a_range_disequality_of_two_bools() {
    let source =
        include_str!("../../../tests/conformance/cases/range1-neg-equality-bool-disequality.wf");
    assert_accepted(source);
}

/// [REL-3] a generic function's relation is formed at its symbolic instance,
/// a value of a type parameter taken as an integer, and again at each
/// concrete instance, where a form its use does not admit makes that
/// instance inactive: `value <= value` over `T: copy` forms, and its
/// instance at `Bool` is no rejection. A form the symbolic instance refuses
/// is one: `.count` below a value of `T` selects no declared field, which
/// TYPE-5 rejects before REL-5 does [DIAG-4].
#[test]
fn the_rules_judge_a_generic_relation_at_its_symbolic_instance() {
    let source = "fn probe<T: copy>(value: T) -> result: u8 pure contract {\n  requires forall reflexive(q in 0_u64..1_u64): value <= value;\n} {\n  return 0_u8;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let value = True();\n  let code = probe::<Bool>(value: value);\n  return std::process::exit_status(code: code);\n}\n";
    assert_accepted(source);
    let source = format!(
        "struct Holder<T> {{\n  item: T;\n  serial: u64;\n}}\n\nfn hold<T>(item: T) -> result: Holder<T> pure contract {{\n  ensures result.item.count == 0_u64;\n}} {{\n  let made = Holder<T>(item: move item, serial: 0_u64);\n  return move made;\n}}\n{MAIN}"
    );
    let (failure, cited) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("TYPE-5"), "{failure}");
    assert_eq!(cited, ".count", "{failure}");
}

/// A conformance case by name, with its source.
macro_rules! case {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("../../../tests/conformance/cases/", $name, ".wf")),
        )
    };
}

/// [DIAG-4] where a relation is refused at one node by its formation and by a
/// rule defined before REL-5 that itself rejects that form, the one rejection
/// there is the earlier rule's: a run referent read whole, or a reference not
/// followed by `^`, is TYPE-7's, and a measure the type lacks is TYPE-5's. A
/// borrow or move of such a referent is refused as no value at the borrow or
/// move itself, a node distinct from the place TYPE-7 rejects inside it, so
/// REL-5 stands at its own node there.
/// Every case's outcome is compared before any is reported.
#[test]
fn an_earlier_rule_is_cited_at_the_node_the_formation_refuses() {
    let cases = [
        (case!("type7-neg-range-referent-contract"), "TYPE-7"),
        (
            case!("type7-neg-range-referent-contract-indexed-field"),
            "TYPE-7",
        ),
        (case!("type7-neg-range-referent-invariant"), "TYPE-7"),
        (case!("type7-neg-range-referent-range-clause"), "TYPE-7"),
        (case!("type5-neg-absent-array-measure-in-factor"), "TYPE-5"),
        (
            case!("type5-neg-absent-runtime-array-measure-in-factor"),
            "TYPE-5",
        ),
        (case!("type7-neg-range-referent-range-borrow"), "REL-5"),
        (case!("type7-neg-range-referent-range-move"), "REL-5"),
        (case!("fn8-neg-requires-non-bool-check"), "REL-5"),
        (case!("op5-neg-unused-formal-formation-3"), "REL-5"),
    ];
    let mut wrong = Vec::new();
    for ((name, source), rule) in cases {
        let (failure, at) = rejected(source);
        if failure.rule_id() != Some(rule) {
            wrong.push(format!("{name}: at `{at}` {failure}"));
        }
    }
    let respelled = "fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 1_u64);
  atomic t = &store {
    let es = &t^[keys];
    for (
      i in 0_u64..1_u64,
      invariant nonnegative: 0_u64 <= es.len
    ) {
      let count = i;
    }
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let (failure, at) = rejected(respelled);
    if (failure.rule_id(), at) != (Some("TYPE-7"), "es.len") {
        wrong.push(format!(
            "the entries a reference holds: at `{at}` {failure}"
        ));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7] a reference not followed by `^`, or a run read whole, is rejected
/// with its own reason and repair, also after a form the relation admits,
/// here the operation `iand`, and in a definition.
#[test]
fn the_checker_says_how_to_read_a_reference_a_relation_reads_whole() {
    let mut wrong = Vec::new();
    for (clauses, cited, kind, fix) in [
        (
            "  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= n;\n",
            "n",
            "MissingDereference",
            "write `n^`",
        ),
        (
            "  requires m <= n;\n",
            "n",
            "MissingDereference",
            "write `n^`",
        ),
        (
            "  define sum = iand(m, 3_u64) + n;\n  requires sum <= m;\n",
            "n",
            "MissingDereference",
            "write `n^`",
        ),
        (
            "  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= xs.len;\n",
            "xs.len",
            "MissingDereference",
            "write `xs^.len`",
        ),
        (
            "  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= xs;\n",
            "xs",
            "MissingDereference",
            "read one element of the run, such as `xs^[i]`, or its length `xs^.len`",
        ),
        (
            "  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= xs^;\n",
            "xs^",
            "RangeReferentUse",
            "read one element of the run, such as `xs^[i]`, or its length `xs^.len`",
        ),
    ] {
        let source = format!(
            "fn probe(xs: &[u64], m: u64, n: &u64) -> r: unit pure contract {{\n{clauses}}} {{\n  return unit;\n}}\n{MAIN}"
        );
        let (failure, at) = rejected(&source);
        let text = format!("{failure}\n");
        if (failure.rule_id(), failure.kind_name(), at) != (Some("TYPE-7"), Some(kind), cited)
            || !text.contains(&format!("\n  mechanical_fix: {fix}\n"))
        {
            wrong.push(format!("{clauses}{text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Why a relation's outcome is not a REL-5 rejection with `condition` and `reason`, or `None` where
/// it is one.
fn not_rel5(source: &str, condition: u32, reason: &str) -> Option<String> {
    let failure = match judge(source) {
        Ok(()) => return Some("accepted".to_owned()),
        Err(failure) => failure,
    };
    let text = format!("{failure}\n");
    let fields_present = [
        format!("\n  condition: {condition}\n"),
        format!("\n  reason: {reason}\n"),
    ]
    .iter()
    .all(|field| text.contains(field));
    if failure.rule_id() == Some("REL-5")
        && failure.kind_name() == Some("RelationNotFormed")
        && fields_present
    {
        None
    } else {
        Some(text)
    }
}

/// [REL-5] condition 2: a value equality's two sides are of one equality type [OP-16]. The
/// specification's type property table [TYPE-12] gives `Box<T>`, `Array<T>` with no constant length
/// and `f64` the `==` cell `no`, and OP-16 makes a struct whose declaration removes a capability no
/// equality type even where each field is one, so each relation below fails condition 2. No rule
/// the specification defines before REL-5 rejects a value equality, so the rejection is REL-5's
/// [DIAG-4].
#[test]
fn the_rules_refuse_a_value_equality_of_a_type_that_has_no_equality() {
    let cases = [
        (
            "a Box",
            format!(
                "fn same(left: Box<u32>, right: Box<u32>) -> result: unit pure contract {{\n  requires left == right;\n}} {{\n  return unit;\n}}\n{MAIN}"
            ),
        ),
        (
            "a struct that removes copy",
            format!(
                "nocopy struct Owned {{\n  value: u32;\n}}\n\nfn same(left: Owned, right: Owned) -> result: unit pure contract {{\n  requires left == right;\n}} {{\n  return unit;\n}}\n{MAIN}"
            ),
        ),
        (
            "a struct with an f64 field",
            format!(
                "struct Measured {{\n  count: u32;\n  value: f64;\n}}\n\nfn same(left: Measured, right: Measured) -> result: unit pure contract {{\n  requires left == right;\n}} {{\n  return unit;\n}}\n{MAIN}"
            ),
        ),
        (
            "an Array with no constant length",
            format!(
                "fn same(left: &Box<Array<u64>>, right: &Box<Array<u64>>) -> result: unit reads(left), reads(right) contract {{\n  requires left^.inner == right^.inner;\n}} {{\n  return unit;\n}}\n{MAIN}"
            ),
        ),
    ];
    let wrong = cases
        .iter()
        .filter_map(|(name, source)| {
            not_rel5(source, 2, "NotAnEqualityType").map(|got| format!("{name}: {got}"))
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-2] a constant is a typed integer literal, a named const or an integer const generic, and
/// `*` is admitted where at least one of its two factors is a constant expression; [MSR-6] a
/// relation admits a const generic as a constant, symbolic at the symbolic instance. So `n * x` and
/// `n * n` over a const generic `n` are forms REL-5 condition 1 admits, and the specification's
/// rules print no REL-5 for them.
#[test]
fn the_rules_admit_a_product_with_a_const_generic_factor() {
    let cases = [
        (
            "n * x",
            format!(
                "fn scaled<const n: u64>(x: u64) -> result: u64 pure contract {{\n  requires n * x <= 100_u64;\n}} {{\n  return x;\n}}\n{MAIN}"
            ),
        ),
        (
            "n * n",
            format!(
                "fn squared<const n: u64>(x: u64) -> result: u64 pure contract {{\n  requires n * n <= x;\n}} {{\n  return x;\n}}\n{MAIN}"
            ),
        ),
    ];
    let wrong = cases
        .iter()
        .filter_map(|(name, source)| match judge(source) {
            Err(failure) if failure.rule_id() == Some("REL-5") => {
                Some(format!("{name}: {failure}"))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const INSTRUCTIONS: &str = "enum Instr {
  Jump(t: u64);
  Branch(t: u64, c: u64);
  Halt();
}
";

/// [REL-5] condition 5 keys each required or excluded variant by its read
/// up to the value with variants, and judges each conclusion on its own: a
/// conclusion requires the variants of its own payload selections and its
/// guards', and of each guard `e is V`, and excludes each guard
/// `e is not V`. None of these clauses requires two variants at one key or
/// one its guards exclude, so each forms, and [REL-4] states each
/// conclusion where its own reads are defined:
/// - a guard excluding `Jump` beside a conclusion reading a `Branch`;
/// - a guard on the element at `i` beside a conclusion reading the element
///   at `k`, another key;
/// - a guard excluding `Halt` beside two conclusions reading a `Jump` and a
///   `Branch` of one element, each requiring one variant.
#[test]
fn the_rules_form_range_relations_whose_variants_do_not_conflict() {
    let clauses = [
        "requires forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is not Jump: code^.inner[j].Branch.t < code^.inner.len;",
        "requires forall pairs(i in 0_u64..code^.inner.len, k in 0_u64..code^.inner.len) when code^.inner[i] is Jump: code^.inner[k].Branch.t < code^.inner.len;",
        "requires forall targets(j in 0_u64..code^.inner.len) when code^.inner[j] is not Halt: code^.inner[j].Jump.t < code^.inner.len, code^.inner[j].Branch.t < code^.inner.len;",
    ];
    let mut wrong = Vec::new();
    for clause in clauses {
        let source = format!(
            "{INSTRUCTIONS}\nfn follow(code: &Box<Slots<Instr>>) -> r: u64 reads(code) contract {{\n  {clause}\n}} {{\n  let n = code^.inner.len;\n  return n;\n}}\n{MAIN}"
        );
        if let Err(failure) = judge(&source) {
            wrong.push(format!("{clause}: {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-5] condition 4: a type invariant's relation reads its binder. A
/// range clause's ranges and guards are part of its relation, so an
/// invariant whose binder is read only in a range or only in a guard reads
/// it and forms; one whose range clause reads no binder anywhere fails the
/// condition at the invariant.
#[test]
fn the_rules_judge_a_range_invariant_by_every_read_of_its_binder() {
    let declared = |invariant: &str| {
        format!("struct Cells {{\n  cells: Array<u64, 4>;\n  {invariant}\n}}\n{MAIN}")
    };
    let mut wrong = Vec::new();
    for invariant in [
        "invariant(c): forall bounded(k in 0_u64..c.cells.len): k < 4_u64;",
        "invariant(c): forall zeroes(k in 0_u64..4_u64) when c.cells[k] == 0_u64: k < 4_u64;",
    ] {
        if let Err(failure) = judge(&declared(invariant)) {
            wrong.push(format!("{invariant}: {failure}"));
        }
    }
    let unread = "invariant(c): forall bounded(k in 0_u64..4_u64): k < 4_u64;";
    if let Some(got) = not_rel5(&declared(unread), 4, "BinderUnread") {
        wrong.push(format!("{unread}: {got}"));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_checker_cites_the_specific_pending_read() {
    for (case, read, join) in [
        (
            "cases/wait3-neg-different-pending-starts",
            "later",
            "let extra = later;",
        ),
        (
            "cases/wait3-neg-proof-only-loop-header",
            "pending",
            "let seen = pending;",
        ),
        (
            "cases/wait3-neg-pending-target-before-step",
            "pending",
            "let seen = pending;",
        ),
        (
            "cases/wait3-neg-one-pending-range-header",
            "earlier",
            "join:",
        ),
    ] {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tests/conformance")
            .join(format!("{case}.wf"));
        let source = std::fs::read_to_string(path).unwrap();
        let (failure, at) = rejected(&source);
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-5"), "{case}: {text}");
        assert_eq!(at, read, "{case}: {text}");
        assert!(text.contains(&format!("binding: {read}")), "{case}: {text}");
        assert!(text.contains(join), "{case}: {text}");
    }
}

#[test]
fn the_checker_cites_only_the_multiplier_token() {
    let source = "fn worker() -> out: u64 pure waits {
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let pending = spawn worker();
  invariant ready: 0_u64 <= 1_u64 {
    use pending times (0_u64 <= 1_u64);
  }
  let other = 0_u64;
  let seen = pending;
  return std::process::exit_status(code: 0_u8);
}
";
    let (failure, at) = rejected(source);
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{text}");
    assert_eq!(at, "pending", "{text}");
    assert_eq!(
        failure.source_coordinate().unwrap().start().value(),
        source.find("pending times").unwrap() as u64
    );
    assert!(
        text.contains("binding: pending") && text.contains("let seen = pending;"),
        "{text}"
    );
    assert!(text.contains("let pending = spawn worker();"), "{text}");
}

#[test]
fn cancellation_target_failures_cite_the_offending_place() {
    macro_rules! case {
        ($name:literal) => {
            include_str!(concat!(
                "../../../tests/conformance/cases/share2-neg-",
                $name,
                ".wf"
            ))
        };
    }
    for (source, site, place, kind) in [
        (
            case!("second-target"),
            "b = &second",
            "second",
            "AtomicTargetNotShared",
        ),
        (
            case!("second-object-of-a-type-parameter"),
            "seen = &other^",
            "other^",
            "AtomicTargetNotShared",
        ),
        (
            case!("a-programs-own-cancel-state-is-ordinary"),
            "state = &stop",
            "stop",
            "AtomicTargetNotShared",
        ),
        (
            case!("cancellation-binding-unused"),
            "state = &stop",
            "stop",
            "AtomicBindingUnused",
        ),
        (
            case!("cancellation-flag-written"),
            "set state^.fired",
            "state^.fired",
            "ReadonlyWriteTarget",
        ),
    ] {
        let (failure, cited) = rejected(source);
        assert_eq!(failure.rule_id(), Some("SHARE-2"), "{failure}");
        assert_eq!(failure.kind_name(), Some(kind), "{failure}");
        let reason = match kind {
            "AtomicTargetNotShared" => "a second target whose state may change more than once",
            "AtomicBindingUnused" => "binding: state",
            "ReadonlyWriteTarget" => "SharedRead state",
            _ => unreachable!(),
        };
        assert!(failure.to_string().contains(reason), "{failure}");
        let start = source.find(site).unwrap() + site.len() - place.len();
        assert_eq!(span(&failure), start..start + place.len(), "{failure}");
        assert_eq!(cited, place);
    }
}

/// [OWN-7, SHARE-2] each state an atomic statement opens is a root of its own,
/// so a write to a state of a type parameter reaches no place of the
/// cancellation state beside it: a generic update beside a fired one, with `before` and `after`
/// around the write of the whole ordinary state.
fn update_beside_a_cancellation(before: &str, after: &str) -> String {
    format!(
        "fn require_same(left: Bool, right: Bool) -> result: unit pure contract {{
  requires left == right;
}} {{
  return unit;
}}

fn put<T: drop>(object: &Shared<T>, stop: &SharedRead<std::time::CancelState>, value: T) -> result: unit reads(object), reads(stop) waits {{
  let fresh = move value;
  let yes = True();
  atomic inside = &object^, state = &stop^ when state^.fired {{
{before}    swap(first: inside, second: &fresh);
    require_same(left: {after}, right: yes);
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure waits {{
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  std::time::cancel_fire(source: &source);
  let number = shared_new::<u8>(value: 0_u8);
  put::<u8>(object: &number, stop: &stop, value: 2_u8);
  return std::process::exit_status(code: 0_u8);
}}
"
    )
}

#[test]
fn a_write_to_a_generic_state_keeps_the_guards_fact_of_a_cancellation() {
    assert_accepted(&update_beside_a_cancellation("", "state^.fired"));
}

#[test]
fn a_write_to_a_generic_state_keeps_a_reference_into_a_cancellation() {
    assert_accepted(&update_beside_a_cancellation(
        "    let flag = &state^.fired;\n",
        "flag^",
    ));
}

/// The write still ends what is known of its own root: the same statement
/// with one struct state, whose replacement takes its flag's fact away.
#[test]
fn a_write_to_a_state_ends_the_guards_fact_of_that_state() {
    let source = "struct Row {
  ready: Bool;
}

fn require_same(left: Bool, right: Bool) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn put(object: &Shared<Row>, value: Row) -> result: unit reads(object) waits {
  let yes = True();
  atomic inside = &object^ when inside^.ready {
    set inside^ = value;
    require_same(left: inside^.ready, right: yes);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let (failure, cited) = rejected(source);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert_eq!(cited, "require_same(left: inside^.ready, right: yes)");
}

/// [OWN-7, EFF-5] the same two roots are apart at one call, which writes the
/// whole generic state and reads the cancellation beside it.
#[test]
fn a_call_writes_a_generic_state_and_reads_the_cancellation_beside_it() {
    assert_accepted(
        "fn note<T: drop>(target: &T, stopped: &Bool, value: T) -> result: unit reads(stopped), writes(target) {
  if stopped^ {
    set target^ = move value;
  } else {
    release::<T>(value: move value);
  }
  return unit;
}

fn put<T: drop>(object: &Shared<T>, stop: &SharedRead<std::time::CancelState>, value: T) -> result: unit reads(object), reads(stop) waits {
  atomic inside = &object^, state = &stop^ {
    note::<T>(target: inside, stopped: &state^.fired, value: move value);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
",
    );
}

/// [OWN-7, SHARE-2] two states of one type are apart too: a write through a
/// writable cancellation formal keeps the guard's fact of the view beside it.
/// Only `std::time` may write such a state, so the definition is one of that
/// module's.
#[test]
fn a_write_to_a_cancellation_formal_keeps_the_guards_fact_of_another() {
    let inputs = crate::library::beside_cancellation(
        "fn require_same(left: Bool, right: Bool) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn update(a: Shared<CancelState>, b: SharedRead<CancelState>) -> result: unit pure waits {
  let yes = True();
  atomic x = &a, y = &b when y^.fired {
    set x^.fired = False();
    require_same(left: y^.fired, right: yes);
  }
  return unit;
}
",
    );
    check(&inputs, CompilerLimits::default()).expect("the fact of the other state is kept");
}

/// [OP-5, OWN-7] the guard's fact about the cancellation outlives the write of
/// the generic state beside it, so a test of the flag after the write is
/// decided and is rejected.
#[test]
fn a_test_of_the_cancellation_after_a_write_to_a_generic_state_is_decided() {
    let kept = "    require_same(left: state^.fired, right: yes);\n";
    let source = update_beside_a_cancellation("", "state^.fired").replace(
        kept,
        "    if state^.fired {\n      require_same(left: state^.fired, right: yes);\n    }\n",
    );
    let (failure, cited) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
    assert_eq!(cited, "state^.fired", "{failure}");
    let test = source.find("if state^.fired").unwrap() + "if ".len();
    assert_eq!(span(&failure).start, test, "{failure}");
}

/// The one line of `failure`'s text that begins with `field`, without it.
fn field_line(failure: &CompilationFailure, field: &str) -> String {
    let text = failure.to_string();
    text.lines()
        .find_map(|line| line.trim_start().strip_prefix(field))
        .map_or_else(|| format!("<no {field} in {text}>"), str::to_owned)
}

/// `items` with the blank line [FORM-2] asks for between two items.
fn spaced(items: &str) -> String {
    items
        .replace("}\nfn ", "}\n\nfn ")
        .replace("}\nstruct ", "}\n\nstruct ")
        .replace("}\nconst ", "}\n\nconst ")
        .replace(";\nfn ", ";\n\nfn ")
}

const ZERO_ROW: &str = "struct Row {
  cells: Array<u64, 2>;
  invariant(r): forall zero(k in 0_u64..r.cells.len): r.cells[k] == 0_u64;
}
";

/// [REL-3, REL-6, DIAG-1] a range type invariant's binder is a value, so an
/// instance a rejection writes is the clause over the place or the operand
/// that holds the value there: no `&`, and no `^` but a reference's own.
#[test]
fn a_rejected_range_invariant_is_written_over_the_value_at_each_site() {
    let need = "fn need(p: &Row) -> result: unit pure {\n  return unit;\n}\n";
    let zeroed =
        "  let cells = array_filled::<u64, 2>(value: 0_u64);\n  let row = Row(cells: cells);\n";
    let clause = |place: &str| format!("forall zero(k in 0_u64..{place}.len): {place}[k] == 0_u64");
    let mut wrong = Vec::new();
    for (site, items, expected) in [
        (
            "a construction",
            "fn build() -> result: Row pure {\n  let given = array_filled::<u64, 2>(value: 1_u64);\n  return Row(cells: given);\n}\n".to_owned(),
            clause("given"),
        ),
        (
            "an exit of a written parameter",
            "fn spoil(p: &Row) -> result: unit writes(p) {\n  set p^.cells[0_u64] = 1_u64;\n  return unit;\n}\n".to_owned(),
            clause("p^.cells"),
        ),
        (
            "a borrowed argument",
            format!("{need}fn spoil() -> result: unit pure {{\n{zeroed}  set row.cells[0_u64] = 1_u64;\n  need(p: &row);\n  return unit;\n}}\n"),
            clause("row.cells"),
        ),
        (
            "an argument by value",
            format!("fn take(p: Row) -> result: unit pure {{\n  return unit;\n}}\nfn spoil() -> result: unit pure {{\n{zeroed}  set row.cells[0_u64] = 1_u64;\n  take(p: row);\n  return unit;\n}}\n"),
            clause("row.cells"),
        ),
        (
            "a forwarded reference",
            format!("{need}fn spoil(q: &Row) -> result: unit writes(q) {{\n  set q^.cells[0_u64] = 1_u64;\n  need(p: q);\n  return unit;\n}}\n"),
            clause("q^.cells"),
        ),
        (
            "an argument that is a field",
            format!("struct Outer {{\n  held: Row;\n}}\n{need}fn spoil(o: Outer) -> result: unit pure {{\n  set o.held.cells[0_u64] = 1_u64;\n  need(p: &o.held);\n  return unit;\n}}\n"),
            clause("o.held.cells"),
        ),
        (
            "an argument that is an element",
            format!("{need}fn spoil(rows: &Array<Row, 3>, i: u64) -> result: unit writes(rows) contract {{\n  requires i < 3_u64;\n}} {{\n  set rows^[i].cells[0_u64] = 1_u64;\n  need(p: &rows^[i]);\n  return unit;\n}}\n"),
            clause("rows^[i].cells"),
        ),
        (
            "a returned value",
            "fn spoil(row: Row) -> result: Row pure {\n  set row.cells[1_u64] = 1_u64;\n  return row;\n}\n".to_owned(),
            clause("row.cells"),
        ),
        (
            "an atomic statement's target",
            "fn spoil(s: Shared<Row>) -> result: unit pure waits {\n  atomic a = &s {\n    set a^.cells[0_u64] = 1_u64;\n  }\n  return unit;\n}\n".to_owned(),
            clause("a^.cells"),
        ),
    ] {
        let source = spaced(&format!("{ZERO_ROW}{items}{MAIN}"));
        match judge(&source) {
            Ok(()) => wrong.push(format!("{site}: accepted")),
            Err(failure) => {
                let instance = field_line(&failure, "instance: ");
                if failure.rule_id() != Some("REL-6") || instance != expected {
                    wrong.push(format!("{site}: expected `{expected}`, got {failure}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-3, PRF-2, INV-2] programs that read a range type invariant's binder
/// as a value are accepted in bounds, guards, conclusions, through a `Box`
/// field, over a const generic, in a constant and in a named step; one edit
/// that breaks the relation is refused.
#[test]
fn a_range_invariant_over_the_value_is_proved_and_still_refused() {
    let bounded = "struct Row {
  cells: Array<u64, 4>;
  count: u64;
  top: u64;
  invariant within(r): r.count <= 4_u64;
  invariant(r): forall under(k in 0_u64..r.count) when r.top <= 9_u64: r.cells[k] <= r.top;
}
fn build() -> result: Row pure {
  let cells = array_filled::<u64, 4>(value: 4_u64);
  return Row(cells: cells, count: 2_u64, top: 4_u64);
}
";
    let sorted = "struct Row {
  cells: Array<u64, 4>;
  invariant(r): forall sorted(i in 0_u64..r.cells.len, j in i..r.cells.len): r.cells[i] <= r.cells[j];
}
fn build() -> result: Row pure {
  let cells = array_filled::<u64, 4>(value: 1_u64);
  return Row(cells: cells);
}
fn spoil(p: &Row) -> result: unit writes(p) {
  set p^.cells[3_u64] = p^.cells[3_u64];
  return unit;
}
";
    let boxed = "struct Row {
  cells: Box<Array<u64>>;
  invariant(r): forall zero(k in 0_u64..r.cells.inner.len): r.cells.inner[k] == 0_u64;
}
fn build() -> result: Row pure {
  let cells = box_array_filled::<u64>(count: 3_u64, value: 0_u64);
  return Row(cells: move cells);
}
";
    let generic = "struct Row<const n: u64> {
  cells: Array<u64, n>;
  invariant(r): forall zero(k in 0_u64..r.cells.len): r.cells[k] == 0_u64;
}
fn build() -> result: Row<2> pure {
  let cells = array_filled::<u64, 2>(value: 0_u64);
  return Row<2>(cells: cells);
}
";
    let constant = format!("{ZERO_ROW}const it: Row = Row(cells:[0_u64, 0_u64]);\n");
    let step = format!(
        "{ZERO_ROW}fn probe(row: &Row, i: u64) -> result: unit pure contract {{
  requires i < 2_u64;
}} {{
  invariant z: row^.cells[i] == 0_u64 {{
    use zero(row^, i);
  }}
  return unit;
}}
"
    );
    let mut wrong = Vec::new();
    for (case, items, from, to) in [
        (
            "a guard and a field bound",
            bounded.to_owned(),
            "count: 2_u64, top: 4_u64",
            "count: 2_u64, top: 3_u64",
        ),
        (
            "two bound variables",
            sorted.to_owned(),
            "set p^.cells[3_u64] = p^.cells[3_u64];",
            "set p^.cells[3_u64] = 0_u64;",
        ),
        (
            "a Box field",
            boxed.to_owned(),
            "count: 3_u64, value: 0_u64",
            "count: 3_u64, value: 1_u64",
        ),
        (
            "a const generic",
            generic.to_owned(),
            "(value: 0_u64)",
            "(value: 1_u64)",
        ),
        ("a constant", constant, "[0_u64, 0_u64]", "[0_u64, 1_u64]"),
        (
            "a named step",
            step,
            "row^.cells[i] == 0_u64 {",
            "row^.cells[i] == 1_u64 {",
        ),
    ] {
        let kept = spaced(&format!("{items}{MAIN}"));
        if let Err(failure) = judge(&kept) {
            wrong.push(format!("{case}: expected acceptance, got {failure}"));
        }
        assert!(kept.contains(from), "{case}: {from}");
        match judge(&kept.replace(from, to)) {
            Ok(()) => wrong.push(format!("{case}: the broken relation is accepted")),
            Err(failure) if !matches!(failure.rule_id(), Some("REL-6" | "INV-1" | "PRF-1")) => {
                wrong.push(format!("{case}: refused for another reason: {failure}"));
            }
            Err(_) => {}
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Judges `source`, which writes `^` after a value that is no reference, and
/// the source its TYPE-7 repair gives, with `written` replaced by `repaired`.
fn caret_repair(case: &str, source: &str, written: &str, repaired: &str) -> Option<String> {
    assert!(source.contains(written), "{case}: {written}");
    let failure = match judge(source) {
        Ok(()) => return Some(format!("{case}: accepted")),
        Err(failure) => failure,
    };
    let fix = field_line(&failure, "mechanical_fix: ");
    if failure.rule_id() != Some("TYPE-7") || !fix.contains(&format!("`{repaired}`")) {
        return Some(format!(
            "{case}: expected TYPE-7 naming `{repaired}`, got {failure}"
        ));
    }
    judge(&source.replacen(written, repaired, 1))
        .err()
        .map(|failure| format!("{case}: the repaired source is refused: {failure}"))
}

/// [TYPE-7, DIAG-5] `^` after a range type invariant's binder, or after a
/// field of it, in a bound, a guard, a conclusion or a subscript is refused,
/// and the repair it names compiles.
#[test]
fn a_caret_anywhere_in_a_range_invariant_has_a_repair_that_compiles() {
    let row = |clause: &str| {
        format!(
            "struct Row {{\n  cells: Array<u64, 4>;\n  count: u64;\n  invariant within(r): r.count < 4_u64;\n  {clause}\n}}\n{MAIN}"
        )
    };
    let boxed =
        |clause: &str| format!("struct Row {{\n  cells: Box<Array<u64>>;\n  {clause}\n}}\n{MAIN}");
    let mut wrong = Vec::new();
    for (case, source, written, repaired, named) in [
        (
            "a bound's field",
            row("invariant(r): forall z(k in 0_u64..r^.count): r.cells[k] == r.cells[k];"),
            "r^.count)",
            "r.count)",
            "r.count",
        ),
        (
            "a bound's measure",
            row("invariant(r): forall z(k in 0_u64..r^.cells.len): r.cells[k] == r.cells[k];"),
            "r^.cells.len",
            "r.cells.len",
            "r.cells.len",
        ),
        (
            "a guard",
            row(
                "invariant(r): forall z(k in 0_u64..r.cells.len) when r^.count < 4_u64: r.cells[k] == r.cells[k];",
            ),
            "when r^.count",
            "when r.count",
            "r.count",
        ),
        (
            "a right side",
            row("invariant(r): forall z(k in 0_u64..r.cells.len): r.cells[k] == r^.cells[k];"),
            "r^.cells[k]",
            "r.cells[k]",
            "r.cells[k]",
        ),
        (
            "a subscript",
            row(
                "invariant(r): forall z(k in 0_u64..r.cells.len): r.cells[r^.count] == r.cells[r.count];",
            ),
            "r^.count]",
            "r.count]",
            "r.count",
        ),
        (
            "an array field",
            row("invariant(r): forall z(k in 0_u64..r.cells.len): r.cells^[k] == r.cells[k];"),
            "r.cells^[k]",
            "r.cells[k]",
            "r.cells[k]",
        ),
        (
            "a Box field's element",
            boxed("invariant(r): forall z(k in 0_u64..r.cells.inner.len): r.cells^[k] == 0_u64;"),
            "r.cells^[k]",
            "r.cells.inner[k]",
            "r.cells.inner[k]",
        ),
        (
            "a Box field's measure",
            boxed("invariant(r): forall z(k in 0_u64..r.cells^.len): r.cells.inner[k] == 0_u64;"),
            "r.cells^.len",
            "r.cells.inner.len",
            "r.cells.inner.len",
        ),
        (
            "an ordinary invariant",
            row("invariant low(r): r^.count < 4_u64;"),
            "r^.count <",
            "r.count <",
            "r.count",
        ),
    ] {
        assert!(source.contains(written), "{case}: {written}");
        let failure = match judge(&source) {
            Ok(()) => {
                wrong.push(format!("{case}: accepted"));
                continue;
            }
            Err(failure) => failure,
        };
        let fix = field_line(&failure, "mechanical_fix: ");
        if failure.rule_id() != Some("TYPE-7") || !fix.contains(&format!("`{named}`")) {
            wrong.push(format!(
                "{case}: expected TYPE-7 naming `{named}`, got {failure}"
            ));
        } else if let Err(failure) = judge(&source.replacen(written, repaired, 1)) {
            wrong.push(format!("{case}: the repaired source is refused: {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7, DIAG-5] `^` after a value or a `Box` in a contract, a loop's
/// header and a body is refused, and the repair it names compiles.
#[test]
fn a_caret_after_a_value_elsewhere_has_a_repair_that_compiles() {
    let look = "fn look(v: &u64) -> result: u64 reads(v) {\n  return v^;\n}\n";
    let mut wrong = Vec::new();
    for (case, items, written, repaired) in [
        ("a Box's measure in a clause", "fn probe(owner: Box<Array<u64>>) -> result: unit pure contract {\n  requires 0_u64 < owner^.len;\n} {\n  return unit;\n}\n".to_owned(), "owner^.len", "owner.inner.len"),
        ("a Box element in a clause", "fn probe(owner: Array<Box<u64>, 2>) -> result: unit pure contract {\n  requires owner[0_u64]^ <= 5_u64;\n} {\n  return unit;\n}\n".to_owned(), "owner[0_u64]^", "owner[0_u64].inner"),
        ("a referenced Box in a clause", "fn probe(p: &Box<u64>) -> result: unit pure contract {\n  requires p^^ <= 5_u64;\n} {\n  return unit;\n}\n".to_owned(), "p^^", "p^.inner"),
        ("a referent's field in a clause", "struct P {\n  x: u64;\n}\nfn probe(p: &P) -> result: unit pure contract {\n  requires p^.x^ <= 5_u64;\n} {\n  return unit;\n}\n".to_owned(), "p^.x^", "p^.x"),
        ("a result in a postcondition", "fn probe(n: u64) -> result: u64 pure contract {\n  ensures result^ == n;\n} {\n  return n;\n}\n".to_owned(), "result^", "result"),
        ("a local invariant", "fn probe(n: u64) -> result: unit pure {\n  invariant low: n^ <= n;\n  return unit;\n}\n".to_owned(), "n^", "n"),
        ("a loop's header", "fn probe(n: u64) -> result: unit pure {\n  for (\n    i in 0_u64..n,\n    invariant low: i <= n^\n  ) {\n  }\n  return unit;\n}\n".to_owned(), "n^", "n"),
        ("a referenced Box read", "fn probe(p: &Box<u64>) -> result: u64 reads(p) {\n  let x = p^^;\n  return x;\n}\n".to_owned(), "p^^", "p^.inner"),
        ("a referent's field read", "struct P {\n  x: u64;\n}\nfn probe(p: &P) -> result: u64 reads(p) {\n  let v = p^.x^;\n  return v;\n}\n".to_owned(), "p^.x^", "p^.x"),
        ("a set of a value", "fn probe(n: u64) -> result: u64 pure {\n  set n^ = 1_u64;\n  return n;\n}\n".to_owned(), "n^", "n"),
        ("a set of a Box", "fn probe(owner: Box<u64>) -> result: unit pure {\n  set owner^ = 1_u64;\n  return unit;\n}\n".to_owned(), "owner^", "owner.inner"),
        ("a set of a field", "struct P {\n  x: u64;\n}\nfn probe(pair: P) -> result: P pure {\n  set pair.x^ = 1_u64;\n  return pair;\n}\n".to_owned(), "pair.x^", "pair.x"),
        ("an operand", "fn probe(n: u64) -> result: u64 pure {\n  let v = n^ +wrap 1_u64;\n  return v;\n}\n".to_owned(), "n^", "n"),
        ("a returned value", "fn probe(n: u64) -> result: u64 pure {\n  return n^;\n}\n".to_owned(), "n^", "n"),
        ("a Box's measure read", "fn probe(owner: Box<Array<u64>>) -> result: u64 pure {\n  let v = owner^.len;\n  return v;\n}\n".to_owned(), "owner^.len", "owner.inner.len"),
        ("a Box's element read", "fn probe(owner: Box<Array<u64>>) -> result: u64 pure contract {\n  requires 0_u64 < owner.inner.len;\n} {\n  let v = owner^[0_u64];\n  return v;\n}\n".to_owned(), "owner^[0_u64]", "owner.inner[0_u64]"),
        ("a Box's element borrowed", format!("{look}fn probe(owner: Box<Array<u64>>) -> result: u64 pure contract {{\n  requires 0_u64 < owner.inner.len;\n}} {{\n  let v = look(v: &owner^[0_u64]);\n  return v;\n}}\n"), "owner^[0_u64]", "owner.inner[0_u64]"),
        ("a constant read", "const k: u64 = 3_u64;\nfn probe() -> result: u64 pure {\n  let v = k^;\n  return v;\n}\n".to_owned(), "k^", "k"),
        ("a constant borrowed", format!("const k: u64 = 3_u64;\n{look}fn probe() -> result: u64 pure {{\n  let v = look(v: &k^);\n  return v;\n}}\n"), "k^", "k"),
    ] {
        let source = spaced(&format!("{items}{MAIN}"));
        wrong.extend(caret_repair(case, &source, written, repaired));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7, DIAG-5] a run of `Box` elements is no `Box`: a body that writes
/// `^` after one is refused, and no repair offers it a `Box`'s field. A range
/// reference's run is refused as a referent used whole [TYPE-7]; a segment's
/// or a page's run selector is no base of `^` [OP-4].
#[test]
fn a_caret_after_a_run_of_boxes_in_a_body_offers_no_box_field() {
    let look = "fn look(v: &[Box<u64>]) -> result: unit pure {\n  return unit;\n}\n";
    let segments = |body: &str| {
        format!(
            "fn probe(s: &Segments<Box<u64>>) -> result: unit reads(s) contract {{\n  requires 0_u64 < s^.len;\n  requires 0_u64 < s^[0_u64].len;\n}} {{\n{body}  return unit;\n}}\n"
        )
    };
    let range = |body: &str| {
        format!(
            "fn probe(xs: &[Box<u64>]) -> result: unit reads(xs) {{\n{body}  return unit;\n}}\n"
        )
    };
    let paged = |body: &str| {
        format!(
            "fn probe(w: &Paged<Box<u64>>) -> result: unit reads(w) contract {{\n  requires 0_u64 < w^.pages.len;\n  requires 0_u64 < w^.pages[0_u64].len;\n}} {{\n{body}  return unit;\n}}\n"
        )
    };
    let mut wrong = Vec::new();
    for (case, rule, items) in [
        (
            "a segment's measure",
            "OP-4",
            segments("  let n = s^[0_u64]^.len;\n"),
        ),
        (
            "a segment's element",
            "OP-4",
            segments("  let n = s^[0_u64]^[0_u64].inner;\n"),
        ),
        (
            "a segment borrowed",
            "OP-4",
            format!("{look}{}", segments("  look(v: &s^[0_u64]^);\n")),
        ),
        (
            "a range's measure",
            "TYPE-7",
            range("  let n = xs^^.len;\n"),
        ),
        (
            "a range's element",
            "TYPE-7",
            range("  let n = xs^^[0_u64].inner;\n"),
        ),
        (
            "a range borrowed",
            "TYPE-7",
            format!("{look}{}", range("  look(v: &xs^^);\n")),
        ),
        (
            "a page's measure",
            "OP-4",
            paged("  let n = w^.pages[0_u64]^.len;\n"),
        ),
    ] {
        match judge(&spaced(&format!("{items}{MAIN}"))) {
            Ok(()) => wrong.push(format!("{case}: accepted")),
            Err(failure) => {
                let text = failure.to_string();
                if failure.rule_id() != Some(rule) || text.contains("a Box's content") {
                    wrong.push(format!(
                        "{case}: expected {rule} and no Box field, got {text}"
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
