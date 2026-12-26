#![allow(clippy::panic)]
//! The draft's shared-state and relation-formation rules beside the active
//! ones: each source is judged under both, and the draft's verdict is the one
//! its rules give.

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
mod effect_order;
mod expansion;
mod function_parameters;
mod given_and_ranged;
mod grammars;
mod join_part_places;
mod join_parts;
mod joined_references;
mod library;
mod library_programs;
mod lock_units;
mod map_overlap;
mod map_key_sets;
mod moved_clause_corners;
mod moved_clauses;
mod misplaced_types;
mod measures;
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

use super::{check_under, compile_under};
use crate::semantic::draft_decisions::{Decision, keeping};
use crate::{
    CompilationFailure, CompilationStage, CompilerLimits, RuleSet,
    SourceInput,
};

/// The type of a parameter `loose`, which has [`judge`] leave its function to
/// the active verdict.
const LOOSE: &str = "struct Loose {
  cells: Array<u64, 2>;
}

";

/// An obligation of a function with a parameter of the type [`LOOSE`]
/// declares, which the active checker discharges: a write of the range `out`.
const KEPT: &str = "  for (spot in 0_u64..2_u64) {
    if spot < out^.len {
      set out^[spot] = spot;
    }
  }
";

/// The verdict on `source`. A function with a parameter named `loose` keeps
/// the active verdict, as one the new checker does not decide does.
fn judge(source: &str, rule_set: RuleSet) -> Result<(), CompilationFailure> {
    keeping("loose", || {
        check_under(
            &[SourceInput::new("draft.wf", source.as_bytes())],
            CompilerLimits::default(),
            rule_set,
        )
    })
}

/// Whether `function` keeps the active verdict in every decision of `made`,
/// and there is one.
fn stays_active(made: &[(String, Decision)], function: &str) -> bool {
    let mut own = made.iter().filter(|(name, _)| name == function).peekable();
    own.peek().is_some() && own.all(|(_, decision)| matches!(decision, Decision::Kept { .. }))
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

/// The rejection `source` meets under `rule_set`, with the bytes it cites.
fn rejected(source: &str, rule_set: RuleSet) -> (CompilationFailure, &str) {
    let failure = judge(source, rule_set)
        .expect_err("the source is rejected under the rule set the test names");
    let cited = &source[span(&failure)];
    (failure, cited)
}

fn assert_accepted(source: &str, rule_set: RuleSet) {
    if let Err(failure) = judge(source, rule_set) {
        panic!("expected acceptance under {rule_set:?}, got {failure}");
    }
}

// [REF-1, REF-2] On the third pass the first element of the new range
// replaces the parent of the field selected in the previous pass.
const STALE_TARGET: &str =
    include_str!("../../../../tests/conformance/next/cases/ref2-neg-loop-new-root-stale-target.wf");

fn check_saved_projection(rules: RuleSet) {
    let (failure, at) = rejected(STALE_TARGET, rules);
    assert_eq!(failure.rule_id(), Some("REF-2"), "{failure}");
    assert_eq!(failure.kind_name(), Some("InvalidReferenceUse"), "{failure}");
    assert_eq!(at, "y^", "{failure}");
}

#[test]
fn active_rejects_a_stale_projection_on_a_new_loop_root() {
    check_saved_projection(RuleSet::Active);
}

#[test]
fn draft_rejects_a_stale_projection_on_a_new_loop_root() {
    check_saved_projection(RuleSet::Draft);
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&early, rules);
    }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(source, rules);
    }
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
        for rules in [RuleSet::Active, RuleSet::Draft] {
            assert_accepted(&source, rules);
        }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (failure, at) = rejected(source, rules);
        assert_eq!(failure.rule_id(), Some("REF-2"), "{rules:?}: {failure}");
        assert_eq!(at, "x^", "{rules:?}: {failure}");
    }
}

/// [REF-2] The use is rejected at the whole `place` that holds it, under
/// both rule sets.
fn assert_invalid_use_at(source: &str, place: &str) {
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (failure, at) = rejected(source, rules);
        assert_eq!(failure.rule_id(), Some("REF-2"), "{rules:?}: {failure}");
        assert_eq!(failure.kind_name(), Some("InvalidReferenceUse"), "{rules:?}: {failure}");
        assert_eq!(at, place, "{rules:?}: {failure}");
    }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&control, rules);
    }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&control, rules);
    }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&control, rules);
    }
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
    for rules in [RuleSet::Active, RuleSet::Draft] {
        assert_accepted(&control, rules);
    }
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
/// The active fixture alone cannot check the draft's formation diagnostic.
#[test]
fn a_proof_read_before_its_join_fails_at_the_read() {
    let source = include_str!("../../../../tests/conformance/cases/wait3-neg-proof-does-not-join.wf");
    let (failure, at) = rejected(source, RuleSet::Draft);
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-5"), "{text}");
    assert_eq!(at, "pending", "{text}");
    let read = source.find("pending >= 0_u8").unwrap();
    assert_eq!(failure.source_coordinate().unwrap().start().value(), read as u64);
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

/// [SHARE-2] under the draft's rules a statement names one target whose state
/// may change more than once, each target a handle place alone: a second such
/// target is refused at its place, and an entry or a
/// key-set target at its index atom. The active rules accept all three.
#[test]
fn draft_rules_refuse_a_second_target_and_a_target_that_names_entries() {
    for (header, cited) in [
        (TWO_TARGETS, "second"),
        (ENTRY_TARGET, "name"),
        (KEY_SET_TARGET, "keys"),
    ] {
        let source = format!("{header}{MAIN}");
        assert_accepted(&source, RuleSet::Active);
        let (failure, at) = rejected(&source, RuleSet::Draft);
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

/// [TYPE-9, OP-4] under the draft's rules a map is an ordinary value: a
/// field of a shared state, whose entries the block selects by key and by
/// key set, and a local made by `map_new`. The active rules place a map only
/// as a shared object's state; a source that calls `map_new` stops at that
/// name in their resolution, before any placement is judged, so their TYPE-9
/// refusal is shown on the store without it.
#[test]
fn draft_rules_place_a_map_as_an_ordinary_value() {
    assert_accepted(
        &format!("{STORE_WITH_A_MAP_FIELD}{MAIN_MAKING_THE_STORE}"),
        RuleSet::Draft,
    );
    let (failure, _) = rejected(&format!("{STORE_WITH_A_MAP_FIELD}{MAIN}"), RuleSet::Active);
    assert_eq!(failure.rule_id(), Some("TYPE-9"), "{failure}");
    // The stopped branch's program of maps in every position: an array field
    // of a shared state, a local, an Option payload, a Box, another map's
    // entry and a frozen object. The active rules stop it at its first
    // `map_new`.
    let every_position = include_str!("../../../../tests/programs/next/map_values.wf");
    assert_accepted(every_position, RuleSet::Draft);
    let (failure, at) = rejected(every_position, RuleSet::Active);
    assert_eq!(failure.kind_name(), Some("UnresolvedUse"), "{failure}");
    assert!(at.starts_with("map_new"), "{failure}");
}

/// [SHARE-1, PRE-1] the draft's prelude makes a map with `map_new` and has
/// no `shared_map_new`; the active prelude is the other way round.
#[test]
fn each_prelude_names_its_own_map_constructor() {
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
    assert_accepted(&shared, RuleSet::Active);
    assert_accepted(&plain, RuleSet::Draft);
    for (source, rule_set, name) in [
        (&shared, RuleSet::Draft, "shared_map_new"),
        (&plain, RuleSet::Active, "map_new"),
    ] {
        let (failure, at) = rejected(source, rule_set);
        assert_eq!(failure.stage(), CompilationStage::Resolution, "{failure}");
        assert_eq!(failure.kind_name(), Some("UnresolvedUse"), "{failure}");
        assert!(at.starts_with(name), "{failure}");
    }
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
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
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
/// under the draft's rules the affine witness, which the active rules accept,
/// and the range witness are both refused at the statement [REL-6], with the
/// broken instance. A block that rebinds its binding and leaves the state
/// whole is accepted.
#[test]
fn draft_rules_owe_the_state_its_invariant_after_a_rebinding() {
    for witness in [REBOUND_AFFINE, REBOUND_RANGE] {
        let source = format!("{witness}{MAIN}");
        let (failure, at) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert!(at.starts_with("atomic a = &state {"), "{failure}");
    }
    let affine = format!("{REBOUND_AFFINE}{MAIN}");
    let (failure, _) = rejected(&affine, RuleSet::Draft);
    assert_eq!(failure.kind_name(), Some("UndischargedRelation"), "{failure}");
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
    let mended = affine.replace("    set a = &fresh;", "    set a^.low = 0_u64;\n    set a^.high = 1_u64;\n    set a = &fresh;");
    let whole = affine.replace("    let top = a^.high;\n    set a^.low = top;\n", "");
    assert_accepted(&mended, RuleSet::Draft);
    assert_accepted(&whole, RuleSet::Draft);
    // The active rules accept the affine witness, and cite [TYPE-11] for the
    // same block when it breaks the state through a copy (below).
    assert_accepted(&affine, RuleSet::Active);
    // The control: the same block over a state with no type invariant.
    let control = REBOUND_AFFINE.replace("  invariant ordered(pair): pair.low < pair.high;\n", "");
    assert_accepted(&format!("{control}{MAIN}"), RuleSet::Draft);
}

/// [REL-6] under the draft's rules the state's invariant is owed where the
/// block leaves it once the binding is rebound, and [REF-1] makes a reference
/// variable's target at a join the union of what its incoming edges name, so
/// a block that breaks the state and then rebinds on both arms of an `if`
/// leaves the state as unproved as the straight-line witness does.
#[test]
fn draft_rules_owe_the_state_its_invariant_after_a_rebinding_on_every_arm() {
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
    let (failure, at) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert!(at.starts_with("atomic a = &state {"), "{failure}");
}

/// [TYPE-11] each edge leaving the block owes the invariant of the binding's
/// referent, the state, and [ENT-5] kills every fact about a place a write may
/// overlap. A write through a copy of the binding breaks the state as a write
/// through the binding does, whether or not the copy is rebound afterwards,
/// so both rule sets refuse it: the binding itself is never rebound here.
#[test]
fn a_write_through_a_rebound_copy_of_the_binding_breaks_the_state_under_both_rule_sets() {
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
    for (rule_set, rule) in [(RuleSet::Active, "TYPE-11"), (RuleSet::Draft, "REL-6")] {
        let (failure, at) = rejected(&source, rule_set);
        assert_eq!(
            failure.rule_id(),
            Some(rule),
            "{rule_set:?}: {failure}"
        );
        assert!(
            at.starts_with("atomic a = &state {"),
            "{rule_set:?}: {failure}"
        );
    }
}

/// [MOD-8] a check under the draft's rules reads and writes no cache: the
/// active verdict a cache holds stands before and after the draft's
/// rejection of the same source.
#[test]
fn a_draft_check_leaves_the_active_cache_alone() {
    let directory = super::super::tests::CacheDirectory::new("draft-rules");
    let cache = directory.open();
    let source = format!("{REBOUND_AFFINE}{MAIN}");
    let inputs = [SourceInput::new("draft.wf", source.as_bytes())];
    crate::check_with_cache(&inputs, CompilerLimits::default(), &cache)
        .expect("the active rules accept the affine witness");
    let (failure, _) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    crate::check_with_cache(&inputs, CompilerLimits::default(), &cache)
        .expect("the active verdict is unchanged after the draft check");
}

/// [SHARE-2] a program both rule sets form alike lowers to the same module
/// under each.
#[test]
fn a_program_without_a_map_emits_the_same_module_under_both_rule_sets() {
    let limits = CompilerLimits::default();
    let common = "fn main() -> status: std::process::ExitStatus pure waits {
  let state = shared_new::<u64>(value: 5_u64);
  let seen = 0_u64;
  atomic a = &state {
    set a^ = a^ +wrap 1_u64;
    set seen = a^;
  }
  if seen != 6_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
";
    let inputs = [SourceInput::new("common.wf", common.as_bytes())];
    let active = compile_under(&inputs, limits, RuleSet::Active)
        .expect("the active rules compile the program")
        .into_string();
    let draft = compile_under(&inputs, limits, RuleSet::Draft)
        .expect("the draft's rules compile the program")
        .into_string();
    let differing = active
        .lines()
        .zip(draft.lines())
        .filter(|(active, draft)| active != draft)
        .take(3)
        .collect::<Vec<_>>();
    assert!(active == draft, "the two modules differ, first in {differing:#?}");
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
/// block and in a callee, under either rule set; a match on a local map's
/// entry is an own-mode place, whose bare use [OWN-16] refuses since it would
/// take the value out of the map.
#[test]
fn a_match_through_a_reference_reads_an_entry_in_place() {
    let source = format!("{ENTRY_MATCHED_THROUGH_A_REFERENCE}{MAIN}");
    assert_accepted(&source, RuleSet::Active);
    assert_accepted(&source, RuleSet::Draft);
    let (failure, at) = rejected(ENTRY_MATCHED_AS_AN_OWN_PLACE, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("OWN-16"), "{failure}");
    assert!(at.starts_with("table[a]"), "{failure}");
}

/// [REL-5] each relation below fails a condition the formation judges on the
/// relation alone, and the active checker refuses it at the same relation.
/// Under the draft's rules it is rejected at the refused node with the
/// place, the condition, the reason and the form; under the active rules its
/// rejection is unchanged. The cases include every one the verdict ledger
/// targets at REL-5 from a rule whose map rows include REL-5, with the
/// condition its line names, and the one it targets at REL-5 from OP-5,
/// whose rows do not. A generic function's relation is formed at its
/// symbolic instance, a value of a type parameter taken as an integer, so
/// `.count` below a value of `T` is a step that value does not have [REL-3].
#[test]
fn draft_rules_reject_a_relation_not_formed_with_its_condition() {
    let cases: [(&str, &str, &str, u32, &str); 15] = [
        (
            include_str!("../../../../tests/conformance/cases/range1-neg-three-binders.wf"),
            "RANGE-1",
            "Requirement",
            5,
            "ManyBinders",
        ),
        (
            include_str!("../../../../tests/conformance/cases/range1-neg-vacuous-guard-variant.wf"),
            "RANGE-1",
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-vacuous-not-guard-variant.wf"
            ),
            "RANGE-1",
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../../tests/conformance/cases/range1-neg-vacuous-two-variants.wf"),
            "RANGE-1",
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../../tests/conformance/cases/type11-neg-no-binder-datum.wf"),
            "TYPE-11",
            "TypeInvariant",
            4,
            "BinderUnread",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-unchanged-readonly-parameter.wf"
            ),
            "RANGE-1",
            "Postcondition",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-unchanged-loop-invariant.wf"
            ),
            "RANGE-1",
            "LoopHeaderInvariant",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!("../../../../tests/conformance/cases/range1-neg-unchanged-requirement.wf"),
            "RANGE-1",
            "Requirement",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-unchanged-type-invariant.wf"
            ),
            "RANGE-1",
            "TypeInvariant",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-unchanged-result-rooted.wf"
            ),
            "RANGE-1",
            "Postcondition",
            2,
            "NoTwoVersions",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range1-neg-variant-integer-operand.wf"
            ),
            "RANGE-1",
            "Requirement",
            2,
            "NotAVariant",
        ),
        (
            include_str!("../../../../tests/conformance/cases/range1-neg-variant-undeclared.wf"),
            "RANGE-1",
            "Requirement",
            2,
            "NotAVariant",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/range2-neg-bool-guard-undefined-payload.wf"
            ),
            "RANGE-1",
            "Requirement",
            5,
            "ConflictingVariants",
        ),
        (
            include_str!("../../../../tests/conformance/cases/call4-neg-type-parameter-step.wf"),
            "FN-9",
            "Postcondition",
            1,
            "NoSuchStep",
        ),
        (
            include_str!(
                "../../../../tests/conformance/cases/op5-neg-unused-formal-formation-3.wf"
            ),
            "OP-5",
            "Requirement",
            1,
            "NotARelation",
        ),
    ];
    for (source, active, place, condition, reason) in cases {
        let (failure, _) = rejected(source, RuleSet::Active);
        assert_eq!(failure.rule_id(), Some(active), "{failure}");
        let (failure, cited) = rejected(source, RuleSet::Draft);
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

/// [REL-2, REL-5] under the draft's rules a truth value written alone is no
/// relation, as a clause, as a truth row's operand or through a definition's
/// name, and is refused where it is written with no repair; a definition that
/// names a comparison stays a relation, and two truth values compare. The
/// active rules admit each form [FN-8].
#[test]
fn draft_rules_refuse_a_bare_truth_value_in_a_contract() {
    let source = |contract: &str| {
        format!(
            "fn guarded(flag: Bool, other: Bool, low: u64, high: u64) -> result: u64 pure contract {{\n{contract}}} {{\n  return 0_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    for (contract, form) in [
        ("  requires flag;\n", "flag"),
        ("  define both = bor(flag, other);\n  requires both;\n", "flag"),
        ("  define below = low < high;\n  define both = band(below, other);\n  requires both;\n", "other"),
        ("  define off = bnot(other);\n  requires off;\n", "other"),
        ("  define named = flag;\n  requires named;\n", "named"),
        ("  ensures flag;\n", "flag"),
    ] {
        let source = source(contract);
        if !contract.contains("ensures") {
            assert_accepted(&source, RuleSet::Active);
        }
        let (failure, cited) = rejected(&source, RuleSet::Draft);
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
        assert_accepted(&source(contract), RuleSet::Draft);
    }
}

/// [REL-1, REL-2, REL-5] a truth value a clause reads is no relation however
/// its read is written: behind a reference, a field or an element, or in a
/// type invariant.
#[test]
fn draft_rules_refuse_a_bare_truth_value_read_through_a_path() {
    for (items, form) in [
        ("fn probe(flag: &Bool) -> result: unit reads(flag) contract {\n  requires flag^;\n} {\n  let seen = flag^;\n  return unit;\n}\n", "flag^"),
        ("struct Pair {\n  low: u64;\n  on: Bool;\n}\n\nfn probe(pair: Pair) -> result: unit pure contract {\n  requires pair.on;\n} {\n  return unit;\n}\n", "pair.on"),
        ("fn probe(flags: &Array<Bool, 4>) -> result: unit reads(flags) contract {\n  requires bnot(flags^[1_u64]);\n} {\n  let seen = flags^[1_u64];\n  return unit;\n}\n", "flags^[1_u64]"),
        ("struct Switch {\n  serial: u64;\n  on: Bool;\n  invariant lit(switch): switch.on;\n}\n", "switch.on"),
    ] {
        let source = format!("{items}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n");
        let (failure, cited) = rejected(&source, RuleSet::Draft);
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
fn draft_rules_prove_an_entry_subscript_at_every_selected_exit() {
    let source = |body: &str| {
        format!(
            "fn append_row(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> writes(rows.len), writes(rows.next) contract {{\n  requires rows^.len < rows^.cap;\n  ensures when Some(value: v): v <= entry(rows)^[i].len;\n}} {{\n{body}}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    let append = "    let fresh = slots_new::<u8, 8>();\n    place_back(window: rows, value: move fresh);\n";
    let some = "return Some<u64>(value: 0_u64);\n";
    let none = "return None<u64>();\n";
    let before = format!("  if i < rows^.len {{\n{append}    {some}  }}\n  {none}");
    assert_accepted(&source(&before), RuleSet::Draft);
    let after = format!("{}  if i < rows^.len {{\n    {some}  }}\n  {none}", append.replace("    ", "  "));
    let two = format!("  if i < rows^.len {{\n{append}    {some}  }}\n  {some}");
    for body in [after, two] {
        let source = source(&body);
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{body}{failure}");
        assert!(cited.contains('i'), "{cited}: {failure}");
    }
}

/// [REL-1, OP-16] the draft reads `!=` of two Bools in a range relation as
/// the complement of their equality, so the relation forms, where the active
/// formation refuses it.
#[test]
fn draft_rules_form_a_range_disequality_of_two_bools() {
    let source =
        include_str!("../../../../tests/conformance/cases/range1-neg-equality-bool-disequality.wf");
    let (failure, _) = rejected(source, RuleSet::Active);
    assert_eq!(failure.rule_id(), Some("RANGE-1"), "{failure}");
    assert_accepted(source, RuleSet::Draft);
}

/// [REL-3] a generic function's relation is formed at its symbolic instance,
/// a value of a type parameter taken as an integer, and again at each
/// concrete instance, where a form its use does not admit makes that
/// instance inactive: `value <= value` over `T: copy` forms, and its
/// instance at `Bool` is no rejection. A form the symbolic instance refuses
/// is one: `.count` below a value of `T` selects nothing an integer has.
/// The template is called at no instance, whose active judgment could stop
/// the unit before the symbolic instance is judged.
#[test]
fn draft_rules_judge_a_generic_relation_at_its_symbolic_instance() {
    let source = "fn probe<T: copy>(value: T) -> result: u8 pure contract {\n  requires forall reflexive(q in 0_u64..1_u64): value <= value;\n} {\n  return 0_u8;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  let value = True();\n  let code = probe::<Bool>(value: value);\n  return std::process::exit_status(code: code);\n}\n";
    assert_accepted(source, RuleSet::Draft);
    let source = format!(
        "struct Holder<T> {{\n  item: T;\n  serial: u64;\n}}\n\nfn hold<T>(item: T) -> result: Holder<T> pure contract {{\n  ensures result.item.count == 0_u64;\n}} {{\n  let made = Holder<T>(item: move item, serial: 0_u64);\n  return move made;\n}}\n{MAIN}"
    );
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
    assert_eq!(cited, ".count", "{failure}");
}

/// A conformance case by name, with its source.
macro_rules! case {
    ($name:literal) => {
        (
            $name,
            include_str!(concat!("../../../../tests/conformance/cases/", $name, ".wf")),
        )
    };
}

/// The rule `source`'s rejection under `rule_set` cites, and the bytes it
/// marks.
fn cited_span(source: &str, rule_set: RuleSet) -> (Option<&'static str>, Range<usize>) {
    let failure = judge(source, rule_set)
        .expect_err("the source is rejected under the rule set the test names");
    (failure.rule_id(), span(&failure))
}

/// [DIAG-4] where the active checker rejects a relation at the node the
/// draft's formation refuses, or at a node containing it, by a rule the
/// draft defines before REL-5 that itself rejects that form, the one
/// rejection there is that earlier rule's: a run referent read whole, or a
/// reference not followed by `^`, is TYPE-7's, and a measure the type lacks
/// is TYPE-5's. A borrow or move of such a referent is refused as no value at
/// the borrow or move itself, a node distinct from the place TYPE-7 rejects
/// inside it, so REL-5 stands at its own node there. A rule that rejects
/// nothing precedes nothing: the active OP-5's requirement of a Bool is the
/// draft's REL-2, which states no rejection, so its relations cite REL-5.
/// Every case's outcome is compared before any is reported.
///
/// `type7-neg-atomic-entries-implicit-header-measure` makes its map with
/// `shared_map_new`, which the draft's prelude does not have, so under the
/// draft's rules it stops at OP-1 before its relation. Its entries are read
/// under the draft's rules in the draft's spelling, a map made by `map_new`
/// and shared by `shared_new`, whose entries a reference holds.
#[test]
fn draft_rules_cite_an_earlier_rule_at_the_same_node() {
    // The case, the active rule and the draft's: an earlier rule at the
    // same node, or REL-5 at a node holding the earlier rule's node inside.
    let cases = [
        (case!("type7-neg-range-referent-contract"), "TYPE-7", "TYPE-7"),
        (case!("type7-neg-range-referent-contract-indexed-field"), "TYPE-7", "TYPE-7"),
        (case!("type7-neg-range-referent-invariant"), "TYPE-7", "TYPE-7"),
        (case!("type7-neg-range-referent-range-clause"), "TYPE-7", "TYPE-7"),
        (case!("type5-neg-absent-array-measure-in-factor"), "TYPE-5", "TYPE-5"),
        (case!("type5-neg-absent-runtime-array-measure-in-factor"), "TYPE-5", "TYPE-5"),
        (case!("type7-neg-range-referent-range-borrow"), "TYPE-7", "REL-5"),
        (case!("type7-neg-range-referent-range-move"), "TYPE-7", "REL-5"),
        (case!("fn8-neg-requires-non-bool-check"), "OP-5", "REL-5"),
        (case!("op5-neg-unused-formal-formation-3"), "OP-5", "REL-5"),
    ];
    let mut wrong = Vec::new();
    for ((name, source), active_rule, draft_rule) in cases {
        let (active, at) = cited_span(source, RuleSet::Active);
        let (draft, draft_at) = cited_span(source, RuleSet::Draft);
        let placed = match draft_rule {
            "REL-5" if active_rule == "TYPE-7" => {
                draft_at != at && draft_at.start <= at.start && at.end <= draft_at.end
            }
            "REL-5" => true,
            _ => draft_at == at,
        };
        if active != Some(active_rule) || draft != Some(draft_rule) || !placed {
            wrong.push(format!(
                "{name}: active {active:?} at `{}`, draft {draft:?} at `{}`",
                &source[at],
                &source[draft_at]
            ));
        }
    }
    let (name, source) = case!("type7-neg-atomic-entries-implicit-header-measure");
    let (active, at) = cited_span(source, RuleSet::Active);
    if active != Some("TYPE-7") || &source[at.clone()] != "es.len" {
        wrong.push(format!("{name}: active {active:?} at `{}`", &source[at]));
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
    let (draft, draft_at) = cited_span(respelled, RuleSet::Draft);
    if draft != Some("TYPE-7") || &respelled[draft_at.clone()] != "es.len" {
        wrong.push(format!(
            "{name} in the draft's spelling: draft {draft:?} at `{}`",
            &respelled[draft_at]
        ));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7] a reference not followed by `^`, or a run read whole, is rejected
/// with its own reason and repair, where the active checker stops earlier in
/// the relation at a form the draft admits, here the operation `iand`, as
/// where it stops at the same place, and in a definition.
#[test]
fn the_draft_says_how_to_read_a_reference_a_relation_reads_whole() {
    let mut wrong = Vec::new();
    for (clauses, cited, kind, fix) in [
        ("  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= n;\n", "n", "MissingDereference", "write `n^`"),
        ("  requires m <= n;\n", "n", "MissingDereference", "write `n^`"),
        ("  define sum = iand(m, 3_u64) + n;\n  requires sum <= m;\n", "n", "MissingDereference", "write `n^`"),
        ("  requires forall low(j in 0_u64..4_u64): iand(m, 3_u64) <= xs.len;\n", "xs.len", "MissingDereference", "write `xs^.len`"),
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
        let (failure, at) = rejected(&source, RuleSet::Draft);
        let text = format!("{failure}\n");
        if (failure.rule_id(), failure.kind_name(), at) != (Some("TYPE-7"), Some(kind), cited)
            || !text.contains(&format!("\n  mechanical_fix: {fix}\n"))
        {
            wrong.push(format!("{clauses}{text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Why a relation's outcome under the draft's rules is not a REL-5
/// rejection with `condition` and `reason`, or `None` where it is one.
fn not_rel5(source: &str, condition: u32, reason: &str) -> Option<String> {
    let failure = match judge(source, RuleSet::Draft) {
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

/// [REL-5] condition 2: a value equality's two sides are of one equality
/// type [OP-16]. The draft's type property table [TYPE-12] gives `Box<T>`,
/// `Array<T>` with no constant length and `f64` the `==` cell `no`, and OP-16
/// makes a struct whose declaration removes a capability no equality type
/// even where each field is one, so each relation below fails condition 2.
/// No rule the draft defines before REL-5 rejects a value equality, so the
/// rejection is REL-5's [DIAG-4].
#[test]
fn draft_rules_refuse_a_value_equality_of_a_type_that_has_no_equality() {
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

/// [REL-2] a constant is a typed integer literal, a named const or an
/// integer const generic, and `*` is admitted where at least one of its two
/// factors is a constant expression; [MSR-6] a relation admits a const
/// generic as a constant, symbolic at the symbolic instance. So `n * x` and
/// `n * n` over a const generic `n` are forms REL-5 condition 1 admits, and
/// the draft's rules print no REL-5 for them.
#[test]
fn draft_rules_admit_a_product_with_a_const_generic_factor() {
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
        .filter_map(|(name, source)| match judge(source, RuleSet::Draft) {
            Err(failure) if failure.rule_id() == Some("REL-5") => Some(format!("{name}: {failure}")),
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
fn draft_rules_form_range_relations_whose_variants_do_not_conflict() {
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
        for rule_set in [RuleSet::Active, RuleSet::Draft] {
            if let Err(failure) = judge(&source, rule_set) {
                wrong.push(format!("{clause}\n  under {rule_set:?}: {failure}"));
            }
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
fn draft_rules_judge_a_range_invariant_by_every_read_of_its_binder() {
    let declared = |invariant: &str| {
        format!("struct Cells {{\n  cells: Array<u64, 4>;\n  {invariant}\n}}\n{MAIN}")
    };
    let mut wrong = Vec::new();
    for invariant in [
        "invariant(c): forall bounded(k in 0_u64..c^.cells.len): k < 4_u64;",
        "invariant(c): forall zeroes(k in 0_u64..4_u64) when c^.cells[k] == 0_u64: k < 4_u64;",
    ] {
        if let Err(failure) = judge(&declared(invariant), RuleSet::Draft) {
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
fn the_draft_cites_the_specific_pending_read() {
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
        let (failure, at) = rejected(&source, RuleSet::Draft);
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-5"), "{case}: {text}");
        assert_eq!(at, read, "{case}: {text}");
        assert!(text.contains(&format!("binding: {read}")), "{case}: {text}");
        assert!(text.contains(join), "{case}: {text}");
    }
}

#[test]
fn the_draft_cites_only_the_multiplier_token() {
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
    let (failure, at) = rejected(source, RuleSet::Draft);
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{text}");
    assert_eq!(at, "pending", "{text}");
    assert_eq!(failure.source_coordinate().unwrap().start().value(), source.find("pending times").unwrap() as u64);
    assert!(text.contains("binding: pending") && text.contains("let seen = pending;"), "{text}");
    assert!(text.contains("let pending = spawn worker();"), "{text}");
}
