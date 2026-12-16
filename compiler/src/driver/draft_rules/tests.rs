#![allow(clippy::panic)]
//! The draft's shared-state and relation-formation rules beside the active
//! ones: each source is judged under both, and the draft's verdict is the one
//! its rules give.

use std::ops::Range;

use super::{check_under, compile_under};
use crate::{
    CompilationFailure, CompilationFailureKind, CompilationStage, CompilerLimits, RuleSet,
    SourceInput,
};

fn judge(source: &str, rule_set: RuleSet) -> Result<(), CompilationFailure> {
    check_under(
        &[SourceInput::new("draft.wf", source.as_bytes())],
        CompilerLimits::default(),
        rule_set,
    )
}

/// The rejection `source` meets under `rule_set`, with the bytes it cites.
fn rejected(source: &str, rule_set: RuleSet) -> (CompilationFailure, &str) {
    let failure = judge(source, rule_set)
        .expect_err("the source is rejected under the rule set the test names");
    let coordinate = failure
        .source_coordinate()
        .expect("a source rejection cites the source");
    let start = usize::try_from(coordinate.start().value()).expect("offset fits");
    let end = usize::try_from(coordinate.end().value()).expect("offset fits");
    (failure, &source[start..end])
}

fn assert_accepted(source: &str, rule_set: RuleSet) {
    if let Err(failure) = judge(source, rule_set) {
        panic!("expected acceptance under {rule_set:?}, got {failure}");
    }
}

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

#[test]
fn observes_same_named_result_variant_routes() {
    use std::io::{self, Write};

    use crate::semantic::kernel::{relation, state};

    macro_rules! case {
        ($name:literal, $failure:expr, $selection:expr) => {
            (
                $name,
                include_str!(concat!(
                    "../../../../proof/Fixtures/RouteAmbiguityCases/",
                    $name,
                    ".wf"
                )),
                $failure,
                $selection,
            )
        };
    }
    let invalid = Some(("FN-9", "InvalidPostconditionSelector", "Some(value: payload)"));
    let ambiguous = Some(("CALL-4", "AmbiguousResultRoute", "Some(value: payload)"));
    let refuted = |marked| Some(("FN-9", "UndischargedPostcondition", marked));
    let mut log = io::stdout().lock();
    for (label, source, expected_failure, selection) in [
        case!("some_omitted", invalid, None),
        case!("some_reversed", invalid, None),
        case!("some_left", None, Some((0, 1))),
        case!("some_right", None, Some((1, 2))),
        case!("some_only_right", None, Some((1, 2))),
        case!("some_same_type", ambiguous, None),
        case!("item_left_bound", None, Some((0, 1))),
        case!("item_right_bound", refuted("return a, b;"), Some((0, 1))),
        case!("item_reversed_left_bound", refuted("return b, a;"), Some((0, 2))),
        case!("item_reversed_right_bound", None, Some((0, 2))),
        case!("some_prelude_right", None, Some((1, 2))),
    ] {
        let file = format!("{label}.wf");
        let inputs = [SourceInput::new(&file, source.as_bytes())];
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let relations = relation::recording::Recording::start();
            let states = state::recording::Recording::with_sources_and_forms();
            let verdict = check_under(&inputs, CompilerLimits::default(), rules);
            let (states, kept) = states.finish();
            let relations = relations.finish();
            writeln!(log, "{label} {rules:?}").expect("CI log");
            match verdict {
                Ok(()) => {
                    writeln!(log, "  shared front end: accepted").expect("CI log");
                    assert_eq!(expected_failure, None);
                }
                Err(failure) => {
                    let coordinate = failure.source_coordinate().expect("source coordinate");
                    let start = usize::try_from(coordinate.start().value()).expect("start offset");
                    let end = usize::try_from(coordinate.end().value()).expect("end offset");
                    writeln!(
                        log,
                        "  shared front end: {:?} {:?}, bytes [{start}, {end})\n{failure}",
                        failure.stage(),
                        failure.kind()
                    )
                    .expect("CI log");
                    assert_eq!(
                        Some((failure.rule_id(), failure.kind_name(), &source[start..end])),
                        expected_failure.map(|(rule, kind, at)| (Some(rule), Some(kind), at))
                    );
                    assert_eq!(failure.stage(), CompilationStage::Semantics);
                }
            }
            let formation = relations
                .iter()
                .filter(|record| record.spelling.contains("payload =="))
                .filter_map(|record| {
                    let origin = record.origin.as_ref()?;
                    Some((record, origin, origin.route?))
                })
                .collect::<Vec<_>>();
            let form = kept.iter().find(|form| form.function.name == "pair");
            let summary = states.iter().find(|record| record.function == "pair");

            let Some((ordinal, payload)) = selection else {
                assert!(formation.is_empty() && form.is_none() && summary.is_none());
                writeln!(log, "  new checker: no relation or return record").expect("CI log");
                continue;
            };
            let [first, ..] = formation.as_slice() else {
                panic!("missing formation");
            };
            for (record, origin, route) in &formation {
                assert_eq!(record.site, relation::recording::Site::Ensures);
                assert!(record.new.is_ok() && origin.result_list);
                assert_eq!(origin.ordinal, ordinal);
                assert_eq!(*route, first.2);
            }
            let (record, _, route) = first;
            let offset = source.find("  ensures when ").expect("postcondition");
            let selector = source[offset + "  ensures when ".len()..]
                .split_once("):")
                .expect("end of selector")
                .0;
            writeln!(
                log,
                "  new relation: line {} at {selector}), ordinal {ordinal}, {route:?}, {:?}",
                source[..offset].lines().count() + 1,
                record.new
            )
            .expect("CI log");
            let summary = summary.expect("pair's state recording");
            let clauses = &summary.derivation.as_ref().expect("derivation summary").postconditions;
            assert_eq!(clauses.len(), 1);
            assert!(!clauses[0].posed && clauses[0].outcomes.is_empty());
            assert_eq!(summary.sources.len(), 2);
            for run in &summary.sources {
                let audit = run.audit.as_ref().expect("sources audit");
                assert_eq!(audit.answered, 1);
                assert!(audit.defects.is_empty() && audit.unsupported.is_empty());
            }
            let returned = observe_routed_return(form.expect("pair's analysis form"), ordinal, payload);
            writeln!(log, "  return source: {returned} | standalone derivation: {clauses:?}")
                .expect("CI log");
        }
    }
}

fn observe_routed_return(
    form: &crate::semantic::kernel::state::recording::KeptForm,
    ordinal: u32,
    payload: i128,
) -> String {
    use crate::semantic::kernel::derive::Outcome;
    use crate::semantic::kernel::sources::derivation::{TypeRanges, type_interval};
    use crate::semantic::kernel::sources::{ExitAnswer, Slot};
    use crate::semantic::kernel::state::facts::{Fact, Selected};
    use crate::semantic::kernel::state::values::Node;
    use crate::semantic::obligations::ObligationSubject;

    let mut state = form.state().expect("state");
    let stand_in = Outcome::Open { undecided: Vec::new() };
    let sources = form
        .sources(&mut state, &mut TypeRanges { outcome: stand_in.clone() })
        .expect("fact sources");
    let (index, record) = form
        .function
        .obligations
        .iter()
        .enumerate()
        .find(|(_, record)| matches!(record.subject, ObligationSubject::Postcondition { .. }))
        .expect("postcondition record");
    let Slot::Exits(exits) = &sources.answers[index] else {
        panic!("no exit slot");
    };
    let [ExitAnswer::Judged { point, answer }] = exits.as_slice() else {
        panic!("expected one selected exit: {exits:?}, unanswered: {:?}", sources.unanswered);
    };
    let [Fact::Selection { value, selected: Selected::Tag(tag) }] = answer.goal.assuming.as_slice() else {
        panic!("expected one variant guard: {:?}", answer.goal.assuming);
    };
    let Node::Construct { variant, fields, .. } = state.node(*value) else {
        panic!("expected a constructed enum as the guard's value: {:?}", state.node(*value));
    };
    assert_eq!(*variant, Some(*tag));
    assert_eq!(fields.len(), 1);
    assert_eq!(type_interval(&state, fields[0]), Some((payload, payload)));
    assert_eq!(answer.outcome, stand_in);
    let node = form.form.blocks[point.block.index()].origins[point.index].node;
    let location = form.names.nodes[node.index()].as_deref().expect("exit source text");
    assert!(location.trim_start().starts_with("return "));
    format!(
        "REL-6 goal at {location:?}, record {:?}, ordinal {ordinal}, tag {tag}, payload {payload}, claim {:?}, stand-in {:?}",
        record.rule, answer.goal.claim, answer.outcome
    )
}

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

/// [SHARE-2] under the draft's rules a statement names one target, a handle
/// place alone: a second target is refused at its place, and an entry or a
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
    let every_position = include_str!("map_values.wf");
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

/// [REL-6, ENT-2] under the draft's rules a block that rebinds its binding
/// leaves the state's invariant unproved where it leaves the block: the
/// affine witness, which the active rules accept, and the range witness are
/// both refused at the statement. The affine witness's instance is not
/// derived [REL-6], whose payload names the place, the clause, the instance,
/// its first atom not derived and its disposition, and its repair names the
/// rebinding; the range witness is judged by the range path, which cites
/// [TYPE-11] under both rule sets.
#[test]
fn draft_rules_owe_the_state_its_invariant_after_a_rebinding() {
    for (witness, rule) in [(REBOUND_AFFINE, "REL-6"), (REBOUND_RANGE, "TYPE-11")] {
        let source = format!("{witness}{MAIN}");
        let (failure, at) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some(rule), "{failure}");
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
        "\n  disposition: Unproved\n",
    ] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    assert!(text.contains("\n  clause: "), "{text}");
    assert!(
        text.contains("because the `set` on line 12 rebinds `a`"),
        "{text}"
    );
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
    for rule_set in [RuleSet::Active, RuleSet::Draft] {
        let (failure, at) = rejected(&source, rule_set);
        assert_eq!(
            failure.rule_id(),
            Some("TYPE-11"),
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

/// [TYPE-9] lowering builds a map only as a shared object's state or a
/// reference's referent: a draft program with a map in a field stops there
/// as an unsupported capability, and a program both rule sets form alike
/// lowers to the same module under each.
#[test]
fn lowering_stops_at_a_draft_map_and_emits_the_same_module_otherwise() {
    let limits = CompilerLimits::default();
    let failure = compile_under(
        &[SourceInput::new(
            "draft.wf",
            format!("{STORE_WITH_A_MAP_FIELD}{MAIN_MAKING_THE_STORE}").as_bytes(),
        )],
        limits,
        RuleSet::Draft,
    )
    .expect_err("this lowering builds no map in a field");
    assert_eq!(
        failure.kind(),
        CompilationFailureKind::Unsupported,
        "{failure}"
    );
    assert_eq!(failure.stage(), CompilationStage::Lowering, "{failure}");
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
    assert!(active == draft, "the two modules differ");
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
/// entry is an own-mode place, which [OWN-1] refuses since it would take the
/// value out of the map.
#[test]
fn a_match_through_a_reference_reads_an_entry_in_place() {
    let source = format!("{ENTRY_MATCHED_THROUGH_A_REFERENCE}{MAIN}");
    assert_accepted(&source, RuleSet::Active);
    assert_accepted(&source, RuleSet::Draft);
    let (failure, at) = rejected(ENTRY_MATCHED_AS_AN_OWN_PLACE, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("OWN-1"), "{failure}");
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

/// [REL-1, OP-16] the draft reads `!=` of two Bools in a range relation as
/// the complement of their equality, so the relation forms and the draft's
/// rules give the active checker's rejection of it.
#[test]
fn draft_rules_form_a_range_disequality_of_two_bools() {
    let source =
        include_str!("../../../../tests/conformance/cases/range1-neg-equality-bool-disequality.wf");
    let (failure, _) = rejected(source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("RANGE-1"), "{failure}");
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
    let coordinate = failure
        .source_coordinate()
        .expect("a source rejection cites the source");
    let start = usize::try_from(coordinate.start().value()).expect("offset fits");
    let end = usize::try_from(coordinate.end().value()).expect("offset fits");
    (failure.rule_id(), start..end)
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
