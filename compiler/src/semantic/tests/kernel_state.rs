//! [STATE-1] the checker's state (C2) over the analysis phase: what a place holds after a write, a
//! call, a rebinding, a join and a loop header, the one path comparison against the active overlap
//! judgment, and the facts a join keeps.
//!
//! Each fixture is checked by the ordinary checker, whose schedule forms the
//! analysis phase with the program's own callee rows; a recording keeps the
//! forms of the functions a test names, and the test asks their state.

use std::cell::RefCell;

use crate::SemanticOutcome;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrParameterOf, IrRegionKind,
    IrRootId, IrRootKey, IrStep, IrTerminator, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{
    DomainSide, Read, Root, Step as ReadStep, Sum, Version, Written, compare as relate,
};
use crate::semantic::kernel::state::accesses::{Access, AccessKind};
use crate::semantic::kernel::state::compare::{Meet, Overlap, compare, position};
use crate::semantic::kernel::state::conditions::{ConditionId, JoinCondition};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording, exercise};
use crate::semantic::kernel::state::sides::Through;
use crate::semantic::kernel::state::values::{Condition, Node, Step, TargetPart, ValueId};
use crate::semantic::kernel::state::{Point, State, truth_tag};
use crate::semantic::kernel::tallies::{Counting, Tally};
use crate::semantic::model::{
    BindingId, CheckedFunction, CheckedMeasure, CheckedNominalKind, CheckedStatement, CheckedType,
};
use crate::semantic::place_graph::Position;
use crate::semantic::places::{
    CaptureId, CapturedRange, CapturedTerm, CapturedValue, PlaceRoot, PlaceStep, ResolvedPlace,
    SeparationOracle, WindowPart, places_overlap,
};

mod fact_lists;
mod moved_elements;
mod row_sequences;
mod segments;

use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

const TYPES: &str = "struct Inner {\n  x: u64;\n}\n\nstruct Outer {\n  a: Inner;\n  b: u64;\n}\n\nstruct Counter {\n  count: u8;\n  other: u8;\n}\n\nenum Slot {\n  Empty();\n  Full(value: u64);\n}\n\n";

/// The analysis-phase forms of the functions named `names` in a program of
/// `items`, each with the callee rows the checker's schedule built.
fn forms_of(items: &str, names: &[&str]) -> Vec<KeptForm> {
    let source = format!("{TYPES}{items}{MAIN}");
    let recording = Recording::keeping(names);
    let outcome = with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(_) => "accepted".to_owned(),
        other => format!("{other:?}"),
    });
    let (_, kept) = recording.finish();
    for name in names {
        assert!(
            kept.iter().any(|form| form.function.name == *name),
            "{name} builds an analysis phase; the check: {outcome}"
        );
    }
    kept
}

fn kept<'k>(forms: &'k [KeptForm], name: &str) -> &'k KeptForm {
    forms
        .iter()
        .find(|form| form.function.name == name)
        .unwrap_or_else(|| panic!("{name} is kept"))
}

/// The state of the one function `name` of `items`.
fn with_state_of(items: &str, name: &str, run: impl FnOnce(&KeptForm, &mut State<'_>)) {
    let forms = forms_of(items, &[name]);
    let form = kept(&forms, name);
    let mut state = form.state().expect("the state forms");
    run(form, &mut state);
}

fn parameter(function: &CheckedFunction, name: &str) -> BindingId {
    function
        .parameters
        .iter()
        .find(|parameter| parameter.name == name)
        .unwrap_or_else(|| panic!("{} has a parameter {name}", function.name))
        .binding
}

fn let_binding(function: &CheckedFunction, position: usize) -> BindingId {
    match &function.body.as_ref().expect("a body")[position] {
        CheckedStatement::Let { binding, .. } | CheckedStatement::ValueMatchLet { binding, .. } => {
            *binding
        }
        other => panic!("statement {position} of {} binds: {other:?}", function.name),
    }
}

fn root(form: &IrFunction, key: IrRootKey) -> IrRootId {
    let index = form
        .analysis
        .roots
        .iter()
        .position(|root| root.key == key)
        .unwrap_or_else(|| panic!("{key:?} is a root"));
    IrRootId(u32::try_from(index).expect("a root id"))
}

fn storage(binding: BindingId) -> IrRootKey {
    IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))
}

/// Every analysis instruction with the point it stands at.
fn instructions(form: &IrFunction) -> Vec<(Point, &IrAnalysisInstruction)> {
    let mut found = Vec::new();
    for (block, body) in form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(instruction) = instruction {
                found.push((
                    Point {
                        block: IrBlockId(u32::try_from(block).expect("a block id")),
                        index,
                    },
                    instruction,
                ));
            }
        }
    }
    found
}

/// The value a declaring write or rebinding gives `root`.
fn declared(form: &IrFunction, root: IrRootId) -> IrValueId {
    instructions(form)
        .into_iter()
        .find_map(|(_, instruction)| match instruction {
            IrAnalysisInstruction::Write {
                place,
                value,
                declares: true,
                ..
            } if form.analysis.places[place.index()].base == root => Some(*value),
            IrAnalysisInstruction::Rebind {
                root: rebound,
                value,
                declares: true,
                ..
            } if *rebound == root => Some(*value),
            _ => None,
        })
        .unwrap_or_else(|| panic!("root {root:?} is declared"))
}

/// The class of the value the top-level `let` at `position` binds.
fn bound(kept: &KeptForm, state: &mut State<'_>, position: usize) -> ValueId {
    let binding = let_binding(&kept.function, position);
    let value = declared(&kept.form, root(&kept.form, storage(binding)));
    state.class(value).expect("a class")
}

/// The point before the first return.
fn return_point(form: &IrFunction) -> Point {
    let block = form
        .blocks
        .iter()
        .position(|block| matches!(block.terminator, IrTerminator::Return { .. }))
        .expect("a return");
    Point {
        block: IrBlockId(u32::try_from(block).expect("a block id")),
        index: form.blocks[block].instructions.len(),
    }
}

/// The value a parameter's whole storage holds where the function returns:
/// its entry value, for a parameter the body never writes.
fn parameter_value(kept: &KeptForm, state: &mut State<'_>, name: &str) -> ValueId {
    let root = root(&kept.form, storage(parameter(&kept.function, name)));
    state
        .value_at(return_point(&kept.form), root, &[])
        .expect("a value")
        .expect("the parameter holds a value")
}

fn is_fresh(state: &State<'_>, value: ValueId) -> bool {
    matches!(state.node(value), Node::Fresh { .. })
}

/// [STATE-1, REF-1] `set s = e;` writes the place `s` names, so a reference
/// to `s` formed before it names the same place after it: the write through
/// it is the value a later read of `s` sees (#211's first candidate).
#[test]
fn a_whole_assignment_writes_the_same_place_a_reference_names() {
    let items = "fn whole(x: u8) -> result: u8 pure {\n  let s = Counter(count: 0_u8, other: 2_u8);\n  let r = &s;\n  set s = Counter(count: 1_u8, other: 2_u8);\n  set r^.count = x;\n  let v = s.count;\n  return v;\n}\n";
    with_state_of(items, "whole", |kept, state| {
        let v = bound(kept, state, 4);
        let x = parameter_value(kept, state, "x");
        assert_eq!(v, x, "s.count is x: {:?}", state.node(v));
    });
}

/// The value `value` is where each join of `arms` was reached by its arm.
fn at_arms(state: &State<'_>, mut value: ValueId, arms: &[(IrBlockId, usize)]) -> ValueId {
    let taken = |join: IrBlockId| arms.iter().find(|(at, _)| *at == join).map(|(_, arm)| *arm);
    loop {
        value = match state.node(value) {
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                let [Condition::Taken { join, arm }] = conditions.as_slice() else {
                    return value;
                };
                match taken(*join) {
                    Some(at) if at == *arm => *then,
                    Some(_) => *otherwise,
                    None => return value,
                }
            }
            Node::Select { join, arms: passed } => match taken(*join) {
                Some(arm) => passed[arm],
                None => return value,
            },
            Node::ReadBack { written, .. } => *written,
            _ => return value,
        };
    }
}

/// The joins the condition of `value` and the values it selects name.
fn joins_of(state: &State<'_>, value: ValueId, joins: &mut Vec<IrBlockId>) {
    match state.node(value).clone() {
        Node::Cond {
            conditions,
            then,
            otherwise,
        } => {
            for condition in conditions {
                if let Condition::Taken { join, .. } = condition
                    && !joins.contains(&join)
                {
                    joins.push(join);
                }
            }
            joins_of(state, then, joins);
            joins_of(state, otherwise, joins);
        }
        Node::Select { join, arms } => {
            if !joins.contains(&join) {
                joins.push(join);
            }
            for arm in arms {
                joins_of(state, arm, joins);
            }
        }
        _ => {}
    }
}

/// [STATE-3] a write through a reference two arms bound writes the place the
/// arm taken names and leaves the other as it was; a path neither write
/// meets keeps its value, and a read through the reference gives the
/// written value whichever arm was taken (#211's second candidate).
#[test]
fn a_write_through_a_joined_reference_writes_the_target_its_arm_names() {
    let items = "fn joined(x: u64, y: u8) -> result: u8 pure {\n  let s = Counter(count: 1_u8, other: 2_u8);\n  let t = Counter(count: 1_u8, other: 2_u8);\n  let before = s.other;\n  let s0 = s.count;\n  let t0 = t.count;\n  let r = if x < 10_u64 {\n    give &s;\n  } else {\n    give &t;\n  }\n  set r^.count = y;\n  let v = s.count;\n  let w = t.count;\n  let back = r^.count;\n  let o = s.other;\n  return v;\n}\n";
    with_state_of(items, "joined", |kept, state| {
        let [before, s0, t0] = [2, 3, 4].map(|position| bound(kept, state, position));
        let [v, w, back, o] = [7, 8, 9, 10].map(|position| bound(kept, state, position));
        let y = parameter_value(kept, state, "y");
        let mut joins = Vec::new();
        joins_of(state, v, &mut joins);
        let [join] = joins[..] else {
            panic!("s.count is decided by one join: {:?}", state.node(v));
        };
        let mut written = [0, 1].map(|arm| {
            let at = [(join, arm)];
            (at_arms(state, v, &at), at_arms(state, w, &at))
        });
        written.sort_by_key(|(first, _)| *first != y);
        assert_eq!(
            written,
            [(y, t0), (s0, y)],
            "each arm writes its own target"
        );
        for arm in [0, 1] {
            let read = at_arms(state, back, &[(join, arm)]);
            assert_eq!(read, y, "r^.count: {:?}", state.node(back));
        }
        assert_eq!(o, before, "s.other keeps its value: {:?}", state.node(o));
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [STATE-3, REF-1] two nested joins name one of three places, and one value
/// decides both the write and the read: a write through the reference, and
/// a change of a target between the joins and the read, are read where the
/// reference is used, not where it was formed.
#[test]
fn a_reference_of_nested_joins_reads_its_target_at_the_use() {
    let items = "fn nested(left: Bool, deep: Bool, y: u64, z: u64) -> result: u64 pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let c = 3_u64;\n  let q = &a;\n  if left {\n    if deep {\n      set q = &b;\n    }\n  } else {\n    set q = &c;\n  }\n  set c = z;\n  let first = q^;\n  set q^ = y;\n  let second = q^;\n  let a1 = a;\n  let b1 = b;\n  let c1 = c;\n  return second;\n}\n";
    with_state_of(items, "nested", |kept, state| {
        let [first, second, a, b, c] =
            [6, 8, 9, 10, 11].map(|position| bound(kept, state, position));
        let (y, z) = (
            parameter_value(kept, state, "y"),
            parameter_value(kept, state, "z"),
        );
        let mut joins = Vec::new();
        joins_of(state, first, &mut joins);
        assert_eq!(
            joins.len(),
            2,
            "two joins decide the target: {:?}",
            state.node(first)
        );
        let mut seen = std::collections::BTreeSet::new();
        let mut reads_z = 0;
        for outer in 0..2 {
            for inner in 0..2 {
                let at = [(joins[0], outer), (joins[1], inner)];
                let after = [a, b, c].map(|value| at_arms(state, value, &at));
                let written = after.iter().filter(|value| **value == y).count();
                assert_eq!(written, 1, "one target is written at {at:?}: {after:?}");
                let target = after
                    .iter()
                    .position(|value| *value == y)
                    .expect("a target");
                seen.insert(target);
                assert_eq!(
                    at_arms(state, second, &at),
                    y,
                    "the write is read back at {at:?}"
                );
                let read = at_arms(state, first, &at);
                assert_eq!(read == z, target == 2, "c is read as it stands at the read");
                reads_z += usize::from(read == z);
            }
        }
        assert_eq!(seen.len(), 3, "each place is named on some arm");
        assert!(reads_z > 0, "c's later value is read");
        assert_eq!(state.validate(), Ok(()));
    });
}

/// The place of the last write through `holder`, with the point it is at.
fn last_write(form: &IrFunction, holder: IrRootId) -> (Point, crate::ir::IrPlaceId) {
    instructions(form)
        .into_iter()
        .filter_map(|(point, instruction)| match instruction {
            IrAnalysisInstruction::Write { place, .. }
                if form.analysis.places[place.index()].base == holder =>
            {
                Some((point, *place))
            }
            _ => None,
        })
        .next_back()
        .expect("a write through the reference")
}

/// The places the last write through the reference `let` at `position` may
/// name, each as whether its root is the `let` or parameter it is of and its
/// path.
fn written_places(
    kept: &KeptForm,
    state: &mut State<'_>,
    position: usize,
) -> Vec<(IrRootId, Vec<Step>)> {
    let holder = root(
        &kept.form,
        IrRootKey::Holder(let_binding(&kept.function, position)),
    );
    let (point, place) = last_write(&kept.form, holder);
    state
        .place_paths(point, place)
        .expect("the places resolve")
        .expect("the places are known")
}

/// [REF-1] what a loop header's references settle on: a reference that
/// follows another through one loop, or through an inner one, names every
/// place the other named in an earlier iteration, a cursor over elements one
/// element whose subscript is the iteration's own, and a cursor that descends
/// its known prefix with unknown steps below it.
#[test]
fn loop_headers_settle_on_every_place_their_references_may_name() {
    let items = "fn passed(n: u64, flag: Bool, l: &Outer, r: &Outer) -> result: unit writes(l), writes(r) {\n  let p = &l^.a.x;\n  let q = &l^.b;\n  let s = &r^.b;\n  for (i in 0_u64..n) {\n    let t = q;\n    if flag {\n      set q = p;\n    } else {\n      set q = s;\n    }\n    set p = t;\n  }\n  set p^ = 0_u64;\n  return unit;\n}\n\nfn inner(n: u64, l: &Outer, r: &Outer) -> result: unit writes(l), writes(r) {\n  let p = &l^.a.x;\n  let q = &l^.b;\n  let s = &r^.b;\n  for (i in 0_u64..n) {\n    for (j in 0_u64..n) {\n      set p = q;\n    }\n    set q = s;\n  }\n  set p^ = 0_u64;\n  return unit;\n}\n\nfn element(n: u64, items: &[Outer]) -> result: unit writes(items) {\n  if items^.len > 0_u64 {\n    let q = &items^[0_u64];\n    for (i in 0_u64..n) {\n      let at = q^.b;\n      if at < items^.len {\n        set q = &items^[at];\n      }\n    }\n    set q^.b = 0_u64;\n  }\n  return unit;\n}\n";
    for (name, tail_only) in [("passed", true), ("inner", true)] {
        with_state_of(items, name, |kept, state| {
            let places = written_places(kept, state, 0);
            let r = root(&kept.form, storage(parameter(&kept.function, "r")));
            let l = root(&kept.form, storage(parameter(&kept.function, "l")));
            let of_r = places.iter().filter(|(at, _)| *at == r).collect::<Vec<_>>();
            assert!(
                matches!(of_r.as_slice(), [(_, path)] if path.as_slice() == [Step::Field(1)]),
                "{name}: r.b: {places:?}"
            );
            let of_l = places.iter().filter(|(at, _)| *at == l).collect::<Vec<_>>();
            assert!(
                matches!(of_l.as_slice(), [(_, path)] if matches!(path.as_slice(), [Step::Tail(_)]) == tail_only),
                "{name}: below l: {places:?}"
            );
            assert_eq!(state.validate(), Ok(()));
        });
    }
    with_state_of(items, "element", |kept, state| {
        let holder = kept
            .form
            .analysis
            .roots
            .iter()
            .enumerate()
            .filter(|(_, root)| matches!(root.key, IrRootKey::Holder(_)))
            .map(|(index, _)| IrRootId(u32::try_from(index).expect("a root id")))
            .next_back()
            .expect("the cursor");
        let (point, place) = last_write(&kept.form, holder);
        let places = state
            .place_paths(point, place)
            .expect("resolves")
            .expect("known");
        let [(_, path)] = places.as_slice() else {
            panic!("one shape: {places:?}");
        };
        let [Step::Index(at), Step::Field(1)] = path.as_slice() else {
            panic!("an element's field: {path:?}");
        };
        assert!(
            matches!(
                state.node(*at),
                Node::Target {
                    part: TargetPart::Offset { .. },
                    ..
                }
            ),
            "the subscript is the iteration's: {:?}",
            state.node(*at)
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [REF-1, STATE-5] After an append through another binding the original
/// selection survives. After moving the head, form a fresh selection.
#[test]
fn loop_headers_keep_the_offset_after_a_ring_write() {
    let form = "let cursor = &cell^[0_u64];\n  ";
    for operation in ["place_back", "place_front"] {
        let before = if operation == "place_back" { form } else { "" };
        let after = if operation == "place_front" { form } else { "" };
        let source = format!(
            "fn turn(cell: &Ring<u64, 4>, rounds: u64) -> result: unit writes(cell) contract {{
  requires 0_u64 < cell^.len;
  requires cell^.len < 4_u64;
}} {{
  let other = &cell^;
  {before}{operation}(window: other, value: 8_u64);
  {after}for (i in 0_u64..rounds) {{
    if i < cell^.len {{
      set cursor = &cell^[i];
    }}
  }}
  set cursor^ = 9_u64;
  return unit;
}}
{MAIN}"
        );
        let recording = Recording::keeping(&["turn"]);
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "{operation}: {outcome:?}"
            );
        });
        let (_, forms) = recording.finish();
        let form = kept(&forms, "turn");
        let mut state = form.state().expect("the state forms");
        let position = if operation == "place_back" { 1 } else { 2 };
        let places = written_places(form, &mut state, position);
        let cell = root(&form.form, storage(parameter(&form.function, "cell")));
        let [(base, path)] = places.as_slice() else {
            panic!("{operation}: expected one target, got {places:?}");
        };
        assert_eq!(*base, cell);
        assert!(matches!(path.as_slice(), [Step::Index(at)] if matches!(
            state.node(*at), Node::Target { part: TargetPart::Offset { .. }, .. }
        )));
        assert_eq!(state.validate(), Ok(()));
    }
}

/// [REF-1] two places of one reference that part below an element are one
/// cover of it at a loop's header, and the cover keeps the element's step:
/// its subscript, which the loop changes, is the header's own.
#[test]
fn places_that_part_below_one_element_are_one_cover_of_it() {
    let items = "fn parts(n: u64, flag: Bool, items: &[Outer]) -> result: unit writes(items) {\n  if items^.len > 0_u64 {\n    let q = &items^[0_u64].b;\n    if flag {\n      set q = &items^[0_u64].a.x;\n    }\n    for (i in 0_u64..n) {\n      if i < items^.len {\n        if flag {\n          set q = &items^[i].b;\n        } else {\n          set q = &items^[i].a.x;\n        }\n      }\n    }\n    set q^ = 0_u64;\n  }\n  return unit;\n}\n";
    with_state_of(items, "parts", |kept, state| {
        let (point, place) = instructions(&kept.form)
            .into_iter()
            .filter_map(|(point, instruction)| match instruction {
                IrAnalysisInstruction::Write { place, .. } => Some((point, *place)),
                _ => None,
            })
            .next_back()
            .expect("a write");
        let places = state
            .place_paths(point, place)
            .expect("resolves")
            .expect("known");
        let [(_, path)] = places.as_slice() else {
            panic!("one cover: {places:?}");
        };
        let [Step::Index(at), Step::Tail(_)] = path.as_slice() else {
            panic!("unknown steps below an element: {places:?}");
        };
        assert!(
            matches!(
                state.node(*at),
                Node::Target {
                    part: TargetPart::Offset { .. },
                    ..
                }
            ),
            "{:?}",
            state.node(*at)
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [REF-1, STATE-5] a cover whose places part below elements of different
/// subscripts keeps the element's step, so a write through it leaves the
/// window's `len`, which no type fixes here, as it was before the loop. The
/// ledger's case on an array asks only whether a reference to `len` stays
/// valid.
#[test]
fn a_cover_below_two_elements_keeps_the_windows_length() {
    let items = "fn window(xs: &Slots<Outer, 4>, pick: u64) -> result: u64 writes(xs) contract {\n  requires 2_u64 < xs^.len;\n} {\n  let r = &xs^[1_u64].b;\n  if pick == 1_u64 {\n    set r = &xs^[2_u64].a.x;\n  }\n  for (k in 0_u64..2_u64) {\n    set r^ = k;\n    set r = &xs^[1_u64].b;\n  }\n  let after = xs^.len;\n  return after;\n}\n";
    with_state_of(items, "window", |kept, state| {
        let xs = root(&kept.form, storage(parameter(&kept.function, "xs")));
        let at = return_point(&kept.form);
        let length = [Step::Measure(CheckedMeasure::Length)];
        let after = state
            .value_at(at, xs, &length)
            .expect("a value")
            .expect("held");
        let before = state
            .entry_value(xs, &length)
            .expect("a value")
            .expect("held");
        assert_eq!(
            after,
            before,
            "xs^.len after the loop: {:?}",
            state.node(after)
        );
        let holder = root(
            &kept.form,
            IrRootKey::Holder(let_binding(&kept.function, 0)),
        );
        let (point, place) = last_write(&kept.form, holder);
        let places = state
            .place_paths(point, place)
            .expect("resolves")
            .expect("known");
        assert!(
            matches!(places.as_slice(), [(at, path)] if *at == xs && matches!(path.as_slice(), [Step::Index(_), Step::Tail(_)])),
            "one cover below an element: {places:?}"
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [REF-1] an inner loop entered with a reference the outer loop rebinds: the
/// place the outer backedge adds is known only in a later round, and it
/// reaches the inner header's description and a write after both loops.
#[test]
fn an_inner_header_reads_what_enters_it_anew_in_each_round() {
    let items = "fn entered(n: u64, l: &Outer, r: &Outer) -> result: unit writes(l), writes(r) {\n  let p = &l^.a.x;\n  let q = &l^.b;\n  let s = &r^.b;\n  for (i in 0_u64..n) {\n    set p = q;\n    for (j in 0_u64..n) {\n      set p^ = j;\n      set p = &l^.b;\n    }\n    set q = s;\n  }\n  set p^ = 0_u64;\n  return unit;\n}\n";
    with_state_of(items, "entered", |kept, state| {
        let holder = root(
            &kept.form,
            IrRootKey::Holder(let_binding(&kept.function, 0)),
        );
        let l = root(&kept.form, storage(parameter(&kept.function, "l")));
        let r = root(&kept.form, storage(parameter(&kept.function, "r")));
        let (point, place) = instructions(&kept.form)
            .into_iter()
            .find_map(|(point, instruction)| match instruction {
                IrAnalysisInstruction::Write { place, .. }
                    if kept.form.analysis.places[place.index()].base == holder =>
                {
                    Some((point, *place))
                }
                _ => None,
            })
            .expect("the inner loop's write");
        let inner = state
            .place_paths(point, place)
            .expect("resolves")
            .expect("known");
        assert_eq!(inner.len(), 2, "one place of each root: {inner:?}");
        for at in [l, r] {
            assert!(
                inner.contains(&(at, vec![Step::Field(1)])),
                "{at:?}: {inner:?}"
            );
        }
        let after = written_places(kept, state, 0);
        assert_eq!(after.len(), 2, "one place of each root: {after:?}");
        assert!(after.contains(&(r, vec![Step::Field(1)])), "{after:?}");
        assert!(
            after
                .iter()
                .any(|(at, path)| *at == l && matches!(path.as_slice(), [Step::Tail(_)])),
            "{after:?}"
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [REF-4] a page reference keeps the length its page had where it was
/// formed: two references to one page, one formed before the page grew and
/// one after, have different lengths.
#[test]
fn two_references_to_one_page_keep_the_length_each_was_formed_at() {
    let items = "fn paged(p: &Paged<u64>) -> result: u64 writes(p) contract {\n  requires 0_u64 < p^.pages.len;\n  requires p^.len < p^.cap;\n} {\n  let captured = &p^.pages[0_u64];\n  place_back(window: p, value: 0_u64);\n  if 0_u64 < p^.pages.len {\n    let renewed = &p^.pages[0_u64];\n    let after = renewed^.len;\n    let before = captured^.len;\n    return before;\n  }\n  return 0_u64;\n}\n";
    with_state_of(items, "paged", |kept, state| {
        let lengths = instructions(&kept.form)
            .into_iter()
            .filter_map(|(_, instruction)| match instruction {
                IrAnalysisInstruction::Read { result, place, .. } => {
                    let place = &kept.form.analysis.places[place.index()];
                    (place.steps == [IrStep::Referent, IrStep::Measure(CheckedMeasure::Length)])
                        .then_some(*result)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(lengths.len(), 2, "the two references' lengths are read");
        let [after, before] = [0, 1].map(|read| state.class(lengths[read]).expect("a class"));
        assert_ne!(
            after,
            before,
            "{:?} and {:?}",
            state.node(after),
            state.node(before)
        );
    });
}

/// A function that exchanges two references on a branch `count` times and
/// writes through one.
fn exchanges(count: usize) -> String {
    let steps = (0..count)
        .map(|step| format!("  let t{step} = q;\n  if n > {step}_u64 {{\n    set q = r;\n    set r = t{step};\n  }}\n"))
        .collect::<String>();
    format!(
        "fn exchanges(n: u64) -> result: u64 pure {{\n  let a = 1_u64;\n  let b = 2_u64;\n  let q = &a;\n  let r = &b;\n{steps}  set q^ = 5_u64;\n  let read = r^;\n  let kept = a;\n  return kept;\n}}\n"
    )
}

/// A function whose reference takes one of two fields at each of `count`
/// levels.
fn descents(count: usize) -> String {
    let types = (1..=count)
        .map(|level| {
            let below = if level == 1 {
                "u64".to_owned()
            } else {
                format!("T{}", level - 1)
            };
            format!("struct T{level} {{\n  a: {below};\n  b: {below};\n}}\n\n")
        })
        .collect::<String>();
    let steps = (0..count)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let q{level} = &q{above}^.a;\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.b;\n  }}\n")
        })
        .collect::<String>();
    format!(
        "{types}fn descents(root: &T{count}, n: u64) -> result: unit writes(root) {{\n  let q{count} = root;\n{steps}  set q0^ = 5_u64;\n  return unit;\n}}\n"
    )
}

/// A function of `depth` nested loops, the innermost of which passes one
/// reference's place to another.
fn nested_loops(depth: usize) -> String {
    let mut body = "set p = q;\n".to_owned();
    for level in (0..depth).rev() {
        body = format!("for (i{level} in 0_u64..n) {{\n{body}set q = s;\n}}\n");
    }
    let mut indented = String::new();
    let mut depth = 1;
    for line in body.lines() {
        depth -= usize::from(line == "}");
        indented.push_str(&"  ".repeat(depth));
        indented.push_str(line);
        indented.push('\n');
        depth += usize::from(line.ends_with('{'));
    }
    format!(
        "fn nested_loops(n: u64) -> result: u64 pure {{\n  let a = 1_u64;\n  let b = 2_u64;\n  let c = 3_u64;\n  let p = &a;\n  let q = &b;\n  let s = &c;\n{indented}  set p^ = 5_u64;\n  return a;\n}}\n"
    )
}

/// The state's values and the places the last write through a reference may
/// name, once every value of the function is formed.
fn growth(items: &str, name: &str) -> (usize, usize, usize) {
    let mut grown = (0, 0, 0);
    with_state_of(items, name, |kept, state| {
        for (point, instruction) in instructions(&kept.form) {
            for result in instruction.results() {
                state.class(result).expect("a class");
            }
            if let Some(place) = instruction.place() {
                state.place_value(point, place).expect("a value");
            }
        }
        state
            .value_at(return_point(&kept.form), IrRootId(0), &[])
            .expect("a value");
        let (point, place) = instructions(&kept.form)
            .into_iter()
            .filter_map(|(point, instruction)| match instruction {
                IrAnalysisInstruction::Write { place, .. }
                    if kept.form.analysis.places[place.index()].steps.first()
                        == Some(&IrStep::Referent) =>
                {
                    Some((point, *place))
                }
                _ => None,
            })
            .next_back()
            .expect("a write through a reference");
        let places = state
            .place_paths(point, place)
            .expect("resolves")
            .expect("known")
            .len();
        grown = (state.value_count(), places, state.description_rounds);
    });
    grown
}

/// The state of a function whose references join again and again over two
/// places grows with the joins, not with the paths through them.
#[test]
fn repeated_joins_over_two_places_grow_with_the_joins() {
    let [few, some, many] = [6, 12, 24].map(|count| growth(&exchanges(count), "exchanges"));
    assert_eq!((few.1, some.1, many.1), (2, 2, 2), "two places each");
    assert!(
        many.0 - some.0 <= 3 * (some.0 - few.0),
        "values: {} at 6 exchanges, {} at 12, {} at 24",
        few.0,
        some.0,
        many.0
    );
}

/// A reference that may name twice as many places at each level gives each
/// place once: the values grow no faster than the places.
#[test]
fn a_descent_through_joins_grows_with_its_places() {
    let [few, many] = [6, 9].map(|count| growth(&descents(count), "descents"));
    assert_eq!((few.1, many.1), (64, 512), "two places at each level");
    assert!(
        many.0 <= 10 * few.0,
        "values: {} at 6 levels, {} at 9",
        few.0,
        many.0
    );
}

/// A loop that writes through a reference that took one of two fields at each
/// of `levels` levels before it.
fn written_descent(levels: usize) -> String {
    let (types, rest) = descents(levels)
        .split_once("fn descents")
        .map(|(types, rest)| (types.to_owned(), rest.to_owned()))
        .expect("the types come first");
    let body = rest
        .split_once(&format!("let q{levels} = root;"))
        .map(|(_, body)| {
            body.replace(
                "  set q0^ = 5_u64;\n",
                "  for (i in 0_u64..n) {\n    set q0^ = i;\n  }\n",
            )
        })
        .expect("the descent starts at the root");
    format!(
        "{types}struct Top {{\n  below: T{levels};\n  other: u64;\n}}\n\nfn written_descent(root: &Top, n: u64) -> result: unit writes(root.below) {{\n  let q{levels} = &root^.below;{body}"
    )
}

/// [STATE-5] finding what a loop writes through a descent formed before it,
/// and that it leaves a field beside the descent alone, grows with the
/// descent's levels and not with its paths.
#[test]
fn the_writes_of_a_loop_through_a_descent_grow_with_its_levels() {
    let mut before = None;
    for levels in [4, 6, 8] {
        let mut work = 0;
        with_state_of(
            &written_descent(levels),
            "written_descent",
            |kept, state| {
                let top = root(&kept.form, storage(parameter(&kept.function, "root")));
                let at = return_point(&kept.form);
                let counting = Counting::start();
                let resolved = state.parts_resolved();
                let other = state.value_at(at, top, &[Step::Field(1)]).expect("a value");
                work = state.parts_resolved() - resolved + counting.of(Tally::PlacePair) as usize;
                assert_eq!(
                    other,
                    state.entry_value(top, &[Step::Field(1)]).expect("a value"),
                    "the loop keeps it"
                );
                let below = state
                    .value_at(at, top, &vec![Step::Field(0); levels + 1])
                    .expect("a value")
                    .expect("held");
                assert!(
                    matches!(state.node(below), Node::Header { .. }),
                    "the loop writes it: {:?}",
                    state.node(below)
                );
            },
        );
        eprintln!("{levels} levels: {work}");
        assert!(work > 0, "the loop's writes are found at {levels} levels");
        if let Some(before) = before {
            assert!(
                2 * work <= 5 * before,
                "{work} at {levels} levels, {before} at two fewer"
            );
        }
        before = Some(work);
    }
}

/// A loop that moves `x` to another depth and then goes down `levels` two-way
/// choices from it, `.a` or `.b` at each, to write one leaf's `value`; the
/// leaf's `other` is written nowhere.
fn moved_descent(levels: usize) -> String {
    let types = (1..=levels)
        .map(|level| {
            format!(
                "struct T{level} {{\n  a: T{below};\n  b: T{below};\n}}\n\n",
                below = level - 1
            )
        })
        .collect::<String>();
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("    let q{level} = &q{above}^.a;\n    if n > {level}_u64 {{\n      set q{level} = &q{above}^.b;\n    }}\n")
        })
        .collect::<String>();
    format!(
        "struct T0 {{\n  value: u64;\n  other: u64;\n}}\n\n{types}struct Deep {{\n  inner: T{levels};\n}}\n\nstruct Top {{\n  near: T{levels};\n  deep: Deep;\n}}\n\nfn moved_descent(root: &Top, n: u64) -> result: unit writes(root) {{\n  let x = &root^.near;\n  for (i in 0_u64..n) {{\n    let q{levels} = x;\n{steps}    set q0^.value = i;\n    set x = &root^.deep.inner;\n  }}\n  return unit;\n}}\n"
    )
}

/// [STATE-5, OWN-7] comparing a read with what a loop writes below steps it
/// does not know asks about each place and each position of the read's path
/// once, so it grows with the levels below those steps and not with their
/// paths, which double at each level.
#[test]
fn a_write_below_unknown_steps_is_compared_with_work_that_grows_with_its_levels() {
    let mut before = None;
    for levels in [2, 4, 8] {
        let mut work = 0;
        with_state_of(&moved_descent(levels), "moved_descent", |kept, state| {
            let top = root(&kept.form, storage(parameter(&kept.function, "root")));
            let at = return_point(&kept.form);
            let leaf =
                |field| [vec![Step::Field(0); levels + 1], vec![Step::Field(field)]].concat();
            let counting = Counting::start();
            let other = state.value_at(at, top, &leaf(1)).expect("a value");
            work = counting.of(Tally::PlacePair) as usize;
            assert_eq!(
                other,
                state.entry_value(top, &leaf(1)).expect("a value"),
                "the loop keeps it"
            );
            let value = state
                .value_at(at, top, &leaf(0))
                .expect("a value")
                .expect("held");
            assert!(
                matches!(state.node(value), Node::Header { .. }),
                "the loop writes it: {:?}",
                state.node(value)
            );
        });
        eprintln!("{levels} levels: {work}");
        assert!(work > 0, "the walk is counted at {levels} levels");
        if let Some(before) = before {
            assert!(
                work <= 5 * before,
                "{work} at {levels} levels, {before} at half as many"
            );
        }
        before = Some(work);
    }
}

/// A function that takes a reference down `levels` two-way choices and then writes through it and
/// rebinds it in `loops` nested loops. Both arms of a choice take the same field here and the other
/// field goes no deeper, so that the front end, which walks types, checks it at any depth;
/// [`part_the_arms`] parts them.
fn carried_descent(levels: usize, loops: usize) -> String {
    let types = (1..=levels)
        .map(|level| {
            let below = if level == 1 {
                "u64".to_owned()
            } else {
                format!("T{}", level - 1)
            };
            format!("struct T{level} {{\n  a: Box<{below}>;\n  b: u64;\n}}\n\n")
        })
        .collect::<String>();
    let steps = (0..levels)
        .rev()
        .map(|level| {
            let above = level + 1;
            format!("  let q{level} = &q{above}^.a.inner;\n  if n > {level}_u64 {{\n    set q{level} = &q{above}^.a.inner;\n  }}\n")
        })
        .collect::<String>();
    let heads = (0..loops)
        .map(|depth| format!("{}for (i{depth} in 0_u64..n) {{\n", "  ".repeat(depth + 1)))
        .collect::<String>();
    let inside = "  ".repeat(loops + 1);
    let ends = (1..=loops)
        .rev()
        .map(|depth| format!("{}}}\n", "  ".repeat(depth)))
        .collect::<String>();
    format!(
        "{types}fn carried(root: &T{levels}, n: u64) -> result: unit writes(root) {{\n  let q{levels} = root;\n{steps}{heads}{inside}set q0^ = n;\n{inside}set q0 = &q1^.a.inner;\n{ends}  set q0^ = 5_u64;\n  return unit;\n}}\n"
    )
}

/// Has the second arm of each choice of [`carried_descent`] take the other
/// field, which gets the type of the first, and gives how many it changed.
fn part_the_arms(kept: &mut KeptForm) -> usize {
    for nominal in &mut kept.nominals {
        if let CheckedNominalKind::Struct { fields } = &mut nominal.kind
            && let [first, second] = fields.as_mut_slice()
            && (first.name.as_str(), second.name.as_str()) == ("a", "b")
            && matches!(first.ty, CheckedType::Nominal(_))
        {
            second.ty = first.ty;
        }
    }
    let form = &mut kept.form;
    let mut formed: std::collections::HashMap<IrRootId, usize> = std::collections::HashMap::new();
    let mut parted = 0;
    for block in &mut form.blocks {
        for instruction in &mut block.instructions {
            let IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) = instruction
            else {
                continue;
            };
            let mut other = form.analysis.places[place.index()].clone();
            if other.steps.get(1) != Some(&IrStep::Field(0)) {
                continue;
            }
            other.steps[1] = IrStep::Field(1);
            let formed = formed.entry(other.base).or_default();
            *formed += 1;
            if *formed == 2 {
                *place = crate::ir::IrPlaceId(
                    u32::try_from(form.analysis.places.len()).expect("a place id"),
                );
                form.analysis.places.push(other);
                parted += 1;
            }
        }
    }
    parted
}

/// [REF-1] describing a loop's reference after a descent of two-way choices
/// lists no path: the values and nodes it visits grow with the levels, at one
/// header and at two nested ones, where the paths double at each level.
#[test]
fn a_header_after_a_descent_is_described_in_work_that_grows_with_its_levels() {
    for loops in [1, 2] {
        for levels in [8, 16, 32] {
            let mut forms = forms_of(&carried_descent(levels, loops), &["carried"]);
            assert_eq!(
                part_the_arms(&mut forms[0]),
                levels,
                "each level is a choice of two fields"
            );
            let form = kept(&forms, "carried");
            let mut state = form.state().expect("the state forms");
            let holder = root(
                &form.form,
                IrRootKey::Holder(let_binding(&form.function, 2 * levels - 1)),
            );
            let (point, place) = last_write(&form.form, holder);
            let places = state
                .place_paths(point, place)
                .expect("resolves")
                .expect("known");
            let work = state.description_places;
            eprintln!("{loops} loops, {levels} levels: {work}");
            assert!(
                work >= levels,
                "the descent is visited: {work} at {levels} levels"
            );
            // One bound in proportion to the levels, at each depth. It stands
            // before the description, so that listing the paths fails here, at
            // 8 levels.
            assert!(
                work <= 40 * levels * loops * loops,
                "{work} at {levels} levels in {loops} loops"
            );
            assert!(
                matches!(places.as_slice(), [(_, path)] if matches!(path.as_slice(), [Step::Tail(_)])),
                "one cover at {levels} levels: {places:?}"
            );
        }
    }
}

/// A loop that writes one field of the elements of a slice that was sliced
/// again, or not, at each of `levels` branches before it.
fn sliced_again(levels: usize) -> String {
    let slices = (0..levels)
        .map(|level| format!("  if n > {level}_u64 {{\n    set r = &r^[0_u64..r^.len];\n  }}\n"))
        .collect::<String>();
    format!(
        "fn sliced_again(items: &[Counter], n: u64) -> result: unit writes(items) {{\n  let r = &items^[0_u64..items^.len];\n{slices}  for (i in 0_u64..r^.len) {{\n    set r^[i].count = 1_u8;\n  }}\n  return unit;\n}}\n"
    )
}

/// [STATE-5, REF-4] finding which elements of the base a loop writes through a slice that may be
/// sliced again at each branch before it grows with the branches and not with the choices they make
/// together, and the elements' other field keeps its value.
#[test]
fn the_writes_of_a_loop_through_a_slice_sliced_again_grow_with_its_branches() {
    let [few, many] = [3, 6].map(|levels| {
        let mut work = 0;
        with_state_of(&sliced_again(levels), "sliced_again", |kept, state| {
            let items = root(&kept.form, storage(parameter(&kept.function, "items")));
            let at = return_point(&kept.form);
            let n = parameter_value(kept, state, "n");
            let field = |field: u32| [Step::Index(n), Step::Field(field)];
            let counting = Counting::start();
            let other = state.value_at(at, items, &field(1)).expect("a value");
            work = counting.of(Tally::PlacePair) as usize;
            assert_eq!(
                other,
                state.entry_value(items, &field(1)).expect("a value"),
                "the loop keeps it"
            );
            let count = state
                .value_at(at, items, &field(0))
                .expect("a value")
                .expect("held");
            assert!(
                matches!(state.node(count), Node::Header { .. }),
                "the loop writes it: {:?}",
                state.node(count)
            );
        });
        work
    });
    eprintln!("{few} at 3 branches, {many} at 6");
    assert!(few >= 3, "the slices are passed: {few}");
    assert!(many <= 5 * few, "{few} at 3 branches, {many} at 6");
}

/// Loops nested deeper settle in rounds that grow with the depth, since an
/// inner loop is not solved again from its start for each outer round.
#[test]
fn nested_loops_settle_in_rounds_that_grow_with_their_depth() {
    let rounds = [2, 4, 8].map(|depth| growth(&nested_loops(depth), "nested_loops").2);
    for (depth, rounds) in [2, 4, 8].into_iter().zip(rounds) {
        assert!(rounds <= 2 * depth + 4, "{rounds} rounds at depth {depth}");
    }
}

/// [OWN-7] the unknown steps of a loop's reference are one place beside the
/// same steps and may overlap anything else, while a known prefix before
/// them still separates.
#[test]
fn unknown_steps_overlap_all_but_what_a_prefix_or_a_suffix_separates() {
    let (one, other) = (ValueId(0), ValueId(1));
    let below = |field: u32, tail: ValueId, suffix: u32| {
        vec![Step::Field(field), Step::Tail(tail), Step::Field(suffix)]
    };
    let certain = |meet: Meet| Overlap::Meet {
        conditions: Vec::new(),
        meet,
    };
    assert_eq!(
        compare(&below(0, one, 0), &below(0, one, 0)),
        certain(Meet::Equal)
    );
    assert_eq!(
        compare(&below(0, one, 0), &below(0, one, 1)),
        Overlap::Disjoint
    );
    assert_eq!(
        compare(&below(0, one, 0), &below(0, other, 1)),
        Overlap::Possible
    );
    assert_eq!(
        compare(&below(0, one, 0), &below(1, one, 0)),
        Overlap::Disjoint
    );
    assert_eq!(
        compare(
            &below(0, one, 0),
            &[Step::Field(0), Step::Deref, Step::Field(1)]
        ),
        Overlap::Possible
    );
    assert_eq!(
        compare(&[Step::Field(0)], &below(0, one, 0)),
        certain(Meet::Prefix)
    );
    assert_eq!(
        compare(&below(0, one, 0), &[Step::Field(0)]),
        certain(Meet::Below(1))
    );
    assert_eq!(
        position(
            Step::Tail(one),
            Step::Tail(one),
            [None, None],
            &|_| false,
            |_, _| Err("no condition is asked")
        ),
        Ok(Position::Meet {
            surely: false,
            on: false,
            over: false
        }),
        "two iterations' unknown steps are not one place"
    );
}

/// The loop header of `form` that carries `root`.
fn header_of(form: &IrFunction, root: IrRootId) -> usize {
    form.blocks
        .iter()
        .position(|block| {
            block.parameter_roles.iter().any(|role| {
                role.of == IrParameterOf::Content(root)
                    && matches!(
                        form.analysis.regions[role.region.index()].kind,
                        IrRegionKind::Loop(_) | IrRegionKind::CountedLoop(_)
                    )
            })
        })
        .expect("a loop header carries the root")
}

fn header_point(block: usize) -> Point {
    Point {
        block: IrBlockId(u32::try_from(block).expect("a block id")),
        index: 0,
    }
}

/// [STATE-1] a value one iteration computes is not the next iteration's:
/// at the loop header, the variable it was stored in holds one iteration's
/// value, and no fact of the previous iteration's comparison holds there,
/// while it holds after the comparison in the body; a fact added before the
/// loop holds there.
#[test]
fn an_instruction_in_a_loop_is_not_its_previous_iteration() {
    let items = "fn walk(limit: u64) -> result: u64 pure {\n  let total = 0_u64;\n  loop @walk {\n    let step = total +wrap 1_u64;\n    if step == limit {\n      break @walk;\n    }\n    set total = step;\n  }\n  return total;\n}\n";
    with_state_of(items, "walk", |kept, state| {
        let form = &kept.form;
        let total = root(form, storage(let_binding(&kept.function, 0)));
        let header = header_of(form, total);
        let at_header = state
            .value_at(header_point(header), total, &[])
            .expect("a value")
            .expect("total holds a value");
        assert!(
            matches!(state.node(at_header), Node::Header { .. }),
            "total at the header: {:?}",
            state.node(at_header)
        );
        let (write, step) = instructions(form)
            .into_iter()
            .find_map(|(point, instruction)| match instruction {
                IrAnalysisInstruction::Write {
                    place,
                    value,
                    declares: false,
                    ..
                } if form.analysis.places[place.index()].base == total => Some((point, *value)),
                _ => None,
            })
            .expect("set total = step");
        let step = state.class(step).expect("a class");
        assert_ne!(
            at_header, step,
            "the header is not the last iteration's step"
        );
        let in_body = state.facts(write).expect("facts");
        let compared = in_body
            .iter()
            .find_map(|fact| match fact {
                Fact::Selection {
                    value,
                    selected: Selected::Tag(tag),
                } if *tag == truth_tag(false) => Some(*value),
                _ => None,
            })
            .expect("the body continues where step != limit");
        let at_entry = state.facts(header_point(header)).expect("facts");
        assert!(
            at_entry
                .iter()
                .all(|fact| !fact.values().contains(&compared)),
            "no fact of the comparison reaches the header: {at_entry:?}"
        );
        // A fact a later source adds before the loop holds where the loop is
        // entered, and so at its header.
        let limit = parameter_value(kept, state, "limit");
        let bounded = Fact::Relation(relate(
            &Sum::term(limit),
            Written::LessEqual,
            &Sum::constant(Num::from(100_i128)),
        ));
        state.add(
            Point {
                block: IrBlockId(0),
                index: 0,
            },
            bounded.clone(),
        );
        let at_entry = state.facts(header_point(header)).expect("facts");
        assert!(at_entry.contains(&bounded), "{at_entry:?}");
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [OP-11, STATE-1] Halo's `exchange`: after `swap`, `active` holds what
/// `saved` held at entry, so the exit `active^.inner.len` and the entry
/// `saved^.inner.len` are one value.
#[test]
fn swap_gives_each_place_the_others_old_value() {
    let items = "fn exchange(active: &Box<Slots<u64>>, saved: &Box<Slots<u64>>) -> r: unit writes(active), writes(saved) contract {\n  requires saved^.inner.len >= 256_u64;\n  ensures active^.inner.len >= 256_u64;\n} {\n  swap(first: active, second: saved);\n  return unit;\n}\n";
    with_state_of(items, "exchange", |kept, state| {
        let form = &kept.form;
        let active = root(form, storage(parameter(&kept.function, "active")));
        let saved = root(form, storage(parameter(&kept.function, "saved")));
        let call = instructions(form)
            .into_iter()
            .find_map(|(point, instruction)| {
                matches!(instruction, IrAnalysisInstruction::Call { .. }).then_some(point)
            })
            .expect("the swap");
        let length = [Step::Deref, Step::Measure(CheckedMeasure::Length)];
        let entry = state
            .value_at(call, saved, &length)
            .expect("a value")
            .expect("saved holds a value");
        assert!(
            matches!(state.node(entry), Node::Entry { root, .. } if *root == saved),
            "{:?}",
            state.node(entry)
        );
        let exit = state
            .value_at(return_point(form), active, &length)
            .expect("a value")
            .expect("active holds a value");
        assert_eq!(
            exit,
            entry,
            "active^.inner.len at exit: {:?}",
            state.node(exit)
        );
        // The postcondition's reads name those values: a read keys `inner`
        // as field 0 of the `Box`.
        let length_read = |position: u32, version: Version| Read {
            root: Root::Parameter(position),
            steps: vec![
                ReadStep::Referent,
                ReadStep::Field(0),
                ReadStep::Measure(CheckedMeasure::Length),
            ],
            version,
            domain: DomainSide::ProvedBefore,
        };
        let at_exit = state
            .value_of(return_point(form), &length_read(0, Version::AtPoint))
            .expect("a value");
        assert_eq!(at_exit, Some(entry), "active^.inner.len: {at_exit:?}");
        let saved_at_entry = state
            .value_of(return_point(form), &length_read(1, Version::Entry))
            .expect("a value");
        assert_eq!(
            saved_at_entry,
            Some(entry),
            "entry(saved)^.inner.len: {saved_at_entry:?}"
        );
    });
}

/// [EFF-5, STATE-1] a call renews only the paths its substituted row writes.
#[test]
fn a_call_keeps_the_paths_its_row_does_not_write() {
    let items = "fn touch(value: &Outer) -> result: unit writes(value.a) {\n  set value^.a = Inner(x: 7_u64);\n  return unit;\n}\n\nfn keeps(start: u64) -> result: u64 pure {\n  let inner = Inner(x: 1_u64);\n  let s = Outer(a: inner, b: start);\n  touch(value: &s);\n  let kept = s.b;\n  let renewed = s.a.x;\n  return kept;\n}\n";
    with_state_of(items, "keeps", |kept, state| {
        let kept_value = bound(kept, state, 3);
        let renewed = bound(kept, state, 4);
        let start = parameter_value(kept, state, "start");
        assert_eq!(kept_value, start, "s.b: {:?}", state.node(kept_value));
        assert!(is_fresh(state, renewed), "s.a.x: {:?}", state.node(renewed));
    });
}

/// [EFF-5, PAR-1] a call's accesses are its callee's declared row with the
/// actual paths substituted: the read entries as well as the write entries,
/// each at the place its reference argument names.
#[test]
fn a_call_reads_and_writes_the_substituted_paths_of_its_row() {
    let items = "fn carry(from: &Outer, to: &Outer) -> result: unit reads(from.b), writes(to.a) {\n  let b = from^.b;\n  set to^.a = Inner(x: b);\n  return unit;\n}\n\nfn calls(start: u64) -> result: u64 pure {\n  let first = Inner(x: 1_u64);\n  let second = Inner(x: 2_u64);\n  let s = Outer(a: first, b: start);\n  let t = Outer(a: second, b: start);\n  carry(from: &s, to: &t);\n  return start;\n}\n";
    with_state_of(items, "calls", |kept, state| {
        let s = root(&kept.form, storage(let_binding(&kept.function, 2)));
        let t = root(&kept.form, storage(let_binding(&kept.function, 3)));
        let (point, through) = instructions(&kept.form)
            .into_iter()
            .find_map(|(point, instruction)| match instruction {
                IrAnalysisInstruction::Call { call, .. } => Some((
                    point,
                    call.arguments
                        .iter()
                        .map(|argument| Through::Value(argument.value))
                        .collect::<Vec<_>>(),
                )),
                _ => None,
            })
            .expect("the call of carry");
        let accesses = state.accesses(point).expect("the call's accesses");
        assert_eq!(
            accesses,
            vec![
                Access {
                    kind: AccessKind::Read,
                    place: state.accessed(s, &[Step::Field(1)]),
                    argument: Some(0),
                    through: through[0],
                },
                Access {
                    kind: AccessKind::Write,
                    place: state.accessed(t, &[Step::Field(0)]),
                    argument: Some(1),
                    through: through[1],
                },
            ],
            "carry(from: &s, to: &t) reads s.b and writes t.a"
        );
    });
}

/// [STATE-1] two reference parameters are two roots: a write through one
/// leaves what the other reads.
#[test]
fn two_reference_parameters_keep_their_read_paths_across_each_others_writes() {
    let items = "fn separate(first: &Inner, second: &Inner) -> result: u64 reads(second), writes(first) {\n  let before = second^.x;\n  set first^.x = 5_u64;\n  let after = second^.x;\n  return after;\n}\n";
    with_state_of(items, "separate", |kept, state| {
        let before = bound(kept, state, 0);
        let after = bound(kept, state, 2);
        assert_eq!(before, after, "{:?}", state.node(after));
    });
}

/// [REF-1, STATE-1] rebinding a reference changes only what it names: the
/// old referent keeps its values, and a write through the reference reaches
/// the new one.
#[test]
fn a_rebinding_keeps_the_old_referents_values() {
    let items = "fn rebound(x: u64) -> result: u64 pure {\n  let s = Inner(x: 1_u64);\n  let t = Inner(x: 2_u64);\n  let r = &s;\n  let before = s.x;\n  set r = &t;\n  set r^.x = x;\n  let after = s.x;\n  let through = t.x;\n  return after;\n}\n";
    with_state_of(items, "rebound", |kept, state| {
        let before = bound(kept, state, 3);
        let after = bound(kept, state, 6);
        let through = bound(kept, state, 7);
        let x = parameter_value(kept, state, "x");
        assert_eq!(before, after, "s.x: {:?}", state.node(after));
        assert_eq!(through, x, "t.x: {:?}", state.node(through));
    });
}

/// [STATE-1] a join keeps a value every arm gives and selects by arm
/// otherwise; a call's result in one arm is such a value (#226's witness).
#[test]
fn a_join_keeps_only_values_every_arm_holds() {
    let items = "fn arms(flag: Bool, x: u64) -> result: u64 pure {\n  let inner = Inner(x: 1_u64);\n  let s = Outer(a: inner, b: 2_u64);\n  let before = s.b;\n  if flag {\n    set s.a = Inner(x: x);\n  } else {\n    set s.a = Inner(x: 3_u64);\n  }\n  let kept = s.b;\n  let chosen = s.a.x;\n  return chosen;\n}\n\nfn g(v: u8) -> r: u8 pure contract {\n  ensures r == v;\n} {\n  return v;\n}\n\nfn witness() -> r: u8 pure {\n  let a = array_filled::<u8, 1>(value: 255_u8);\n  let y = a[0_u64];\n  let y0 = y;\n  if y < 255_u8 {\n    set y = y + 1_u8;\n    let w = g(v: y);\n    set y = w;\n  }\n  let after = y;\n  return y0;\n}\n";
    let forms = forms_of(items, &["arms", "witness"]);
    let arms = kept(&forms, "arms");
    let mut state = arms.state().expect("the state forms");
    let before = bound(arms, &mut state, 2);
    let kept_value = bound(arms, &mut state, 4);
    let chosen = bound(arms, &mut state, 5);
    assert_eq!(before, kept_value, "s.b: {:?}", state.node(kept_value));
    assert!(
        matches!(state.node(chosen), Node::Select { arms, .. } if arms.len() == 2),
        "s.a.x: {:?}",
        state.node(chosen)
    );
    let witness = kept(&forms, "witness");
    let mut state = witness.state().expect("the state forms");
    let y = bound(witness, &mut state, 1);
    let after = bound(witness, &mut state, 4);
    assert!(
        matches!(state.node(after), Node::Select { arms, .. } if arms.contains(&y)),
        "y after the join: {:?}",
        state.node(after)
    );
    assert_ne!(after, y, "the call's result arm differs from y");
}

/// [STATE-3] the results of the exact multiplication at two operands are one
/// value in either order, and those of any other row are not.
#[test]
fn only_an_exact_product_is_one_value_in_both_orders() {
    let items = "fn both(n: u64, p: u64) -> result: u64 pure contract {\n  requires n <= p;\n  requires p <= n;\n  requires p <= 1000_u64;\n} {\n  let np = n * p;\n  let pn = p * n;\n  let less = n - p;\n  let more = p - n;\n  let wrapped = n *wrap p;\n  let swapped = p *wrap n;\n  return np;\n}\n";
    with_state_of(items, "both", |kept, state| {
        let [np, pn, less, more, wrapped, swapped] =
            [0, 1, 2, 3, 4, 5].map(|position| bound(kept, state, position));
        assert_eq!(
            np,
            pn,
            "n * p and p * n: {:?} and {:?}",
            state.node(np),
            state.node(pn)
        );
        assert_ne!(less, more, "n - p and p - n");
        assert_ne!(wrapped, swapped, "the wrapping row has its own results");
    });
}

/// [STATE-1] a loop header renews only the paths its loop may write.
#[test]
fn a_loop_header_renews_only_written_paths() {
    let items = "fn sweep(limit: u64) -> result: u64 pure {\n  let inner = Inner(x: 1_u64);\n  let s = Outer(a: inner, b: 2_u64);\n  let before = s.b;\n  let i = 0_u64;\n  loop @sweep {\n    if i == limit {\n      break @sweep;\n    }\n    set s.a = Inner(x: i);\n    set i = i +wrap 1_u64;\n  }\n  let kept = s.b;\n  let renewed = s.a.x;\n  return kept;\n}\n";
    with_state_of(items, "sweep", |kept, state| {
        let before = bound(kept, state, 2);
        let kept_value = bound(kept, state, 5);
        let renewed = bound(kept, state, 6);
        assert_eq!(before, kept_value, "s.b: {:?}", state.node(kept_value));
        assert!(
            matches!(state.node(renewed), Node::Header { .. }),
            "s.a.x: {:?}",
            state.node(renewed)
        );
    });
}

/// [STATE-3, STATE-5, OP-17] at the header of a loop that calls a storage row,
/// `cap` keeps its entry value and `len` does not: the row of `place_back`
/// writes the window's `next` and `len`, and `place_front`, whose row writes
/// the window, gives the capacity unchanged.
#[test]
fn a_storage_row_in_a_loop_renews_only_the_measures_it_changes() {
    for operation in ["place_back", "place_front"] {
        let items = format!(
            "fn fill(q: &Box<Ring<u8>>, limit: u64) -> result: u64 writes(q) {{\n  let entry_cap = q^.inner.cap;\n  let entry_len = q^.inner.len;\n  let i = 0_u64;\n  loop @fill {{\n    if i == limit {{\n      break @fill;\n    }}\n    if q^.inner.len < q^.inner.cap {{\n      {operation}(window: &q^.inner, value: 1_u8);\n    }}\n    set i = i +wrap 1_u64;\n  }}\n  let cap = q^.inner.cap;\n  let len = q^.inner.len;\n  return cap;\n}}\n"
        );
        with_state_of(&items, "fill", |kept, state| {
            let entry_cap = bound(kept, state, 0);
            let entry_len = bound(kept, state, 1);
            let cap = bound(kept, state, 4);
            let len = bound(kept, state, 5);
            assert_eq!(
                cap,
                entry_cap,
                "cap with {operation}: {:?}",
                state.node(cap)
            );
            assert_ne!(
                len,
                entry_len,
                "len with {operation}: {:?}",
                state.node(len)
            );
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// [STATE-3, STATE-5, OP-17] the other prelude rows over one window: at the
/// header of a loop that calls one, `cap` keeps its entry value, since each
/// row's Result facts give it unchanged; `len` is renewed by each, and so is
/// an element a row may take away or move and a later one may replace.
#[test]
fn every_storage_row_in_a_loop_renews_what_it_changes() {
    let rows = [
        (
            "0_u64 < q^.inner.len",
            "let out = take_back(window: &q^.inner);",
        ),
        (
            "0_u64 < q^.inner.len",
            "let out = remove_at(window: &q^.inner, index: 0_u64);",
        ),
        (
            "q^.inner.len < q^.inner.cap",
            "insert_at(window: &q^.inner, index: 0_u64, value: 1_u8);",
        ),
        ("0_u64 < q^.inner.len", "clear(window: &q^.inner);"),
        (
            "0_u64 < q^.inner.len",
            "let out = take_front(window: &q^.inner);",
        ),
    ];
    for (guard, call) in rows {
        let items = format!(
            "fn drive(q: &Box<Ring<u8>>, limit: u64) -> result: u64 writes(q) contract {{\n  requires q^.inner.len >= 1_u64;\n}} {{\n  let entry_cap = q^.inner.cap;\n  let entry_len = q^.inner.len;\n  let entry_first = q^.inner[0_u64];\n  let i = 0_u64;\n  loop @drive {{\n    if i == limit {{\n      break @drive;\n    }}\n    if {guard} {{\n      {call}\n    }}\n    set i = i +wrap 1_u64;\n  }}\n  let cap = q^.inner.cap;\n  let len = q^.inner.len;\n  if 0_u64 < len {{\n  }} else {{\n    return cap;\n  }}\n  let first = q^.inner[0_u64];\n  return cap;\n}}\n"
        );
        with_state_of(&items, "drive", |kept, state| {
            let entry_cap = bound(kept, state, 0);
            let entry_len = bound(kept, state, 1);
            let entry_first = bound(kept, state, 2);
            let cap = bound(kept, state, 5);
            let len = bound(kept, state, 6);
            let first = bound(kept, state, 8);
            assert_eq!(cap, entry_cap, "cap with {call}: {:?}", state.node(cap));
            assert_ne!(len, entry_len, "len with {call}: {:?}", state.node(len));
            assert_ne!(
                first,
                entry_first,
                "the first element with {call}: {:?}",
                state.node(first)
            );
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// [EFF-5, STATE-1] a recursive call writes only what its row names: the
/// caller's own locals keep their values, and the written argument is
/// renewed.
#[test]
fn a_recursive_call_keeps_the_callers_values() {
    let items = "fn countdown(value: &Inner, n: u64) -> result: u64 writes(value) {\n  let local = Inner(x: 4_u64);\n  if n == 0_u64 {\n    set value^.x = 0_u64;\n    return 0_u64;\n  }\n  let before = local.x;\n  let less = n -wrap 1_u64;\n  let back = countdown(value: value, n: less);\n  let after = local.x;\n  return after;\n}\n";
    with_state_of(items, "countdown", |kept, state| {
        let before = bound(kept, state, 2);
        let after = bound(kept, state, 5);
        assert_eq!(before, after, "local.x: {:?}", state.node(after));
        let form = &kept.form;
        let value = root(form, storage(parameter(&kept.function, "value")));
        let written = state
            .value_at(return_point_after_call(form), value, &[Step::Field(0)])
            .expect("a value")
            .expect("value holds a value");
        assert!(
            is_fresh(state, written),
            "value^.x: {:?}",
            state.node(written)
        );
    });
}

/// The point before the last return, which follows the function's call.
fn return_point_after_call(form: &IrFunction) -> Point {
    let block = form
        .blocks
        .iter()
        .rposition(|block| matches!(block.terminator, IrTerminator::Return { .. }))
        .expect("a return");
    Point {
        block: IrBlockId(u32::try_from(block).expect("a block id")),
        index: form.blocks[block].instructions.len(),
    }
}

/// [STATE-1] a write of `s.a` renews every path below it, so a reference
/// into it formed after the write reads the written value (fragment F5).
#[test]
fn a_prefix_write_renews_a_reference_into_it() {
    let items = "fn prefixed(x: u64) -> result: u64 pure {\n  let inner = Inner(x: 1_u64);\n  let s = Outer(a: inner, b: 2_u64);\n  let before = s.a.x;\n  set s.a = Inner(x: x);\n  let r = &s.a.x;\n  let after = r^;\n  return after;\n}\n";
    with_state_of(items, "prefixed", |kept, state| {
        let before = bound(kept, state, 2);
        let after = bound(kept, state, 5);
        let x = parameter_value(kept, state, "x");
        assert_eq!(after, x, "r^: {:?}", state.node(after));
        assert_ne!(after, before);
    });
}

/// [STATE-1] an array element and an enum payload are paths like a field:
/// a written element reads back its value, and a payload binder is the
/// scrutinee's payload path.
#[test]
fn an_array_element_and_an_enum_payload_follow_the_same_rules() {
    let items = "fn elements(i: u64, x: u64) -> result: u64 pure contract {\n  requires i < 4_u64;\n} {\n  let a = array_filled::<u64, 4>(value: 0_u64);\n  set a[i] = x;\n  let same = a[i];\n  return same;\n}\n\nfn payload(s: Slot) -> result: u64 pure {\n  match s {\n    Full(value: inner) => {\n      return inner;\n    }\n    Empty() => {\n      return 0_u64;\n    }\n  }\n}\n";
    let forms = forms_of(items, &["elements", "payload"]);
    let elements = kept(&forms, "elements");
    let mut state = elements.state().expect("the state forms");
    let same = bound(elements, &mut state, 2);
    let x = parameter_value(elements, &mut state, "x");
    assert_eq!(same, x, "a[i]: {:?}", state.node(same));
    let payload = kept(&forms, "payload");
    let mut state = payload.state().expect("the state forms");
    let s = root(&payload.form, storage(parameter(&payload.function, "s")));
    let returned = payload
        .form
        .blocks
        .iter()
        .filter_map(|block| match block.terminator {
            IrTerminator::Return { value, .. } => Some(value),
            _ => None,
        })
        .map(|value| state.class(value).expect("a class"))
        .collect::<Vec<_>>();
    assert!(
        returned.iter().any(|value| matches!(
            state.node(*value),
            Node::Entry { root, path } if *root == s && path == &[Step::Payload { variant: 1, field: 0 }]
        )),
        "one return gives the binder, the payload of s: {:?}",
        returned.iter().map(|value| state.node(*value)).collect::<Vec<_>>()
    );
}

/// The state of every instance, a symbolic one included, forms, answers and
/// passes its checks, and forming it twice gives the same values.
#[test]
fn the_state_is_deterministic_and_symbolic_instances_build() {
    let items = "fn pass<T>(value: T) -> result: T pure {\n  return move value;\n}\n\nfn relay() -> result: u64 pure {\n  return pass::<u64>(value: 1_u64);\n}\n";
    let forms = forms_of(items, &["pass", "relay"]);
    assert!(
        forms.iter().any(|form| form
            .form
            .analysis
            .types
            .iter()
            .any(|ty| matches!(ty, CheckedType::Generic(_)))),
        "a symbolic instance of pass is built"
    );
    for form in &forms {
        assert_eq!(
            exercise(&form.form, form.function.id, &form.callees, form.types()),
            Ok(()),
            "{}",
            form.function.name
        );
        let mut first = form.state().expect("the state forms");
        let mut second = form.state().expect("the state forms");
        for index in 0..form.form.values.len() {
            let value = IrValueId(u32::try_from(index).expect("a value id"));
            let one = first.class(value);
            let other = second.class(value);
            assert_eq!(one, other, "{} value {index}", form.function.name);
            if let (Ok(one), Ok(other)) = (one, other) {
                assert_eq!(first.node(one), second.node(other));
            }
        }
    }
}

/// [STATE-1] a read at another subscript than a write's is the written
/// value where the subscripts are equal and the old value elsewhere; the
/// table proves nothing of the two, but two different integer constants are
/// never equal, so a read at one keeps its old value across a write at the
/// other.
#[test]
fn a_write_at_one_subscript_reads_another_as_a_condition_on_their_equality() {
    let items = "fn subscripts(i: u64, j: u64, x: u64) -> result: u64 pure contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n} {\n  let a = array_filled::<u64, 4>(value: 0_u64);\n  let before = a[j];\n  set a[i] = x;\n  let after = a[j];\n  return after;\n}\n\nfn constants(x: u64) -> result: u64 pure {\n  let a = array_filled::<u64, 4>(value: 0_u64);\n  let before = a[0_u64];\n  set a[1_u64] = x;\n  let after = a[0_u64];\n  return after;\n}\n";
    with_state_of(items, "constants", |kept, state| {
        let before = bound(kept, state, 1);
        let after = bound(kept, state, 3);
        assert_eq!(
            after,
            before,
            "a[0] after a[1] is written: {:?}",
            state.node(after)
        );
    });
    with_state_of(items, "subscripts", |kept, state| {
        let before = bound(kept, state, 1);
        let after = bound(kept, state, 3);
        let i = parameter_value(kept, state, "i");
        let j = parameter_value(kept, state, "j");
        let x = parameter_value(kept, state, "x");
        assert_eq!(
            state.node(after),
            &Node::Cond {
                conditions: vec![Condition::Equal(j, i)],
                then: x,
                otherwise: before,
            }
        );
    });
}

/// [STATE-1] after a write of `s.a`, a copy of the whole `s` keeps `s.b`:
/// a path above a write is the new content's own aggregate, whose other
/// parts keep their values.
#[test]
fn a_whole_copy_after_a_field_write_keeps_the_other_fields() {
    let items = "fn copied(x: u64) -> result: u64 pure {\n  let inner = Inner(x: 1_u64);\n  let s = Outer(a: inner, b: 2_u64);\n  let before = s.b;\n  set s.a = Inner(x: x);\n  let t = s;\n  let kept = t.b;\n  let written = t.a.x;\n  return kept;\n}\n";
    with_state_of(items, "copied", |kept, state| {
        let before = bound(kept, state, 2);
        let kept_value = bound(kept, state, 5);
        let written = bound(kept, state, 6);
        let x = parameter_value(kept, state, "x");
        assert_eq!(kept_value, before, "t.b: {:?}", state.node(kept_value));
        assert_eq!(written, x, "t.a.x: {:?}", state.node(written));
    });
}

/// [GIVE-1, STATE-1] destructuring, `give`, a match binder and `return`
/// only move values: each names the value it was given.
#[test]
fn give_return_destructuring_and_match_bindings_only_move_values() {
    let items = "fn moves(p: Outer, flag: Bool) -> result: u64 pure {\n  let Outer(a: left, b: right) = p;\n  let chosen = if flag {\n    give right;\n  } else {\n    give right;\n  }\n  return chosen;\n}\n\nfn bound_payload(s: Slot) -> result: u64 pure {\n  let got = match s {\n    Full(value: inner) => {\n      give inner;\n    }\n    Empty() => {\n      give 0_u64;\n    }\n  }\n  return got;\n}\n";
    let forms = forms_of(items, &["moves", "bound_payload"]);
    let moves = kept(&forms, "moves");
    let mut state = moves.state().expect("the state forms");
    let p = root(&moves.form, storage(parameter(&moves.function, "p")));
    let chosen = bound(moves, &mut state, 1);
    let returned = return_value(&moves.form);
    let returned = state.class(returned).expect("a class");
    assert_eq!(chosen, returned);
    assert!(
        matches!(state.node(chosen), Node::Entry { root, path } if *root == p && path == &[Step::Field(1)]),
        "chosen: {:?}",
        state.node(chosen)
    );
    let payload = kept(&forms, "bound_payload");
    let mut state = payload.state().expect("the state forms");
    let s = root(&payload.form, storage(parameter(&payload.function, "s")));
    let got = bound(payload, &mut state, 0);
    let Node::Select { arms, .. } = state.node(got).clone() else {
        panic!("got selects by arm: {:?}", state.node(got));
    };
    assert!(
        arms.iter().any(|arm| matches!(
            state.node(*arm),
            Node::Entry { root, path } if *root == s && path == &[Step::Payload { variant: 1, field: 0 }]
        )),
        "{arms:?}"
    );
}

fn return_value(form: &IrFunction) -> IrValueId {
    form.blocks
        .iter()
        .find_map(|block| match block.terminator {
            IrTerminator::Return { value, .. } => Some(value),
            _ => None,
        })
        .expect("a return")
}

/// [OP-10, STATE-1] `place_back` fills the slot at the old length with its
/// value and `take_back` hands over the last filled one, each changing one
/// slot of the window.
#[test]
fn an_end_place_and_an_end_take_change_one_slot() {
    let items = "fn ends(row: &Slots<u64, 4>, x: u64, k: u64) -> result: u64 writes(row) contract {\n  requires row^.len < 4_u64;\n  requires k < row^.len;\n} {\n  let n = row^.len;\n  let early = row^[k];\n  place_back(window: row, value: x);\n  let placed = row^[n];\n  let kept = row^[k];\n  return kept;\n}\n\nfn take(row: &Slots<u64, 4>, k: u64) -> result: u64 writes(row) contract {\n  requires k < row^.len;\n} {\n  let early = row^[k];\n  let taken = take_back(window: row);\n  return taken;\n}\n";
    let forms = forms_of(items, &["ends", "take"]);
    let ends = kept(&forms, "ends");
    let mut state = ends.state().expect("the state forms");
    let n = bound(ends, &mut state, 0);
    let early = bound(ends, &mut state, 1);
    let placed = bound(ends, &mut state, 3);
    let kept_value = bound(ends, &mut state, 4);
    let x = parameter_value(ends, &mut state, "x");
    let k = parameter_value(ends, &mut state, "k");
    assert_eq!(placed, x, "row^[n]: {:?}", state.node(placed));
    assert_eq!(
        state.node(kept_value),
        &Node::Cond {
            conditions: vec![Condition::Equal(k, n)],
            then: x,
            otherwise: early,
        }
    );
    let take = kept(&forms, "take");
    let mut state = take.state().expect("the state forms");
    let row = root(&take.form, storage(parameter(&take.function, "row")));
    let early = bound(take, &mut state, 0);
    let taken = bound(take, &mut state, 1);
    let k = parameter_value(take, &mut state, "k");
    let Node::Entry {
        root: taken_root,
        path,
    } = state.node(taken).clone()
    else {
        panic!("taken: {:?}", state.node(taken));
    };
    assert_eq!(taken_root, row);
    let [Step::Index(last)] = path.as_slice() else {
        panic!("taken: {path:?}");
    };
    let Node::Sum { terms, constant } = state.node(*last).clone() else {
        panic!("the last slot: {:?}", state.node(*last));
    };
    assert_eq!(constant, Num::from(-1), "one below the length");
    let [(length, Num::ONE)] = terms.as_slice() else {
        panic!("the length alone: {terms:?}");
    };
    let length = *length;
    assert!(
        matches!(state.node(length), Node::Entry { root, path } if *root == row && path == &[Step::Measure(CheckedMeasure::Length)]),
        "{:?}",
        state.node(length)
    );
    let slot = state
        .value_at(return_point(&take.form), row, &[Step::Index(k)])
        .expect("a value")
        .expect("row holds a value");
    let Node::Cond {
        conditions,
        then,
        otherwise,
    } = state.node(slot).clone()
    else {
        panic!("row^[k] after the take: {:?}", state.node(slot));
    };
    assert_eq!(conditions, vec![Condition::Equal(k, *last)]);
    assert!(is_fresh(&state, then), "{:?}", state.node(then));
    assert_eq!(otherwise, early);
}

/// The questions the structural judgment asks its oracle, `window_length_is_shared` being the
/// consumer's setting rather than a question.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Question {
    IndicesDistinct(CapturedValue, CapturedValue),
    IndexOutsideRange(CapturedValue, CapturedRange),
    RangesDisjoint(CapturedRange, CapturedRange),
    IndexIsLive(CapturedValue),
    RangeWithinLength(CapturedRange),
}

impl Question {
    /// One question, whichever operand order it is asked in.
    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::IndicesDistinct(a, b), Self::IndicesDistinct(c, d)) => {
                (a, b) == (c, d) || (a, b) == (d, c)
            }
            (Self::RangesDisjoint(a, b), Self::RangesDisjoint(c, d)) => {
                (a, b) == (c, d) || (a, b) == (d, c)
            }
            _ => self == other,
        }
    }
}

/// An oracle that records each question and proves only `proves`.
struct Recorder {
    asked: RefCell<Vec<Question>>,
    proves: Option<Question>,
    shared: bool,
}

impl Recorder {
    const fn new(proves: Option<Question>, shared: bool) -> Self {
        Self {
            asked: RefCell::new(Vec::new()),
            proves,
            shared,
        }
    }

    fn ask(&self, question: Question) -> bool {
        self.asked.borrow_mut().push(question);
        self.proves.is_some_and(|proved| proved.same(question))
    }
}

impl SeparationOracle for Recorder {
    fn indices_distinct(&self, left: CapturedValue, right: CapturedValue) -> bool {
        self.ask(Question::IndicesDistinct(left, right))
    }
    fn ranges_disjoint(&self, left: CapturedRange, right: CapturedRange) -> bool {
        self.ask(Question::RangesDisjoint(left, right))
    }
    fn index_is_live(&self, _window: &ResolvedPlace, index: CapturedValue) -> bool {
        self.ask(Question::IndexIsLive(index))
    }
    fn index_outside_range(&self, index: CapturedValue, range: CapturedRange) -> bool {
        self.ask(Question::IndexOutsideRange(index, range))
    }
    fn range_within_length(&self, _window: &ResolvedPlace, range: CapturedRange) -> bool {
        self.ask(Question::RangeWithinLength(range))
    }
    fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
        self.shared
    }
}

fn captured(value: ValueId) -> CapturedValue {
    CapturedValue::new(CaptureId::source(value.0), CapturedTerm::Opaque)
}

fn captured_range(start: ValueId, end: ValueId) -> CapturedRange {
    CapturedRange {
        start: captured(start),
        end: captured(end),
        all: false,
    }
}

/// The structural judgment's step for one of the state's.
fn active_step(step: Step, formation: u32) -> PlaceStep {
    match step {
        Step::Field(field) => PlaceStep::Field(field),
        Step::Payload { variant, field } => PlaceStep::Payload { variant, field },
        Step::Deref => PlaceStep::Deref,
        // The structural judgment subscripts a shared map as any other place.
        Step::Index(index) | Step::Key(index) => PlaceStep::Index(captured(index)),
        Step::Entries(selection) => PlaceStep::Entries(captured(selection)),
        Step::Page(index) => PlaceStep::Page(captured(index)),
        Step::Range { start, end } => PlaceStep::Range(captured_range(start, end)),
        Step::Part { part, .. } => PlaceStep::Part(part),
        Step::Measure(measure) => PlaceStep::Measure(measure),
        Step::All => PlaceStep::Range(CapturedRange {
            all: true,
            ..captured_range(ValueId(formation), ValueId(formation + 1))
        }),
        Step::Tag => panic!("the structural judgment has no tag step"),
        Step::Tail(_) => {
            panic!("the structural judgment has no step of a loop header's description")
        }
    }
}

/// The one question whose proved answer separates what `condition` joins.
fn question(condition: &Condition) -> Question {
    match *condition {
        Condition::Equal(left, right) => Question::IndicesDistinct(captured(left), captured(right)),
        Condition::Within { index, start, end } => {
            Question::IndexOutsideRange(captured(index), captured_range(start, end))
        }
        Condition::RangesMeet { left, right } => Question::RangesDisjoint(
            captured_range(left.0, left.1),
            captured_range(right.0, right.1),
        ),
        Condition::AtOrPast { index, .. } => Question::IndexIsLive(captured(index)),
        Condition::RangePast { start, end, .. } => {
            Question::RangeWithinLength(captured_range(start, end))
        }
        Condition::Less(..) => panic!("no comparison of two paths is a condition `<`"),
        Condition::Taken { .. } => panic!("no comparison of two paths is a condition on a join"),
    }
}

/// Checks `compare` against the structural judgment over every ordered pair of `paths`, the
/// structural judgment reading one window length where `shared`.
fn agree(paths: &[Vec<Step>], shared: bool) -> usize {
    let place = |path: &[Step], formation| ResolvedPlace {
        root: PlaceRoot::Binding(BindingId(0)),
        path: path
            .iter()
            .map(|step| active_step(*step, formation))
            .collect(),
    };
    let mut pairs = 0;
    for read in paths {
        for written in paths {
            pairs += 1;
            let mine = compare(read, written);
            let (left, right) = (place(read, 10), place(written, 12));
            let oracle = Recorder::new(None, shared);
            let overlaps = places_overlap(&oracle, &left, &right);
            let asked = oracle.asked.into_inner();
            let pair = format!(
                "{read:?} beside {written:?}: {mine:?}, active {overlaps} asking {asked:?}"
            );
            // A key and a key set are no integers: where the paths first differ at one, no
            // condition relates them, whatever the structural judgment asks.
            if let Some((left, right)) =
                read.iter().zip(written).find(|(left, right)| left != right)
                && (matches!(left, Step::Key(_) | Step::Entries(_))
                    || matches!(right, Step::Key(_) | Step::Entries(_)))
            {
                assert!(
                    matches!(mine, Overlap::Possible),
                    "a key of another class, or a key beside another step, may overlap: {pair}"
                );
            }
            // A value read of one variant's payload finds what a write of another's left there
            // [STATE-3]; the structural judgment asks whether the storage is one [OWN-7].
            let variants = read.iter().zip(written).find(|(left, right)| left != right).is_some_and(|steps| {
                matches!(steps, (Step::Payload { variant: left, .. }, Step::Payload { variant: right, .. }) if left != right)
            });
            match &mine {
                Overlap::Disjoint if variants => {}
                Overlap::Disjoint => assert!(
                    !overlaps,
                    "disjoint only where the structural judgment separates without a proof: {pair}"
                ),
                Overlap::Meet { conditions, .. } => {
                    for condition in conditions {
                        let wanted = question(condition);
                        assert!(
                            asked.iter().any(|asked| asked.same(wanted)),
                            "a condition is the negation of a question the structural judgment asks: {pair}"
                        );
                        let proving = Recorder::new(Some(wanted), shared);
                        assert!(
                            !places_overlap(&proving, &left, &right),
                            "the question's proved answer separates the pair: {pair}"
                        );
                    }
                }
                Overlap::Alternatives(_) => {
                    panic!("a single path comparison cannot align an unknown tail: {pair}")
                }
                Overlap::Possible => {}
            }
            if overlaps && asked.is_empty() && !variants {
                assert!(
                    matches!(
                        mine,
                        Overlap::Possible
                            | Overlap::Meet {
                                meet: Meet::Equal | Meet::Below(_) | Meet::Prefix,
                                ..
                            }
                    ) && !matches!(&mine, Overlap::Meet { conditions, .. } if !conditions.is_empty()),
                    "where the structural judgment overlaps unasked, the pair may overlap: {pair}"
                );
            }
        }
    }
    pairs
}

/// [OWN-7, WIN-2] the state's one path comparison agrees with the structural overlap judgment over
/// every step kind, every window part, every measure and paths of an index below a range: each
/// condition is the negation of the one question the structural judgment asks, a disjoint answer is
/// one the structural judgment gives without a proof, and a pair the structural judgment overlaps
/// unasked may overlap.
#[test]
fn compare_agrees_with_the_active_overlap_judgment() {
    let [a, b, c, d, length] = [0, 1, 2, 3, 9].map(ValueId);
    let parts = [
        WindowPart::Next,
        WindowPart::Last,
        WindowPart::Filled,
        WindowPart::Free,
    ];
    let measures = [
        CheckedMeasure::Length,
        CheckedMeasure::Capacity,
        CheckedMeasure::Head,
        CheckedMeasure::Pages,
        CheckedMeasure::Bytes,
    ];
    let mut steps = vec![
        Step::Field(0),
        Step::Field(1),
        Step::Payload {
            variant: 0,
            field: 0,
        },
        Step::Payload {
            variant: 0,
            field: 1,
        },
        Step::Payload {
            variant: 1,
            field: 0,
        },
        Step::Deref,
        Step::Index(a),
        Step::Index(b),
        Step::Page(a),
        Step::Page(b),
        Step::Range { start: a, end: b },
        Step::Range { start: c, end: d },
        Step::Key(a),
        Step::Key(b),
        Step::Entries(a),
        Step::Entries(b),
    ];
    steps.extend(measures.map(Step::Measure));
    let mut shared = steps.iter().map(|step| vec![*step]).collect::<Vec<_>>();
    shared.extend(parts.map(|part| {
        vec![Step::Part {
            part,
            length: Some(length),
        }]
    }));
    shared.extend([
        vec![Step::Range { start: a, end: b }, Step::Index(a)],
        vec![Step::Range { start: a, end: b }, Step::Index(b)],
        vec![Step::Range { start: c, end: d }, Step::Index(a)],
        vec![Step::Field(0), Step::Index(a)],
        vec![Step::Field(0), Step::Index(b)],
        vec![Step::Field(1), Step::Index(a)],
        vec![Step::Entries(a), Step::Index(c)],
        vec![Step::Entries(b), Step::Index(c)],
        vec![Step::Entries(a), Step::Index(d)],
    ]);
    let mut unshared = steps.iter().map(|step| vec![*step]).collect::<Vec<_>>();
    unshared.extend(parts.map(|part| vec![Step::Part { part, length: None }]));
    // Separate formations must reach the same index question in both judgments.
    let runs = [a, b].map(|i| vec![Step::All, Step::Index(i)]);
    let pairs = agree(&shared, true) + agree(&unshared, false) + agree(&runs, false);
    assert!(pairs > 900, "{pairs} pairs");
}

/// [EFF-5, STATE-1] a call whose row writes a run reads an element as the
/// old value where the element lies outside the run, and as a new value
/// where it may lie inside.
#[test]
fn a_range_row_write_reads_an_element_as_a_condition_on_membership() {
    let items = "fn wipe(part: &[u64]) -> result: unit writes(part) {\n  if part^.len > 0_u64 {\n    set part^[0_u64] = 9_u64;\n  }\n  return unit;\n}\n\nfn write_run(window: &Slots<u64, 4>, lo: u64, hi: u64) -> result: unit writes(window[lo..hi]) contract {\n  requires lo <= hi;\n  requires hi <= window^.len;\n} {\n  wipe(part: &window^[lo..hi]);\n  return unit;\n}\n\nfn around(window: &Slots<u64, 4>, lo: u64, hi: u64, i: u64) -> result: u64 writes(window) contract {\n  requires lo <= hi;\n  requires hi <= window^.len;\n  requires i < window^.len;\n} {\n  let before = window^[i];\n  write_run(window: window, lo: lo, hi: hi);\n  let after = window^[i];\n  return after;\n}\n";
    with_state_of(items, "around", |kept, state| {
        let before = bound(kept, state, 0);
        let after = bound(kept, state, 2);
        let [lo, hi, i] = ["lo", "hi", "i"].map(|name| parameter_value(kept, state, name));
        let Node::Cond {
            conditions,
            then,
            otherwise,
        } = state.node(after).clone()
        else {
            panic!("window^[i]: {:?}", state.node(after));
        };
        assert_eq!(
            conditions,
            vec![Condition::Within {
                index: i,
                start: lo,
                end: hi
            }]
        );
        assert!(is_fresh(state, then), "{:?}", state.node(then));
        assert_eq!(otherwise, before);
    });
}

/// [OWN-7, STATE-1] a page of a paged window is never told apart from one
/// of its elements, so writing the page renews the element.
#[test]
fn a_page_step_against_an_index_renews_the_element() {
    let items = "fn fill(page: &[u64]) -> result: unit writes(page) {\n  if page^.len > 0_u64 {\n    set page^[0_u64] = 1_u64;\n  }\n  return unit;\n}\n\nfn paged(p: &Paged<u64>, k: u64, i: u64) -> result: u64 writes(p) contract {\n  requires k < p^.pages.len;\n  requires i < p^.len;\n} {\n  let before = p^[i];\n  fill(page: &p^.pages[k]);\n  let after = p^[i];\n  return after;\n}\n";
    with_state_of(items, "paged", |kept, state| {
        let before = bound(kept, state, 0);
        let after = bound(kept, state, 2);
        assert_ne!(before, after);
        assert!(
            is_fresh(state, after),
            "p.inner[i]: {:?}",
            state.node(after)
        );
    });
}

/// [OWN-7, STATE-3] an element below one page keeps its value across a write
/// below another page, and is renewed only where the two pages are one.
#[test]
fn a_write_below_one_page_keeps_the_elements_of_another() {
    let items = "fn paged(p: &Paged<u64>, a: u64, b: u64) -> result: u64 writes(p) contract {\n  requires a < p^.pages.len;\n  requires b < p^.pages.len;\n  requires 0_u64 < p^.pages[a].len;\n  requires 0_u64 < p^.pages[b].len;\n} {\n  let before = p^.pages[b][0_u64];\n  set p^.pages[a][0_u64] = 7_u64;\n  let after = p^.pages[b][0_u64];\n  return after;\n}\n";
    with_state_of(items, "paged", |kept, state| {
        let before = bound(kept, state, 0);
        let after = bound(kept, state, 2);
        let [a, b] = ["a", "b"].map(|name| parameter_value(kept, state, name));
        let Node::Cond {
            conditions,
            then,
            otherwise,
        } = state.node(after).clone()
        else {
            panic!("p^.pages[b][0_u64]: {:?}", state.node(after));
        };
        assert_eq!(conditions, vec![Condition::Equal(b, a)]);
        assert!(is_fresh(state, then), "{:?}", state.node(then));
        assert_eq!(otherwise, before);
    });
}

/// [WIN-2, STATE-1] a row that writes `next` keeps every live element: an
/// element reads its old value where it lies below the old length.
#[test]
fn a_next_row_write_keeps_the_live_elements() {
    let items = "fn push(row: &Slots<u64, 4>, value: u64) -> result: unit writes(row.len), writes(row.next) contract {\n  ensures row^.cap == entry(row)^.cap;\n} {\n  place_back(window: row, value: value);\n  return unit;\n}\n\nfn pushes(row: &Slots<u64, 4>, i: u64, x: u64) -> result: u64 writes(row) contract {\n  requires i < row^.len;\n} {\n  let before = row^[i];\n  push(row: row, value: x);\n  let after = row^[i];\n  return after;\n}\n";
    with_state_of(items, "pushes", |kept, state| {
        let before = bound(kept, state, 0);
        let after = bound(kept, state, 2);
        let i = parameter_value(kept, state, "i");
        let form = &kept.form;
        let row = root(form, storage(parameter(&kept.function, "row")));
        let call = instructions(form)
            .into_iter()
            .find_map(|(point, instruction)| {
                matches!(instruction, IrAnalysisInstruction::Call { .. }).then_some(point)
            })
            .expect("the push");
        let length = state
            .value_at(call, row, &[Step::Measure(CheckedMeasure::Length)])
            .expect("a value")
            .expect("row holds a value");
        let Node::Cond {
            conditions,
            then,
            otherwise,
        } = state.node(after).clone()
        else {
            panic!("row^[i]: {:?}", state.node(after));
        };
        assert_eq!(conditions, vec![Condition::AtOrPast { index: i, length }]);
        assert!(is_fresh(state, then), "{:?}", state.node(then));
        assert_eq!(otherwise, before);
    });
}

/// How many arms each alternative of a condition under one join alone names.
fn holding(state: &State<'_>, condition: ConditionId) -> Vec<usize> {
    let condition = state.condition(condition).expect("a condition");
    assert!(
        condition
            .alternatives
            .iter()
            .all(|(_, further)| further.is_none()),
        "{condition:?}"
    );
    condition
        .alternatives
        .iter()
        .map(|(arms, _)| arms.len())
        .collect()
}

/// [WIN-2, STATE-1] at a join, a fact some arms end with enters once,
/// guarded by the arms that lack it.
#[test]
fn an_arms_fact_holds_after_the_join_once_guarded_by_the_arms_that_lack_it() {
    let items = "fn guarded(k: u64, c: Bool) -> result: u64 pure {\n  let picked = match k {\n    0_u64 => {\n      if c {\n      } else {\n        return 1_u64;\n      }\n      give 10_u64;\n    }\n    1_u64 => {\n      if c {\n      } else {\n        return 2_u64;\n      }\n      give 20_u64;\n    }\n    else => {\n      give 30_u64;\n    }\n  }\n  return picked;\n}\n";
    with_state_of(items, "guarded", |kept, state| {
        let form = &kept.form;
        let c = parameter_value(kept, state, "c");
        let k = parameter_value(kept, state, "k");
        let join = form
            .blocks
            .iter()
            .position(|block| {
                block
                    .parameter_roles
                    .iter()
                    .any(|role| role.of == IrParameterOf::Delivered)
            })
            .expect("the value initializer's join");
        let facts = state.facts(header_point(join)).expect("facts");
        let on_c = facts
            .iter()
            .filter(|fact| fact.values().contains(&c))
            .collect::<Vec<_>>();
        assert!(
            matches!(
                on_c.as_slice(),
                [Fact::Guarded { condition, fact }]
                    if holding(state, *condition) == [2]
                        && **fact == Fact::Selection { value: c, selected: Selected::Tag(truth_tag(true)) }
            ),
            "the two arms that test c leave one fact, guarded by the third: {facts:?}"
        );
        let on_k = facts
            .iter()
            .filter(|fact| fact.values().contains(&k))
            .collect::<Vec<_>>();
        assert_eq!(on_k.len(), 3, "{facts:?}");
        assert!(
            on_k
                .iter()
                .all(|fact| matches!(fact, Fact::Guarded { condition, .. } if holding(state, *condition) == [1])),
            "{facts:?}"
        );
    });
}

/// [STATE-2] a fact a source adds after the state formed the facts past its
/// block reaches every later block: one added in an arm, or on an arm's
/// edge, enters the join guarded by the other arm. One added in the join
/// leaves the join's own entry as it was formed.
#[test]
fn a_fact_added_after_the_facts_were_formed_reaches_the_later_blocks() {
    let items = "fn split(c: Bool, a: u64) -> result: u64 pure {\n  let s = 0_u64;\n  if c {\n    set s = 1_u64;\n  }\n  return s + a;\n}\n";
    with_state_of(items, "split", |kept, state| {
        let a = parameter_value(kept, state, "a");
        let join = (0..kept.form.blocks.len())
            .map(|block| IrBlockId(u32::try_from(block).expect("a block id")))
            .find(|block| state.arm_sources(*block).len() == 2)
            .expect("the if's join");
        let entry = Point {
            block: join,
            index: 0,
        };
        state.facts(entry).expect("facts");
        let (in_arm, on_edge) = (
            Fact::Selection {
                value: a,
                selected: Selected::Integer(3),
            },
            Fact::Selection {
                value: a,
                selected: Selected::Integer(4),
            },
        );
        // The arm through the `if`'s body, whose block the other arm does
        // not pass through.
        let fork = state.fork(join);
        let sources = state.arm_sources(join);
        let body = sources
            .iter()
            .position(|source| Some(*source) != fork)
            .expect("an arm through the body");
        let other = 1 - body;
        state.add(state.end(sources[body]), in_arm.clone());
        let edge = state.arm_edges(join)[other];
        state
            .add_on_edge(edge, on_edge.clone())
            .expect("an edge of the join");
        let facts = state.facts(entry).expect("facts");
        for (fact, lacking) in [(&in_arm, other), (&on_edge, body)] {
            assert!(
                facts.iter().any(|held| matches!(
                    held,
                    Fact::Guarded { condition, fact: guarded }
                        if **guarded == *fact
                            && *state.condition(*condition).expect("a condition")
                                == JoinCondition { join, alternatives: vec![(vec![1 - lacking], None)] }
                )),
                "{fact:?} enters guarded by arm {lacking}: {facts:?}"
            );
        }
        let builds = state.entry_builds();
        let later = Point {
            block: join,
            index: 1,
        };
        state.add(
            later,
            Fact::Selection {
                value: a,
                selected: Selected::Integer(5),
            },
        );
        assert_eq!(state.facts(entry).expect("facts"), facts);
        assert_eq!(
            state.entry_builds(),
            builds,
            "the join's entry is not formed again"
        );
    });
}

/// [WIN-2, STATE-1] a row that writes `last` stands for every slot its
/// callee's successive `take_back` calls reach, so it renews every filled
/// element (`range2-neg-call-last-covers-successive-removals`).
#[test]
fn a_last_row_write_renews_every_filled_element() {
    let items = "fn refill(row: &Slots<u64, 2>) -> result: unit writes(row.last), writes(row.len), writes(row.next) contract {\n  requires row^.len == 2_u64;\n  ensures row^.len == 2_u64;\n  ensures row^.cap == entry(row)^.cap;\n} {\n  let removed_last = take_back(window: row);\n  let removed_first = take_back(window: row);\n  place_back(window: row, value: 9_u64);\n  place_back(window: row, value: 9_u64);\n  return unit;\n}\n\nfn probe(row: &Slots<u64, 2>) -> result: u64 writes(row) {\n  let before = row^[0_u64];\n  refill(row: row);\n  let after = row^[0_u64];\n  return after;\n}\n";
    with_state_of(items, "probe", |kept, state| {
        let after = bound(kept, state, 2);
        assert!(is_fresh(state, after), "row^[0]: {:?}", state.node(after));
    });
}

/// [REF-4, OWN-7] `all` is a range step, which is apart from a measure: a
/// write of an element through it leaves the number of segments.
#[test]
fn a_write_through_all_keeps_the_number_of_segments() {
    let items = "fn probe(s: &Segments<u64>, x: u64) -> result: u64 writes(s) {\n  let before = s^.len;\n  let all = &s^.all;\n  if 0_u64 < all^.len {\n    set all^[0_u64] = x;\n  }\n  let after = s^.len;\n  return after;\n}\n";
    with_state_of(items, "probe", |kept, state| {
        assert_eq!(bound(kept, state, 0), bound(kept, state, 3));
    });
}

/// [OWN-7, STATE-1] an element below one range is not told apart from an
/// element below another by their subscripts: where the two ranges may meet
/// the element read is new.
#[test]
fn two_overlapping_range_frames_renew_the_written_element() {
    let items = "fn frames(window: &Slots<u64, 8>, a: u64, b: u64, c: u64, d: u64, i: u64, j: u64) -> result: u64 writes(window) {\n  let first = &window^[a..b];\n  let second = &window^[c..d];\n  let before = second^[j];\n  set first^[i] = 5_u64;\n  let after = second^[j];\n  return after;\n}\n";
    with_state_of(items, "frames", |kept, state| {
        let before = bound(kept, state, 2);
        let after = bound(kept, state, 4);
        let [a, b, c, d] = ["a", "b", "c", "d"].map(|name| parameter_value(kept, state, name));
        let Node::Cond {
            conditions,
            then,
            otherwise,
        } = state.node(after).clone()
        else {
            panic!("second^[j]: {:?}", state.node(after));
        };
        assert_eq!(
            conditions,
            vec![Condition::RangesMeet {
                left: (c, d),
                right: (a, b)
            }]
        );
        assert!(is_fresh(state, then), "{:?}", state.node(then));
        assert_eq!(otherwise, before);
    });
}

/// The value at every place an instruction reaches after the function's
/// first write of an element, where the place names a part of the map the
/// parameter `m` refers to, directly or through a reference.
fn map_reads_after_the_write(kept: &KeptForm, state: &mut State<'_>) -> Vec<ValueId> {
    let form = &kept.form;
    let map = root(form, storage(parameter(&kept.function, "m")));
    let all = instructions(form);
    let written = all
        .iter()
        .find_map(|(point, instruction)| match instruction {
            IrAnalysisInstruction::Write {
                place,
                declares: false,
                ..
            } if form.analysis.places[place.index()]
                .steps
                .iter()
                .any(|step| matches!(step, IrStep::Index { .. })) =>
            {
                Some(*point)
            }
            _ => None,
        })
        .expect("an element write");
    let mut found = Vec::new();
    for (point, instruction) in all {
        let later = point.block.0 > written.block.0
            || (point.block == written.block && point.index > written.index);
        let Some(place) = instruction.place() else {
            continue;
        };
        if !later || state.place_roots(point, place).expect("the roots") != Some(vec![map]) {
            continue;
        }
        if let Some(value) = state.place_value(point, place).expect("a value") {
            found.push(value);
        }
    }
    found
}

/// Checks that the state of `name` forms and passes its own checks, and that
/// every read of the map `m` after its first element write is a new value:
/// neither the value read before nor the value written, nor one that holds
/// either under a condition on the keys.
fn map_reads_are_renewed(items: &str, name: &str) {
    let forms = forms_of(items, &[name]);
    let form = kept(&forms, name);
    assert_eq!(
        exercise(&form.form, form.function.id, &form.callees, form.types()),
        Ok(()),
        "{name}'s state"
    );
    let mut state = form.state().expect("the state forms");
    let reads = map_reads_after_the_write(form, &mut state);
    assert!(!reads.is_empty(), "{name} reads the map after the write");
    for read in reads {
        assert!(is_fresh(&state, read), "{:?}", state.node(read));
    }
}

/// [SHARE-1, STATE-1] a map key is no integer: a read under another key
/// after a write is a new value, with no condition on the keys.
#[test]
fn a_write_under_one_map_key_renews_a_read_under_another() {
    let items = "fn probe(m: &ConcurrentHashMap<u8>, a: &[u8], b: &[u8]) -> result: u8 reads(a), reads(b), writes(m) {\n  let seen = 0_u8;\n  set m^[a] = Some<u8>(value: 1_u8);\n  match m^[b] {\n    Some(value: observed) => {\n      set seen = observed^;\n    }\n    None() => {\n    }\n  }\n  return seen;\n}\n";
    map_reads_are_renewed(items, "probe");
}

/// [SHARE-2, STATE-1] the entries a key set selects may hold the entry a
/// key wrote: a read through the key set's entries is a new value.
#[test]
fn a_map_key_write_renews_an_entry_read_through_a_key_set() {
    let items = "fn probe(m: &ConcurrentHashMap<u8>, ks: &KeySet, k: &[u8]) -> result: u8 reads(ks), reads(k), writes(m) {\n  let seen = 0_u8;\n  set m^[k] = Some<u8>(value: 9_u8);\n  let es = &m^[ks^];\n  match es^[0_u64] {\n    Some(value: observed) => {\n      set seen = observed^;\n    }\n    None() => {\n    }\n  }\n  return seen;\n}\n";
    map_reads_are_renewed(items, "probe");
}

/// [SHARE-2, STATE-1] two key sets can hold one key at different
/// positions: a read through one's entries after a write through the
/// other's is a new value, whatever the positions.
#[test]
fn two_key_sets_renew_each_others_entries() {
    let items = "fn probe(m: &ConcurrentHashMap<u8>, first: &KeySet, second: &KeySet) -> result: u8 reads(first), reads(second), writes(m) {\n  let seen = 0_u8;\n  let written = &m^[first^];\n  set written^[0_u64] = Some<u8>(value: 4_u8);\n  let read = &m^[second^];\n  match read^[0_u64] {\n    Some(value: observed) => {\n      set seen = observed^;\n    }\n    None() => {\n    }\n  }\n  return seen;\n}\n";
    map_reads_are_renewed(items, "probe");
}

/// The value of each read of a state an atomic statement of `name` holds, in
/// order, its state having passed its own checks.
fn held_reads(items: &str, name: &str, run: impl FnOnce(&mut State<'_>, Vec<ValueId>)) {
    let forms = forms_of(items, &[name]);
    let form = kept(&forms, name);
    assert_eq!(
        exercise(&form.form, form.function.id, &form.callees, form.types()),
        Ok(()),
        "{name}'s state"
    );
    let mut state = form.state().expect("the state forms");
    let all = instructions(&form.form);
    let held = all
        .iter()
        .filter_map(|(_, instruction)| match instruction {
            IrAnalysisInstruction::Hold { root, .. } => Some(*root),
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut reads = Vec::new();
    for (point, instruction) in all {
        let IrAnalysisInstruction::Read { place, .. } = instruction else {
            continue;
        };
        let roots = state
            .place_roots(point, *place)
            .expect("the roots")
            .unwrap_or_default();
        if !roots.is_empty() && roots.iter().all(|root| held.contains(root)) {
            reads.push(
                state
                    .place_value(point, *place)
                    .expect("a value")
                    .expect("the held state has a value"),
            );
        }
    }
    run(&mut state, reads);
}

/// [SHARE-2, STATE-1] an atomic target's binding names the state its
/// statement holds, a place like any other: two reads with no write between
/// them are one value, and a read after a write that one arm of a branch
/// makes is no longer that value.
#[test]
fn an_atomic_targets_reads_follow_the_writes_of_the_state_it_holds() {
    let items = "fn probe(cell: Shared<Counter>, x: u8, flag: Bool) -> result: u8 pure waits {\n  let a = 0_u8;\n  let b = 0_u8;\n  let c = 0_u8;\n  atomic t = &cell {\n    set a = t^.count;\n    set b = t^.count;\n    if flag {\n      set t^.count = x;\n    }\n    set c = t^.count;\n  }\n  return c;\n}\n";
    held_reads(items, "probe", |state, reads| {
        let [first, second, after] = reads.as_slice() else {
            panic!("three reads: {reads:?}");
        };
        assert_eq!(first, second);
        assert_ne!(first, after);
        let Node::Select { arms, .. } = state.node(*after) else {
            panic!("the branch's value: {:?}", state.node(*after));
        };
        assert!(arms.contains(first), "{arms:?}");
    });
}

/// [SHARE-2, STATE-1] two entry targets on two handles may be one entry, the
/// handles one map and the keys one key: a write of one entry leaves the
/// other a new value.
#[test]
fn a_write_of_one_held_entry_renews_another() {
    let read = |into: &str| {
        format!(
            "    match s^[l] {{\n      Some(value: v) => {{\n        set {into} = v^;\n      }}\n      None() => {{\n      }}\n    }}\n"
        )
    };
    let items = format!(
        "fn probe(store: Shared<ConcurrentHashMap<u8>>, k: &[u8], l: &[u8]) -> result: u8 reads(k), reads(l) waits {{\n  let a = 0_u8;\n  let b = 0_u8;\n  atomic s = &store {{\n{}    set s^[k] = Some<u8>(value: 9_u8);\n{}  }}\n  return b;\n}}\n",
        read("a"),
        read("b"),
    );
    held_reads(&items, "probe", |_, reads| {
        let half = reads.len() / 2;
        assert!(
            half > 0 && reads.len() % 2 == 0,
            "the same reads twice: {reads:?}"
        );
        for (before, after) in reads[..half].iter().zip(&reads[half..]) {
            assert_ne!(before, after);
        }
    });
}

// Adversarial tests: each checks a value of the table against what the
// operation or rule it cites makes the program hold, by evaluating the
// table's conditional values under concrete subscripts.

/// The integer an index value of a test is where the test's subscripts are
/// `env`: a subscript, a constant or a sum of them.
fn evaluate(state: &State<'_>, value: ValueId, env: &[(ValueId, i128)]) -> i128 {
    if let Some((_, number)) = env.iter().find(|(known, _)| *known == value) {
        return *number;
    }
    match state.node(value) {
        Node::Sum { terms, constant } => {
            terms
                .iter()
                .map(|(value, coefficient)| {
                    evaluate(state, *value, env) * coefficient.small().expect("a small coefficient")
                })
                .sum::<i128>()
                + constant.small().expect("a small constant")
        }
        _ if state.integer(value).is_some() => state
            .integer(value)
            .and_then(|integer| integer.small())
            .expect("a small constant"),
        other => panic!("value {value:?} is no subscript of the test: {other:?}"),
    }
}

/// Whether `condition` holds where the subscripts are `env`.
fn holds(state: &State<'_>, condition: &Condition, env: &[(ValueId, i128)]) -> bool {
    match condition {
        Condition::Equal(left, right) => {
            evaluate(state, *left, env) == evaluate(state, *right, env)
        }
        Condition::Less(left, right) => evaluate(state, *left, env) < evaluate(state, *right, env),
        Condition::AtOrPast { index, length } => {
            evaluate(state, *index, env) >= evaluate(state, *length, env)
        }
        other => panic!("the test's rows state no {other:?}"),
    }
}

/// The value `value` is where the subscripts are `env`: each conditional
/// value decided.
fn under(state: &State<'_>, mut value: ValueId, env: &[(ValueId, i128)]) -> ValueId {
    while let Node::Cond {
        conditions,
        then,
        otherwise,
    } = state.node(value)
    {
        value = if conditions
            .iter()
            .all(|condition| holds(state, condition, env))
        {
            *then
        } else {
            *otherwise
        };
    }
    value
}

/// The slot whose entry value `value` is, of the run `root` names at entry
/// below `prefix`, where the subscripts are `env`; `None` for any other
/// value.
fn entry_slot(
    state: &State<'_>,
    value: ValueId,
    root: IrRootId,
    prefix: &[Step],
    env: &[(ValueId, i128)],
) -> Option<i128> {
    match state.node(value) {
        Node::Entry { root: at, path } if *at == root => match path.split_last() {
            Some((Step::Index(index), above)) if above == prefix => {
                Some(evaluate(state, *index, env))
            }
            _ => None,
        },
        _ => None,
    }
}

/// [OP-10, STATE-3] `split_off` at `p` moves the elements from `p` on to its
/// destination: its source keeps each element below `p`, though its row
/// writes every filled slot, and a slot at or past `p` holds a value of its
/// own, since the row moved the old one away. The length is renewed and the
/// capacity kept. A destination in the same root keeps the elements it held,
/// and each slot from its old length on takes the source's element that many
/// slots past `p`.
#[test]
fn split_off_keeps_only_the_elements_below_its_index() {
    let items = "struct Halves {\n  low: Slots<u64, 8>;\n  high: Slots<u64, 8>;\n}\n\nfn cut(pair: &Halves, p: u64, k: u64) -> result: u64 writes(pair) contract {\n  requires p <= pair^.low.len;\n  requires pair^.high.len == 0_u64;\n} {\n  split_off(source: &pair^.low, index: p, destination: &pair^.high);\n  return k;\n}\n";
    with_state_of(items, "cut", |kept, state| {
        let pair = root(&kept.form, storage(parameter(&kept.function, "pair")));
        let [p, k] = ["p", "k"].map(|name| parameter_value(kept, state, name));
        let (call, exit) = (call_point(&kept.form), return_point(&kept.form));
        let [low, high] = [0, 1].map(Step::Field);
        let mut at = |point: Point, window: Step, step: Step| {
            state
                .value_at(point, pair, &[window, step])
                .expect("a value")
                .expect("pair holds a value")
        };
        let slot = at(exit, low, Step::Index(k));
        let split = at(exit, low, Step::Index(p));
        let received = at(exit, high, Step::Index(k));
        let filled = at(call, high, Step::Measure(CheckedMeasure::Length));
        let measures = [
            (low, CheckedMeasure::Length, false),
            (low, CheckedMeasure::Capacity, true),
            (high, CheckedMeasure::Length, false),
            (high, CheckedMeasure::Capacity, true),
        ]
        .map(|(window, measure, unchanged)| {
            let step = Step::Measure(measure);
            (
                window,
                measure,
                unchanged,
                at(call, window, step),
                at(exit, window, step),
            )
        });
        for (window, measure, unchanged, before, after) in measures {
            assert_eq!(
                before == after,
                unchanged,
                "{window:?} {measure:?}: {:?}",
                state.node(after)
            );
        }
        for index in 0..4_i128 {
            for position in 0..4_i128 {
                let env = [(p, index), (k, position)];
                let value = under(state, slot, &env);
                assert_eq!(
                    entry_slot(state, value, pair, &[low], &env),
                    (position < index).then_some(position),
                    "p = {index}, k = {position}: low[k] is {:?}, from {:?}",
                    state.node(value),
                    state.node(slot)
                );
                for length in 0..3_i128 {
                    let env = [(p, index), (k, position), (filled, length)];
                    let value = under(state, received, &env);
                    let (window, slot) = if position < length {
                        (high, position)
                    } else {
                        (low, position - length + index)
                    };
                    assert_eq!(
                        entry_slot(state, value, pair, &[window], &env),
                        Some(slot),
                        "{length} filled, p = {index}, k = {position}: high[k] is {:?}, from {:?}",
                        state.node(value),
                        state.node(received)
                    );
                }
            }
            let env = [(p, index)];
            let value = under(state, split, &env);
            assert_eq!(
                entry_slot(state, value, pair, &[low], &env),
                None,
                "low[p]: {:?}",
                state.node(split)
            );
        }
        assert_eq!(state.validate(), Ok(()));
    });
}

/// The value `value` is where each join of `arms` was reached by its arm and
/// the subscripts are `env`.
fn decided(
    state: &State<'_>,
    mut value: ValueId,
    arms: &[(IrBlockId, usize)],
    env: &[(ValueId, i128)],
) -> ValueId {
    loop {
        let at = at_arms(state, value, arms);
        let Node::Cond {
            conditions,
            then,
            otherwise,
        } = state.node(at)
        else {
            return at;
        };
        value = if conditions
            .iter()
            .all(|condition| holds(state, condition, env))
        {
            *then
        } else {
            *otherwise
        };
    }
}

/// The subscripts of the place below `root` whose entry value `value` is;
/// `None` for a value the call made.
fn entry_subscripts(
    state: &State<'_>,
    value: ValueId,
    root: IrRootId,
    env: &[(ValueId, i128)],
) -> Option<Vec<i128>> {
    let Node::Entry { root: at, path } = state.node(value) else {
        return None;
    };
    (*at == root).then(|| {
        path.iter()
            .filter_map(|step| match step {
                Step::Index(index) => Some(evaluate(state, *index, env)),
                _ => None,
            })
            .collect()
    })
}

/// The point after the function's first call.
fn after_call(form: &IrFunction) -> Point {
    let call = call_point(form);
    Point {
        block: call.block,
        index: call.index + 1,
    }
}

/// [REF-1, OP-10, STATE-3] `split_off` whose source is a reference two arms
/// bound: under each arm the window it names keeps its elements below `p`
/// alone, and the window it does not name keeps every element.
#[test]
fn split_off_through_a_joined_reference_cuts_only_the_window_it_names() {
    let items = "struct Trio {\n  low: Slots<u64, 8>;\n  high: Slots<u64, 8>;\n  spare: Slots<u64, 8>;\n}\n\nfn cut(trio: &Trio, flag: Bool, p: u64, k: u64) -> result: u64 writes(trio) {\n  let source = if flag {\n    give &trio^.low;\n  } else {\n    give &trio^.high;\n  }\n  if p <= source^.len {\n    let rest = source^.len - p;\n    let room = trio^.spare.cap - trio^.spare.len;\n    if rest <= room {\n      split_off(source: source, index: p, destination: &trio^.spare);\n    }\n  }\n  return k;\n}\n";
    with_state_of(items, "cut", |kept, state| {
        let trio = root(&kept.form, storage(parameter(&kept.function, "trio")));
        let [p, k] = ["p", "k"].map(|name| parameter_value(kept, state, name));
        let after = after_call(&kept.form);
        let slots = [0, 1].map(|field| {
            state
                .value_at(after, trio, &[Step::Field(field), Step::Index(k)])
                .expect("a value")
                .expect("trio holds a value")
        });
        let mut joins = Vec::new();
        for slot in slots {
            joins_of(state, slot, &mut joins);
        }
        let [join] = joins[..] else {
            panic!(
                "one join decides the source: {:?}",
                slots.map(|slot| state.node(slot).clone())
            );
        };
        let mut named = Vec::new();
        for arm in [0, 1] {
            let left = |field: usize, index: i128, position: i128| {
                let env = [(p, index), (k, position)];
                let value = decided(state, slots[field], &[(join, arm)], &env);
                entry_slot(
                    state,
                    value,
                    trio,
                    &[Step::Field(u32::try_from(field).expect("a field"))],
                    &env,
                )
            };
            let cut = [0, 1].map(|field| left(field, 1, 2).is_none());
            named.push(cut);
            for (field, cut) in cut.into_iter().enumerate() {
                for index in 0..4_i128 {
                    for position in 0..4_i128 {
                        let expected = (!cut || position < index).then_some(position);
                        assert_eq!(
                            left(field, index, position),
                            expected,
                            "arm {arm}, window {field}, p = {index}, k = {position}"
                        );
                    }
                }
            }
        }
        named.sort_unstable();
        assert_eq!(
            named,
            [[false, true], [true, false]],
            "each arm cuts the window it names"
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [OP-10, OWN-7, STATE-3] `split_off` of the window in row `i`: another row
/// `j` keeps its length and every element, and where `j` is `i` the row keeps
/// its elements below `p` alone and its length is renewed.
#[test]
fn split_off_of_one_row_leaves_every_other_row() {
    let items = "fn cut(rows: &Slots<Slots<u64, 8>, 4>, spare: &Slots<u64, 8>, i: u64, j: u64, p: u64, k: u64) -> result: u64 writes(rows), writes(spare) contract {\n  requires i < rows^.len;\n  requires p <= rows^[i].len;\n  requires spare^.len == 0_u64;\n} {\n  split_off(source: &rows^[i], index: p, destination: spare);\n  return k;\n}\n";
    with_state_of(items, "cut", |kept, state| {
        let rows = root(&kept.form, storage(parameter(&kept.function, "rows")));
        let [i, j, p, k] = ["i", "j", "p", "k"].map(|name| parameter_value(kept, state, name));
        let after = after_call(&kept.form);
        let [slot, length] = [Step::Index(k), Step::Measure(CheckedMeasure::Length)].map(|step| {
            state
                .value_at(after, rows, &[Step::Index(j), step])
                .expect("a value")
                .expect("rows holds a value")
        });
        for row in 0..3_i128 {
            for other in 0..3_i128 {
                for index in 0..3_i128 {
                    for position in 0..3_i128 {
                        let env = [(i, row), (j, other), (p, index), (k, position)];
                        let message =
                            format!("i = {row}, j = {other}, p = {index}, k = {position}");
                        assert_eq!(
                            entry_subscripts(state, under(state, slot, &env), rows, &env),
                            (row != other || position < index).then(|| vec![other, position]),
                            "{message}: rows^[j][k] from {:?}",
                            state.node(slot)
                        );
                        assert_eq!(
                            entry_subscripts(state, under(state, length, &env), rows, &env),
                            (row != other).then(|| vec![other]),
                            "{message}: rows^[j].len from {:?}",
                            state.node(length)
                        );
                    }
                }
            }
        }
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [OP-10, OWN-7, STATE-3] `split_off` whose source window lies in an element
/// of its destination: the row writes of the destination its free slots and
/// length alone. A filled element `j` of the destination keeps its own window,
/// element `i`'s keeps what is below `p`, and an element the call placed at or
/// past the old length is the one the source held that many slots past `p`.
#[test]
fn split_off_into_the_window_that_holds_its_source_keeps_each_filled_element() {
    let items = "struct Tree {\n  kids: Slots<Box<Tree>, 4>;\n}\n\nfn lift(top: &Tree, i: u64, j: u64, p: u64, k: u64) -> result: u64 writes(top) contract {\n  requires i < top^.kids.len;\n  requires p <= top^.kids[i].inner.kids.len;\n  requires top^.kids[i].inner.kids.len - p <= top^.kids.cap - top^.kids.len;\n} {\n  split_off(source: &top^.kids[i].inner.kids, index: p, destination: &top^.kids);\n  return k;\n}\n";
    with_state_of(items, "lift", |kept, state| {
        let top = root(&kept.form, storage(parameter(&kept.function, "top")));
        let [i, j, p, k] = ["i", "j", "p", "k"].map(|name| parameter_value(kept, state, name));
        let filled = state
            .value_at(
                call_point(&kept.form),
                top,
                &[Step::Field(0), Step::Measure(CheckedMeasure::Length)],
            )
            .expect("a value")
            .expect("top holds a value");
        let slot = state
            .value_at(
                after_call(&kept.form),
                top,
                &[
                    Step::Field(0),
                    Step::Index(j),
                    Step::Deref,
                    Step::Field(0),
                    Step::Index(k),
                ],
            )
            .expect("a value")
            .expect("top holds a value");
        for length in 1..4_i128 {
            for source in 0..length {
                for other in 0..4_i128 {
                    for index in 0..3_i128 {
                        for position in 0..3_i128 {
                            let env = [
                                (i, source),
                                (j, other),
                                (p, index),
                                (k, position),
                                (filled, length),
                            ];
                            assert_eq!(
                                entry_subscripts(state, under(state, slot, &env), top, &env),
                                if other >= length {
                                    Some(vec![source, index + other - length, position])
                                } else {
                                    (other != source || position < index)
                                        .then(|| vec![other, position])
                                },
                                "{length} filled, i = {source}, j = {other}, p = {index}, k = {position}, from {:?}",
                                state.node(slot)
                            );
                        }
                    }
                }
            }
        }
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [STATE-3, STATE-5, OP-17] a header takes what every step of the loop
/// changes: front rows beside an end row keep the ring's capacity, an exchange
/// of the whole cell beside a front row or a growth renews everything, and a
/// `split_off`, whose index stands for any offset at a header, renews its
/// source's elements and keeps both capacities.
#[test]
fn a_loop_header_takes_what_each_of_its_mixed_rows_changes() {
    let measures = [CheckedMeasure::Length, CheckedMeasure::Capacity];
    let front = "    if cell^.inner.len < cell^.inner.cap {\n      place_front(window: &cell^.inner, value: k);\n    }\n";
    let back = "    if cell^.inner.len < cell^.inner.cap {\n      place_back(window: &cell^.inner, value: k);\n    }\n";
    let take = "    if 0_u64 < cell^.inner.len {\n      let gone = take_front(window: &cell^.inner);\n    }\n";
    let exchange = "    swap(first: cell, second: other);\n";
    let grow = "    if cell^.inner.cap <= k {\n      grow(cell: cell, capacity: k);\n    }\n";
    let cut = "    if 0_u64 < cell^.inner.len {\n      let rest = cell^.inner.len - 1_u64;\n      let room = other^.inner.cap - other^.inner.len;\n      if rest <= room {\n        split_off(source: &cell^.inner, index: 1_u64, destination: &other^.inner);\n      }\n    }\n";
    for (window, body, effects, keeps_capacity) in [
        (
            "Ring",
            format!("{front}{take}{back}"),
            "writes(cell.inner)",
            true,
        ),
        (
            "Ring",
            format!("{front}{exchange}"),
            "writes(cell), writes(other)",
            false,
        ),
        (
            "Slots",
            format!("{grow}{exchange}"),
            "writes(cell), writes(other)",
            false,
        ),
        (
            "Slots",
            cut.to_owned(),
            "writes(cell.inner), writes(other.inner)",
            true,
        ),
    ] {
        let items = format!(
            "fn turn(cell: &Box<{window}<u64>>, other: &Box<{window}<u64>>, rounds: u64, k: u64) -> result: u64 {effects} {{\n  for (round in 0_u64..rounds) {{\n{body}  }}\n  return k;\n}}\n"
        );
        with_state_of(&items, "turn", |kept, state| {
            let k = parameter_value(kept, state, "k");
            let exit = return_point(&kept.form);
            for name in ["cell", "other"] {
                if name == "other" && !effects.contains("other") {
                    continue;
                }
                let base = root(&kept.form, storage(parameter(&kept.function, name)));
                let mut entered = |step: Step| {
                    let value = state
                        .value_at(exit, base, &[Step::Deref, step])
                        .expect("a value")
                        .expect("the cell holds a value");
                    matches!(state.node(value), Node::Entry { .. })
                };
                let [length, capacity] = measures.map(|measure| entered(Step::Measure(measure)));
                assert!(!length, "{name}'s length after `{body}`");
                assert_eq!(capacity, keeps_capacity, "{name}'s capacity after `{body}`");
                assert!(!entered(Step::Index(k)), "{name}'s element after `{body}`");
            }
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// [OWN-7, STATE-5] a front row on the ring in row `i` of a window: at the
/// header the subscript stands for any offset, so each row's length and
/// elements are renewed, while each row's capacity and the number of rows are
/// the entry's.
#[test]
fn a_loop_of_front_rows_on_one_row_keeps_each_rows_capacity() {
    let items = "fn turn(rows: &Slots<Box<Ring<u64>>, 4>, i: u64, j: u64, rounds: u64, k: u64) -> result: u64 writes(rows) contract {\n  requires i < rows^.len;\n} {\n  for (round in 0_u64..rounds) {\n    if rows^[i].inner.len < rows^[i].inner.cap {\n      place_front(window: &rows^[i].inner, value: k);\n    }\n  }\n  return k;\n}\n";
    with_state_of(items, "turn", |kept, state| {
        let rows = root(&kept.form, storage(parameter(&kept.function, "rows")));
        let [j, k] = ["j", "k"].map(|name| parameter_value(kept, state, name));
        let exit = return_point(&kept.form);
        let mut entered = |path: &[Step]| {
            let value = state
                .value_at(exit, rows, path)
                .expect("a value")
                .expect("rows holds a value");
            matches!(state.node(value), Node::Entry { .. })
        };
        let row = |step: Step| [Step::Index(j), Step::Deref, step];
        assert!(
            entered(&[Step::Measure(CheckedMeasure::Length)]),
            "the number of rows"
        );
        assert!(
            entered(&row(Step::Measure(CheckedMeasure::Capacity))),
            "row j's capacity"
        );
        assert!(
            !entered(&row(Step::Measure(CheckedMeasure::Length))),
            "row j's length"
        );
        assert!(
            !entered(&row(Step::Measure(CheckedMeasure::Head))),
            "row j's head"
        );
        assert!(!entered(&row(Step::Index(k))), "row j's element");
        assert_eq!(state.validate(), Ok(()));
    });
}

/// The point of the function's first call.
fn call_point(form: &IrFunction) -> Point {
    instructions(form)
        .into_iter()
        .find_map(|(point, instruction)| {
            matches!(instruction, IrAnalysisInstruction::Call { .. }).then_some(point)
        })
        .expect("a call")
}

/// [OP-11] `swap` of two slots of one window of a non-copy element type,
/// which [OP-11] admits whether or not they are one slot: afterwards slot `i` holds what slot `j` held,
/// slot `j` what slot `i` held, and every other slot its own; where `i == j`
/// nothing changes. Each slot read after the swap is decided for every
/// assignment of `i`, `j` and `k` over three slots.
#[test]
fn a_swap_of_two_slots_of_one_window_exchanges_them_wherever_they_meet() {
    let items = "fn exchange(row: &Slots<Box<u64>, 4>, i: u64, j: u64, k: u64) -> result: u64 writes(row) contract {\n  requires i < row^.len;\n  requires j < row^.len;\n} {\n  swap(first: &row^[i], second: &row^[j]);\n  return k;\n}\n";
    with_state_of(items, "exchange", |kept, state| {
        let form = &kept.form;
        let row = root(form, storage(parameter(&kept.function, "row")));
        let [i, j, k] = ["i", "j", "k"].map(|name| parameter_value(kept, state, name));
        let exit = return_point(form);
        let read = [i, j, k].map(|index| {
            state
                .value_at(exit, row, &[Step::Index(index)])
                .expect("a value")
                .expect("row holds a value")
        });
        for first in 0..3_i128 {
            for second in 0..3_i128 {
                for third in 0..3_i128 {
                    let env = [(i, first), (j, second), (k, third)];
                    for (position, slot) in [first, second, third].into_iter().enumerate() {
                        let expected = if slot == first {
                            second
                        } else if slot == second {
                            first
                        } else {
                            slot
                        };
                        let value = under(state, read[position], &env);
                        assert_eq!(
                            entry_slot(state, value, row, &[], &env),
                            Some(expected),
                            "i = {first}, j = {second}, k = {third}: slot {slot} after the swap is {:?}, from {:?}",
                            state.node(value),
                            state.node(read[position])
                        );
                    }
                }
            }
        }
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [OP-10] `insert_at` places its value at `index` and moves each element
/// at or after it one slot up; `remove_at` hands over the element at
/// `index` and moves each later one down. A slot `k` after each is decided
/// for every `index` and `k` over four slots, and the length is renewed
/// (each row's `ensures` changes it).
#[test]
fn insert_and_remove_move_each_later_element_by_one_slot() {
    let items = "fn inserted(row: &Slots<u64, 8>, p: u64, x: u64, k: u64) -> result: u64 writes(row) contract {\n  requires p <= row^.len;\n  requires row^.len < 8_u64;\n} {\n  insert_at(window: row, index: p, value: x);\n  return k;\n}\n\nfn removed(row: &Slots<u64, 8>, p: u64, k: u64) -> result: u64 writes(row) contract {\n  requires p < row^.len;\n} {\n  let gone = remove_at(window: row, index: p);\n  let sum = gone +wrap k;\n  return sum;\n}\n";
    let forms = forms_of(items, &["inserted", "removed"]);
    let length = [Step::Measure(CheckedMeasure::Length)];
    for name in ["inserted", "removed"] {
        let form = kept(&forms, name);
        let mut state = form.state().expect("the state forms");
        let state = &mut state;
        let row = root(&form.form, storage(parameter(&form.function, "row")));
        let p = parameter_value(form, state, "p");
        let k = parameter_value(form, state, "k");
        let exit = return_point(&form.form);
        let slot = state
            .value_at(exit, row, &[Step::Index(k)])
            .expect("a value")
            .expect("row holds a value");
        let gone = (name == "removed").then(|| bound(form, state, 0));
        let x = (name == "inserted").then(|| parameter_value(form, state, "x"));
        for index in 0..4_i128 {
            for at in 0..4_i128 {
                let env = [(p, index), (k, at)];
                let value = under(state, slot, &env);
                let message = format!(
                    "{name}: p = {index}, k = {at}: row^[k] is {:?}, from {:?}",
                    state.node(value),
                    state.node(slot)
                );
                match x {
                    Some(x) if at == index => assert_eq!(value, x, "{message}"),
                    Some(_) => {
                        let expected = if at < index { at } else { at - 1 };
                        assert_eq!(
                            entry_slot(state, value, row, &[], &env),
                            Some(expected),
                            "{message}"
                        );
                    }
                    None => {
                        let expected = if at < index { at } else { at + 1 };
                        assert_eq!(
                            entry_slot(state, value, row, &[], &env),
                            Some(expected),
                            "{message}"
                        );
                    }
                }
            }
            if let Some(gone) = gone {
                assert_eq!(
                    entry_slot(state, gone, row, &[], &[(p, index)]),
                    Some(index),
                    "remove_at hands over row^[p]: {:?}",
                    state.node(gone)
                );
            }
        }
        let after = state
            .value_at(exit, row, &length)
            .expect("a value")
            .expect("row holds a value");
        assert!(
            !matches!(state.node(after), Node::Entry { .. }),
            "{name}: row^.len after the call: {:?}",
            state.node(after)
        );
        assert_eq!(state.validate(), Ok(()), "{name}");
    }
}

/// [OP-13] `grow` moves a `Box`'s slots to new storage of the new capacity
/// and keeps its length and its elements: its `ensures` states the length
/// unchanged, and decision growth-keeps-filled-facts keeps the elements'
/// values. The capacity is renewed.
#[test]
fn growth_keeps_the_length_and_the_elements_and_renews_the_capacity() {
    let items = "fn widen(cell: &Box<Slots<u64>>, capacity: u64, k: u64) -> result: u64 writes(cell) contract {\n  requires capacity >= cell^.inner.cap;\n} {\n  grow(cell: cell, capacity: capacity);\n  return k;\n}\n";
    with_state_of(items, "widen", |kept, state| {
        let form = &kept.form;
        let cell = root(form, storage(parameter(&kept.function, "cell")));
        let k = parameter_value(kept, state, "k");
        let call = call_point(form);
        let exit = return_point(form);
        let mut at = |point: Point, path: &[Step]| {
            state
                .value_at(point, cell, path)
                .expect("a value")
                .expect("cell holds a value")
        };
        let length = [Step::Deref, Step::Measure(CheckedMeasure::Length)];
        let capacity = [Step::Deref, Step::Measure(CheckedMeasure::Capacity)];
        let element = [Step::Deref, Step::Index(k)];
        let (length_before, length_after) = (at(call, &length), at(exit, &length));
        let (capacity_before, capacity_after) = (at(call, &capacity), at(exit, &capacity));
        let (element_before, element_after) = (at(call, &element), at(exit, &element));
        assert_eq!(
            length_after,
            length_before,
            "cell^.inner.len: {:?}",
            state.node(length_after)
        );
        assert_eq!(
            element_after,
            element_before,
            "cell^.inner[k]: {:?}",
            state.node(element_after)
        );
        assert_ne!(
            capacity_after,
            capacity_before,
            "cell^.inner.cap: {:?}",
            state.node(capacity_after)
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// A loop whose iterations grow a cell keeps, at its header, the length and
/// the elements the cell had on entering it, as the row itself keeps them
/// (decision growth-keeps-filled-facts); another write of the same loop
/// still renews what it writes.
#[test]
fn a_loop_that_grows_a_cell_keeps_what_no_other_write_of_it_reaches() {
    let push = "    if cell^.inner.len < cell^.inner.cap {\n      place_back(window: &cell^.inner, value: k);\n    }\n";
    let store = "    if k < cell^.inner.len {\n      set cell^.inner[k] = 7_u64;\n    }\n";
    for (also, length_kept, element_kept) in
        [("", true, true), (push, false, false), (store, true, false)]
    {
        let items = format!(
            "fn widen(cell: &Box<Slots<u64>>, capacity: u64, rounds: u64, k: u64) -> result: u64 writes(cell) contract {{\n  requires capacity >= cell^.inner.cap;\n}} {{\n  for (\n    round in 0_u64..rounds,\n    invariant admitted: capacity >= cell^.inner.cap\n  ) {{\n    grow(cell: cell, capacity: capacity);\n{also}  }}\n  return k;\n}}\n"
        );
        with_state_of(&items, "widen", |kept, state| {
            let cell = root(&kept.form, storage(parameter(&kept.function, "cell")));
            let k = parameter_value(kept, state, "k");
            let exit = return_point(&kept.form);
            let mut entered = |step: Step| {
                let value = state
                    .value_at(exit, cell, &[Step::Deref, step])
                    .expect("a value")
                    .expect("cell holds a value");
                matches!(state.node(value), Node::Entry { .. })
            };
            assert_eq!(
                entered(Step::Measure(CheckedMeasure::Length)),
                length_kept,
                "the length after `{also}`"
            );
            assert_eq!(
                entered(Step::Index(k)),
                element_kept,
                "the element after `{also}`"
            );
            assert!(
                !entered(Step::Measure(CheckedMeasure::Capacity)),
                "the capacity after `{also}`"
            );
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// A loop that places or takes at a ring's front keeps, at its header, the
/// capacity the ring had on entering it: the rows' cells give the old one,
/// though their effect row writes the whole window [OP-17, STATE-5]. The
/// length, the head and every logical index are renewed.
#[test]
fn a_loop_of_front_rows_keeps_the_ring_capacity() {
    let place = "    if cell^.inner.len < cell^.inner.cap {\n      place_front(window: &cell^.inner, value: k);\n    }\n";
    let take = "    if cell^.inner.len > 0_u64 {\n      let gone = take_front(window: &cell^.inner);\n    }\n";
    for body in [place, take] {
        let items = format!(
            "fn turn(cell: &Box<Ring<u64>>, rounds: u64, k: u64) -> result: u64 writes(cell.inner) {{\n  for (round in 0_u64..rounds) {{\n{body}  }}\n  return k;\n}}\n"
        );
        with_state_of(&items, "turn", |kept, state| {
            let cell = root(&kept.form, storage(parameter(&kept.function, "cell")));
            let k = parameter_value(kept, state, "k");
            let exit = return_point(&kept.form);
            let mut entered = |step: Step| {
                let value = state
                    .value_at(exit, cell, &[Step::Deref, step])
                    .expect("a value")
                    .expect("cell holds a value");
                matches!(state.node(value), Node::Entry { .. })
            };
            assert!(
                !entered(Step::Measure(CheckedMeasure::Length)),
                "the length after `{body}`"
            );
            assert!(
                !entered(Step::Measure(CheckedMeasure::Head)),
                "the head after `{body}`"
            );
            assert!(!entered(Step::Index(k)), "the element after `{body}`");
            assert!(
                entered(Step::Measure(CheckedMeasure::Capacity)),
                "the capacity after `{body}`"
            );
        });
    }
}

/// [REF-1, STATE-3, STATE-5, OP-17] in a nested loop, a row whose window is a
/// reference two arms bound changes, of each window it may name, only what the
/// row's cells do not give unchanged: at the outer header both rings keep their
/// capacity under a front row, and both cells their length and elements under
/// a growth, while the other places of both are renewed.
#[test]
fn a_nested_loop_through_a_joined_reference_renews_only_what_its_row_changes() {
    let front = "if cell^.inner.len < cell^.inner.cap {\n        place_front(window: &cell^.inner, value: k);\n      }";
    let growth = "if cell^.inner.cap <= k {\n        grow(cell: cell, capacity: k);\n      }";
    for (window, step, grows) in [("Ring", front, false), ("Slots", growth, true)] {
        let items = format!(
            "struct Pair {{\n  left: Box<{window}<u64>>;\n  right: Box<{window}<u64>>;\n}}\n\nfn turn(pair: &Pair, flag: Bool, rounds: u64, k: u64) -> result: u64 writes(pair) {{\n  for (round in 0_u64..rounds) {{\n    for (again in 0_u64..rounds) {{\n      let cell = if flag {{\n        give &pair^.left;\n      }} else {{\n        give &pair^.right;\n      }}\n      {step}\n    }}\n  }}\n  return k;\n}}\n"
        );
        with_state_of(&items, "turn", |kept, state| {
            let pair = root(&kept.form, storage(parameter(&kept.function, "pair")));
            let k = parameter_value(kept, state, "k");
            let exit = return_point(&kept.form);
            for field in [0, 1] {
                for (step, unchanged) in [
                    (Step::Measure(CheckedMeasure::Capacity), !grows),
                    (Step::Measure(CheckedMeasure::Length), grows),
                    (Step::Index(k), grows),
                ] {
                    let value = state
                        .value_at(exit, pair, &[Step::Field(field), Step::Deref, step])
                        .expect("a value")
                        .expect("pair holds a value");
                    let entered = matches!(state.node(value), Node::Entry { .. });
                    assert_eq!(
                        entered,
                        unchanged,
                        "{window} {field}, {step:?}: {:?}",
                        state.node(value)
                    );
                }
            }
            assert_eq!(state.validate(), Ok(()));
        });
    }
}

/// [REF-1, STATE-1] a reference the loop rebinds names, at its write in the
/// body, what it named on entry or what the previous iteration rebound it
/// to: after the loop, both targets' written field may have changed, and
/// the field no write reaches keeps its value.
#[test]
fn a_write_through_a_reference_a_loop_rebinds_renews_every_target() {
    let items = "fn cursor(y: u8, limit: u64) -> result: u8 pure {\n  let s = Counter(count: 1_u8, other: 2_u8);\n  let t = Counter(count: 1_u8, other: 2_u8);\n  let s0 = s.count;\n  let t0 = t.count;\n  let before = s.other;\n  let r = &s;\n  let n = 0_u64;\n  loop @walk {\n    if n == limit {\n      break @walk;\n    }\n    set r^.count = y;\n    set r = &t;\n    set n = n +wrap 1_u64;\n  }\n  let s_count = s.count;\n  let t_count = t.count;\n  let s_other = s.other;\n  return s_count;\n}\n";
    with_state_of(items, "cursor", |kept, state| {
        let s0 = bound(kept, state, 2);
        let t0 = bound(kept, state, 3);
        let before = bound(kept, state, 4);
        let s_count = bound(kept, state, 8);
        let t_count = bound(kept, state, 9);
        let s_other = bound(kept, state, 10);
        assert_ne!(
            s_count,
            s0,
            "s.count after the loop: {:?}",
            state.node(s_count)
        );
        assert_ne!(
            t_count,
            t0,
            "t.count after the loop: {:?}",
            state.node(t_count)
        );
        assert_eq!(
            s_other,
            before,
            "s.other after the loop: {:?}",
            state.node(s_other)
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [EFF-5, STATE-3] a call through a reference two arms bound writes its
/// row's paths at the place the arm taken names, so neither place's written
/// path keeps its value on every arm, and their other paths keep theirs.
#[test]
fn a_call_through_a_joined_reference_renews_its_row_at_each_target() {
    let items = "fn touch(value: &Outer) -> result: unit writes(value.a) {\n  set value^.a = Inner(x: 7_u64);\n  return unit;\n}\n\nfn joined_call(flag: Bool, start: u64) -> result: u64 pure {\n  let i1 = Inner(x: 1_u64);\n  let s = Outer(a: i1, b: start);\n  let i2 = Inner(x: 1_u64);\n  let t = Outer(a: i2, b: start);\n  let s_a = s.a.x;\n  let t_a = t.a.x;\n  let r = if flag {\n    give &s;\n  } else {\n    give &t;\n  }\n  touch(value: r);\n  let s_after = s.a.x;\n  let t_after = t.a.x;\n  let s_b = s.b;\n  let t_b = t.b;\n  return s_b;\n}\n";
    with_state_of(items, "joined_call", |kept, state| {
        let s_a = bound(kept, state, 4);
        let t_a = bound(kept, state, 5);
        let s_after = bound(kept, state, 8);
        let t_after = bound(kept, state, 9);
        let s_b = bound(kept, state, 10);
        let t_b = bound(kept, state, 11);
        let start = parameter_value(kept, state, "start");
        assert_ne!(
            s_after,
            s_a,
            "s.a.x after the call: {:?}",
            state.node(s_after)
        );
        assert_ne!(
            t_after,
            t_a,
            "t.a.x after the call: {:?}",
            state.node(t_after)
        );
        assert_eq!(s_b, start, "s.b: {:?}", state.node(s_b));
        assert_eq!(t_b, start, "t.b: {:?}", state.node(t_b));
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [OP-10, EFF-5] a window row through a reference two arms bound: each
/// window's length may have grown, so neither keeps its old length on every
/// arm.
#[test]
fn a_window_row_through_a_joined_reference_renews_each_windows_length() {
    let items = "fn bump(row: &Slots<u64, 4>) -> result: unit writes(row.len), writes(row.next) contract {\n  ensures row^.cap == entry(row)^.cap;\n} {\n  if row^.len < 4_u64 {\n    place_back(window: row, value: 1_u64);\n  }\n  return unit;\n}\n\nfn joined_push(flag: Bool) -> result: u64 pure {\n  let v = slots_new::<u64, 4>();\n  let w = slots_new::<u64, 4>();\n  let v_len = v.len;\n  let w_len = w.len;\n  let r = if flag {\n    give &v;\n  } else {\n    give &w;\n  }\n  bump(row: r);\n  let v_after = v.len;\n  let w_after = w.len;\n  let total = v_after +wrap w_after;\n  return total;\n}\n";
    with_state_of(items, "joined_push", |kept, state| {
        let v_len = bound(kept, state, 2);
        let w_len = bound(kept, state, 3);
        let v_after = bound(kept, state, 6);
        let w_after = bound(kept, state, 7);
        assert_ne!(
            v_after,
            v_len,
            "v.len after the call: {:?}",
            state.node(v_after)
        );
        assert_ne!(
            w_after,
            w_len,
            "w.len after the call: {:?}",
            state.node(w_after)
        );
        assert_eq!(state.validate(), Ok(()));
    });
}

/// [REF-1] a reference formed through another names the storage the first
/// names, below it: a write through it is the value a read of that storage
/// sees, and a sibling path keeps its value.
#[test]
fn a_write_through_a_reference_formed_through_another_reaches_its_storage() {
    let items = "fn nested(y: u64, z: u64) -> result: u64 pure {\n  let i1 = Inner(x: 1_u64);\n  let o = Outer(a: i1, b: z);\n  let r = &o.a;\n  let q = &r^.x;\n  set q^ = y;\n  let got = o.a.x;\n  let kept = o.b;\n  return got;\n}\n";
    with_state_of(items, "nested", |kept, state| {
        let got = bound(kept, state, 5);
        let kept_value = bound(kept, state, 6);
        let y = parameter_value(kept, state, "y");
        let z = parameter_value(kept, state, "z");
        assert_eq!(got, y, "o.a.x: {:?}", state.node(got));
        assert_eq!(kept_value, z, "o.b: {:?}", state.node(kept_value));
    });
}

/// [STATE-1] a write in an inner loop is a write of the outer loop: at every
/// loop header carrying `s`, and after both loops, the written field is not
/// its value before them, while the field no write reaches is.
#[test]
fn a_write_in_an_inner_loop_renews_the_field_at_the_outer_header() {
    let items = "fn nest(limit: u64, y: u8) -> result: u8 pure {\n  let s = Counter(count: 1_u8, other: 2_u8);\n  let s0 = s.count;\n  let other = s.other;\n  let n = 0_u64;\n  loop @outer {\n    if n == limit {\n      break @outer;\n    }\n    let m = 0_u64;\n    loop @inner {\n      if m == limit {\n        break @inner;\n      }\n      set s.count = y;\n      set m = m +wrap 1_u64;\n    }\n    set n = n +wrap 1_u64;\n  }\n  let after = s.count;\n  return after;\n}\n";
    with_state_of(items, "nest", |kept, state| {
        let form = &kept.form;
        let s = root(form, storage(let_binding(&kept.function, 0)));
        let s0 = bound(kept, state, 1);
        let other = bound(kept, state, 2);
        let after = bound(kept, state, 5);
        assert_ne!(
            after,
            s0,
            "s.count after the loops: {:?}",
            state.node(after)
        );
        let headers = form
            .blocks
            .iter()
            .enumerate()
            .filter(|(_, block)| {
                block.parameter_roles.iter().any(|role| {
                    role.of == IrParameterOf::Content(s)
                        && matches!(
                            form.analysis.regions[role.region.index()].kind,
                            IrRegionKind::Loop(_) | IrRegionKind::CountedLoop(_)
                        )
                })
            })
            .map(|(block, _)| block)
            .collect::<Vec<_>>();
        assert!(!headers.is_empty(), "a loop header carries s");
        for header in headers {
            let point = header_point(header);
            let count = state
                .value_at(point, s, &[Step::Field(0)])
                .expect("a value")
                .expect("s holds a value");
            let kept_other = state
                .value_at(point, s, &[Step::Field(1)])
                .expect("a value")
                .expect("s holds a value");
            assert_ne!(
                count,
                s0,
                "s.count at header {header}: {:?}",
                state.node(count)
            );
            assert_eq!(
                kept_other,
                other,
                "s.other at header {header}: {:?}",
                state.node(kept_other)
            );
        }
        assert_eq!(state.validate(), Ok(()));
    });
}

/// The classes of the reads of a place's `len` whose base is `base`, in
/// the order of the function's instructions.
fn length_reads(kept: &KeptForm, state: &mut State<'_>, base: IrRootId) -> Vec<ValueId> {
    instructions(&kept.form)
        .into_iter()
        .filter_map(|(_, instruction)| match instruction {
            IrAnalysisInstruction::Read { result, place, .. } => {
                let place = &kept.form.analysis.places[place.index()];
                (place.base == base
                    && place.steps.last() == Some(&IrStep::Measure(CheckedMeasure::Length)))
                .then_some(*result)
            }
            _ => None,
        })
        .map(|result| state.class(result).expect("a class"))
        .collect()
}

/// [REF-4, MSR-1] a run reference's `len` is a value of the reference, no
/// place: a call whose row writes a range parameter's elements leaves it,
/// and so does `place_back` on the paged storage a page reference selects,
/// while a direct read of that page's length reads the storage again.
#[test]
fn a_run_references_length_is_kept_across_a_write_of_its_storage() {
    let items = "fn touch(out: &[u8]) -> result: unit writes(out) contract {\n  requires 0_u64 < out^.len;\n} {\n  set out^[0_u64] = 7_u8;\n  return unit;\n}\n\nfn ranged(out: &[u8]) -> result: u64 writes(out) contract {\n  requires 0_u64 < out^.len;\n} {\n  let before = out^.len;\n  touch(out: out);\n  let after = out^.len;\n  return after;\n}\n\nfn paged(p: &Paged<u64>) -> result: u64 writes(p) contract {\n  requires 0_u64 < p^.pages.len;\n  requires p^.len < p^.cap;\n} {\n  let captured = &p^.pages[0_u64];\n  let before = captured^.len;\n  let direct = p^.pages[0_u64].len;\n  place_back(window: p, value: 0_u64);\n  let after = captured^.len;\n  if 0_u64 < p^.pages.len {\n    let renewed = p^.pages[0_u64].len;\n    return renewed;\n  }\n  return after;\n}\n";
    let forms = forms_of(items, &["ranged", "paged"]);
    let ranged = kept(&forms, "ranged");
    let mut state = ranged.state().expect("the state forms");
    let out = root(
        &ranged.form,
        IrRootKey::Holder(parameter(&ranged.function, "out")),
    );
    let lengths = length_reads(ranged, &mut state, out);
    assert_eq!(lengths.len(), 2, "out^.len is read twice");
    assert_eq!(
        lengths[0],
        lengths[1],
        "out^.len across touch: {:?}",
        state.node(lengths[1])
    );
    let paged = kept(&forms, "paged");
    let mut state = paged.state().expect("the state forms");
    let captured = root(
        &paged.form,
        IrRootKey::Holder(let_binding(&paged.function, 0)),
    );
    let p = root(
        &paged.form,
        IrRootKey::Holder(parameter(&paged.function, "p")),
    );
    let page = length_reads(paged, &mut state, captured);
    assert_eq!(page.len(), 2, "captured^.len is read twice");
    assert_eq!(
        page[0],
        page[1],
        "captured^.len across place_back: {:?}",
        state.node(page[1])
    );
    let direct = length_reads(paged, &mut state, p);
    assert_eq!(direct.len(), 2, "the two direct page lengths: {direct:?}");
    assert_ne!(
        direct[0],
        direct[1],
        "p^.pages[0_u64].len across place_back: {:?}",
        state.node(direct[1])
    );
}

/// [MSR-1, TYPE-12] a measure the type fixes is its constant below any
/// value, a call's result included, as it is below a root.
#[test]
fn a_fixed_measure_below_a_value_is_its_constant() {
    let items = "struct Holder {\n  slots: Slots<u8, 4>;\n}\n\nfn pass(h: Holder) -> result: Holder pure {\n  return move h;\n}\n\nfn probe(h: Holder) -> result: Holder pure {\n  let g = pass(h: move h);\n  return move g;\n}\n";
    with_state_of(items, "probe", |kept, state| {
        let result = instructions(&kept.form)
            .into_iter()
            .find_map(|(_, instruction)| match instruction {
                IrAnalysisInstruction::Call { result, .. } => Some(*result),
                _ => None,
            })
            .expect("the call of pass");
        let g = state.class(result).expect("a class");
        let capacity = state
            .sub(
                g,
                vec![Step::Field(0), Step::Measure(CheckedMeasure::Capacity)],
            )
            .expect("a value");
        assert_eq!(state.node(capacity), &Node::Constant(4), "g.slots.cap");
    });
}

/// [STATE-2, TYPE-12] a measure wherever it is read has beside it, at the same
/// version, the measure of the same value that bounds it: a window's length
/// and head the capacity, a page count the length. A runtime array's length
/// has none.
#[test]
fn a_measure_has_the_measure_that_bounds_it_beside_it() {
    let items = "fn filled(row: &Slots<u64, 4>, cells: &Box<Array<u64>>) -> r: u64 reads(row), reads(cells) {\n  let n = row^.len;\n  let m = cells^.inner.len;\n  return n;\n}\n";
    with_state_of(items, "filled", |kept, state| {
        let n = bound(kept, state, 0);
        let m = bound(kept, state, 1);
        let capacity = state.bound_beside(n).expect("a value");
        assert_eq!(
            capacity.map(|(measure, capacity)| (measure, state.node(capacity).clone())),
            Some((CheckedMeasure::Length, Node::Constant(4))),
            "row^.cap beside row^.len"
        );
        assert_eq!(
            state.bound_beside(m).expect("a value"),
            None,
            "cells^.inner.len"
        );
    });
    let items = "fn counted(ring: &Ring<u64>, paged: &Paged<u64>) -> r: u64 reads(ring), reads(paged) {\n  let head = ring^.head;\n  let cap = ring^.cap;\n  let pages = paged^.pages.len;\n  let len = paged^.len;\n  return head;\n}\n";
    with_state_of(items, "counted", |kept, state| {
        let [head, cap, pages, len] = [0, 1, 2, 3].map(|at| bound(kept, state, at));
        assert_eq!(
            state.bound_beside(head).expect("a value"),
            Some((CheckedMeasure::Head, cap)),
            "ring^.cap beside ring^.head"
        );
        assert_eq!(state.bound_beside(cap).expect("a value"), None, "ring^.cap");
        assert_eq!(
            state.bound_beside(pages).expect("a value"),
            Some((CheckedMeasure::Pages, len)),
            "paged^.len beside paged^.pages.len"
        );
        let capacity = state.bound_beside(len).expect("a value");
        assert!(
            matches!(capacity, Some((CheckedMeasure::Length, _))),
            "paged^.cap beside paged^.len: {capacity:?}"
        );
    });
}

/// How many parts the state of `chain` resolves for the value it returns,
/// `length` joins long.
fn parts_of_a_chain(length: usize, chain: impl Fn(usize) -> String) -> usize {
    let mut parts = 0;
    with_state_of(&chain(length), "chain", |kept, state| {
        let points = instructions(&kept.form)
            .into_iter()
            .filter_map(|(_, instruction)| match instruction {
                IrAnalysisInstruction::Read { result, .. } => Some(*result),
                _ => None,
            })
            .collect::<Vec<_>>();
        for value in points {
            state.class(value).expect("the read has a value");
        }
        parts = state.parts_resolved();
    });
    parts
}

/// Each joined value of a chain has the two before it as its inputs, so the
/// paths through the inputs follow the Fibonacci numbers; the parts resolved
/// for one read of the last grow with the joins [decision
/// `checking-work-never-grows-exponentially`].
#[test]
fn a_part_of_a_chain_of_joins_resolves_each_joined_value_once() {
    let chain = |length: usize| {
        let mut text = "fn chain(flag: Bool, a: Slot, b: Slot) -> result: u64 pure {\n  let r0 = a;\n  let r1 = b;\n".to_owned();
        for join in 2..=length {
            text.push_str(&format!(
                "  let r{join} = if flag {{\n    give r{};\n  }} else {{\n    give r{};\n  }}\n",
                join - 1,
                join - 2
            ));
        }
        text.push_str(&format!(
            "  match r{length} {{\n    Empty() => {{\n      return 0_u64;\n    }}\n    Full(value: got) => {{\n      return got;\n    }}\n  }}\n}}\n"
        ));
        text
    };
    let (short, long) = (parts_of_a_chain(12, chain), parts_of_a_chain(24, chain));
    assert!(
        short >= 12,
        "the chain's payload is read through its joins: {short}"
    );
    assert!(long <= 5 * short, "{short} parts at 12 joins, {long} at 24");
}

/// The same chain of reference variables, whose last one's length is read.
#[test]
fn a_measure_of_a_chain_of_joined_references_resolves_each_reference_once() {
    let chain = |length: usize| {
        let mut text =
            "fn chain(flag: Bool, a: &[u64], b: &[u64]) -> result: u64 reads(a), reads(b) {\n  let r0 = a;\n  let r1 = b;\n".to_owned();
        for join in 2..=length {
            text.push_str(&format!(
                "  let r{join} = r{};\n  if flag {{\n    set r{join} = r{};\n  }}\n",
                join - 2,
                join - 1
            ));
        }
        text.push_str(&format!(
            "  let length = r{length}^.len;\n  return length;\n}}\n"
        ));
        text
    };
    let (short, long) = (parts_of_a_chain(12, chain), parts_of_a_chain(24, chain));
    assert!(
        short >= 12,
        "the chain's length is read through its joins: {short}"
    );
    assert!(long <= 5 * short, "{short} parts at 12 joins, {long} at 24");
}

/// The same chain of reference variables, whose last one's referent is read:
/// the read's place is each place the reference may name.
#[test]
fn the_places_of_a_chain_of_joined_references_resolve_each_reference_once() {
    let chain = |length: usize| {
        let mut text =
            "fn chain(flag: Bool, a: &u64, b: &u64) -> result: u64 reads(a), reads(b) {\n  let r0 = a;\n  let r1 = b;\n".to_owned();
        for join in 2..=length {
            text.push_str(&format!(
                "  let r{join} = r{};\n  if flag {{\n    set r{join} = r{};\n  }}\n",
                join - 2,
                join - 1
            ));
        }
        text.push_str(&format!("  let read = r{length}^;\n  return read;\n}}\n"));
        text
    };
    let (short, long) = (parts_of_a_chain(12, chain), parts_of_a_chain(24, chain));
    assert!(
        short >= 12,
        "the places are read through the joins: {short}"
    );
    assert!(long <= 5 * short, "{short} parts at 12 joins, {long} at 24");
}
