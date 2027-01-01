//! [STATE-2, STATE-4, OP-17, DER-2] the lengths the storage rows leave as the
//! derivation reads them: their bounds, which hold where the call ran and
//! nowhere else, and the work of reading elements that calls move between two
//! windows again and again.

use std::fmt::Write as _;

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRootId, IrRootKey, IrTerminator};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::kernel::derive::instances::ATOMS;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis_with};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Sum, Written, compare};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{Point, State, Trial};
use crate::semantic::model::CheckedMeasure;

use super::invariants::walk;
use super::{block_id, checked};

/// The referent of the parameter `name`.
fn referent(kept: &KeptForm, name: &str) -> IrRootId {
    let parameter = kept
        .function
        .parameters
        .iter()
        .find(|parameter| parameter.name == name)
        .expect("the parameter");
    let key = IrRootKey::Storage(CheckedPlaceRoot::Binding(parameter.binding));
    let root = kept
        .form
        .analysis
        .roots
        .iter()
        .position(|root| root.key == key)
        .expect("its root");
    IrRootId(u32::try_from(root).expect("a root id"))
}

/// The value the place `path` below the referent of the parameter `name`
/// holds at `point`.
fn held(
    kept: &KeptForm,
    state: &mut State<'_>,
    point: Point,
    name: &str,
    path: &[Step],
) -> ValueId {
    state
        .value_at(point, referent(kept, name), path)
        .expect("a value")
        .expect("the root holds a value")
}

/// [STATE-2, DER-3] after a row that changes a length, the facts the call
/// gives, with no case and no guard before it, say what a read of that length
/// does: it is no less than 0 and at most the capacity.
#[test]
fn a_length_a_row_leaves_keeps_the_bounds_of_a_read() {
    for (contract, call, windows) in [
        (
            "x^.inner.len < x^.inner.cap",
            "place_back(window: &x^.inner, value: 5_u64)",
            &["x"][..],
        ),
        (
            "x^.inner.len > 0_u64",
            "let gone = take_back(window: &x^.inner)",
            &["x"],
        ),
        (
            "y^.inner.len <= x^.inner.cap - x^.inner.len",
            "append(destination: &x^.inner, source: &y^.inner)",
            &["x", "y"],
        ),
        (
            "capacity >= x^.inner.cap",
            "grow(cell: x, capacity: capacity)",
            &["x"],
        ),
    ] {
        let effects = if windows.len() == 2 {
            "writes(x), writes(y)"
        } else {
            "writes(x)"
        };
        let items = format!(
            "fn turn(x: &Box<Slots<u64>>, y: &Box<Slots<u64>>, capacity: u64) -> result: unit {effects} contract {{\n  requires {contract};\n}} {{\n  {call};\n  return unit;\n}}\n"
        );
        let (kept, _) = checked(&items, "turn");
        let mut state = kept.state().expect("the state forms");
        kept.judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        let before = kept
            .form
            .blocks
            .iter()
            .enumerate()
            .find_map(|(block, body)| {
                let index = body.instructions.iter().position(|instruction| {
                    matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
                    )
                })?;
                Some(Point {
                    block: block_id(block),
                    index,
                })
            })
            .expect("the call");
        let after = Point {
            index: before.index + 1,
            ..before
        };
        let known = state.facts(before).expect("the facts before the call");
        let given = state
            .facts(after)
            .expect("the facts after it")
            .into_iter()
            .filter(|fact| !known.contains(fact))
            .collect::<Vec<_>>();
        for window in windows {
            let [length, capacity] =
                [CheckedMeasure::Length, CheckedMeasure::Capacity].map(|measure| {
                    held(
                        &kept,
                        &mut state,
                        after,
                        window,
                        &[Step::Deref, Step::Measure(measure)],
                    )
                });
            for (what, goal) in [
                (
                    "0 <= len",
                    compare(
                        &Sum::constant(Num::ZERO),
                        Written::LessEqual,
                        &Sum::term(length),
                    ),
                ),
                (
                    "len <= cap",
                    compare(&Sum::term(length), Written::LessEqual, &Sum::term(capacity)),
                ),
            ] {
                let (decided, _) =
                    basis_with(&mut state, after, &given, Some(&goal)).expect("judged");
                assert!(
                    decided,
                    "{call}: {what} of {window}, {:?} after {given:?}",
                    state.node(length)
                );
            }
        }
    }
}

/// [STATE-4] the bounds of the length a branch's call leaves hold in that
/// branch: after the join nothing follows of the lengths before it, though
/// another invariant names the length the join leaves.
#[test]
fn the_bounds_of_a_length_one_branch_leaves_do_not_reach_past_its_join() {
    let append = "  let free = x^.cap - before;\n  if more <= free {\n    append(destination: x, source: y);\n  }\n";
    let take = "  if 1_u64 <= before {\n    let gone = take_back(window: x);\n  }\n";
    let mut said = Vec::new();
    for (body, inside, effects, leak) in [
        (
            append,
            "    append(destination: x, source: y);\n",
            "writes(x), writes(y)",
            "before + more <= 8_u64",
        ),
        (
            take,
            "    let gone = take_back(window: x);\n",
            "reads(y.len), writes(x)",
            "before >= 1_u64",
        ),
    ] {
        let body = body.replace(inside, &format!("{inside}    invariant within: {leak};\n"));
        let items = format!(
            "fn turn(x: &Slots<u64, 8>, y: &Slots<u64, 8>) -> result: unit {effects} {{\n  let before = x^.len;\n  let more = y^.len;\n{body}  let now = x^.len;\n  invariant told: now <= 8_u64;\n  invariant leak: {leak};\n  invariant both: now + before <= 16_u64;\n  return unit;\n}}\n"
        );
        let (kept, _) = checked(&items, "turn");
        let mut state = kept.state().expect("the state forms");
        let outcomes = walk(&kept, &mut state, Shortcuts::On).invariants;
        for (name, outcome) in &outcomes {
            let expected = if name == "leak" {
                matches!(outcome, Outcome::Open { .. })
            } else {
                *outcome == Outcome::Proved
            };
            if !expected {
                said.push(format!("{name} of {leak}: {outcome:?}"));
            }
        }
        assert_eq!(outcomes.len(), 4, "{outcomes:?}");
    }
    assert!(said.is_empty(), "{said:?}");
}

/// A call that moves the elements of `from` from slot `index` on to `to`.
fn cut(from: &str, to: &str, index: &str) -> String {
    format!("  split_off(source: {from}, index: {index}, destination: {to});\n")
}

/// The call that moves every element of `b` to `a`.
const JOIN: &str = "  append(destination: a, source: b);\n";

/// A function over the windows `a` and `b` of `element` whose body is
/// `rounds` rounds of `round`, whose calls' requirements nothing proves: the
/// values the calls leave do not depend on them.
fn rounds(element: &str, rounds: usize, round: impl Fn(usize) -> String) -> KeptForm {
    let mut more = String::new();
    let mut body = String::new();
    for at in 0..rounds {
        let _ = write!(more, ", p{at}: u64, q{at}: u64");
        body.push_str(&round(at));
    }
    let items = format!(
        "fn turn(a: &Slots<{element}, 100>, b: &Slots<{element}, 100>, kept: &Slots<u64, 4>, p: u64, k: u64, m: u64{more}) -> result: u64 reads(kept.len), writes(a), writes(b) {{\n  let seen = kept^.len;\n{body}  return k;\n}}\n"
    );
    checked(&items, "turn").0
}

/// The point before the last return, which follows every call.
fn end(kept: &KeptForm) -> Point {
    let block = kept
        .form
        .blocks
        .iter()
        .rposition(|block| matches!(block.terminator, IrTerminator::Return { .. }))
        .expect("a return");
    Point {
        block: block_id(block),
        index: kept.form.blocks[block].instructions.len(),
    }
}

/// How many values the state forms to read `path` below `name` at the end,
/// and whether that is over the ceiling.
fn work(kept: &KeptForm, state: &mut State<'_>, name: &str, path: &[Step]) -> (usize, bool) {
    let before = state.value_count();
    let value = held(kept, state, end(kept), name, path);
    assert_eq!(state.validate(), Ok(()));
    (
        state.value_count() - before,
        matches!(state.node(value), Node::OverCeiling(_)),
    )
}

/// The subscript the parameter `name` is.
fn subscript(kept: &KeptForm, state: &mut State<'_>, name: &str) -> Step {
    Step::Index(held(kept, state, end(kept), name, &[]))
}

/// [DER-2] an element read after rounds of splitting a window off and
/// appending it again at one index is formed with work that grows with the
/// rounds, since a round leaves the window the length it had, and so names
/// one element for all of them.
#[test]
fn rounds_that_split_and_append_are_read_with_work_that_grows_with_them() {
    let round = |_: usize| format!("{}{JOIN}", cut("a", "b", "p"));
    let works = [6, 12, 24].map(|count| {
        let kept = rounds("u64", count, round);
        let mut state = kept.state().expect("the state forms");
        let k = subscript(&kept, &mut state, "k");
        let (work, over) = work(&kept, &mut state, "a", &[k]);
        assert!(!over, "{count} rounds");
        work
    });
    eprintln!("6, 12 and 24 rounds: {works:?}");
    assert!(
        works.windows(2).all(|pair| 2 * pair[1] <= 5 * pair[0]),
        "{works:?}"
    );
}

/// [OP-17, STATE-3] what was known of an element no round moves is proved
/// after 24 rounds, and what was known of one they move and bring back.
#[test]
fn a_fact_of_an_element_holds_after_rounds_that_split_and_append() {
    let round = "  split_off(source: a, index: 1_u64, destination: b);\n  append(destination: a, source: b);\n";
    let items = format!(
        "fn turn(a: &Slots<Slots<u64, 4>, 8>, b: &Slots<Slots<u64, 4>, 8>) -> result: unit writes(a), writes(b) contract {{\n  requires a^.len == 3_u64;\n  requires b^.len == 0_u64;\n  requires a^[0_u64].len == 2_u64;\n  requires a^[2_u64].len == 1_u64;\n}} {{\n{}  invariant stays: a^[0_u64].len == 2_u64;\n  invariant returns: a^[2_u64].len == 1_u64;\n  invariant total: a^.len == 3_u64;\n  return unit;\n}}\n",
        round.repeat(24)
    );
    let (kept, _) = checked(&items, "turn");
    let mut state = kept.state().expect("the state forms");
    let outcomes = walk(&kept, &mut state, Shortcuts::On).invariants;
    assert_eq!(outcomes.len(), 3, "{outcomes:?}");
    assert!(
        outcomes
            .iter()
            .all(|(_, outcome)| *outcome == Outcome::Proved),
        "{outcomes:?}"
    );
}

/// Rounds that split each window off to the other, each at an index of its
/// own.
fn across(at: usize) -> String {
    format!(
        "{}{}",
        cut("a", "b", &format!("p{at}")),
        cut("b", "a", &format!("q{at}"))
    )
}

/// [DER-2] an element that two windows pass to and fro at indexes that differ
/// each time has another possible source for each pass: its read stops at the
/// ceiling, with work that no longer grows faster than the rounds, whichever
/// of two elements is read first.
#[test]
fn elements_passed_to_and_fro_at_different_indexes_stop_at_the_ceiling() {
    let ceiling = 32;
    let works = [6, 12].map(|count| {
        let kept = rounds("u64", count, across);
        let read = |names: [&str; 2]| {
            let mut state = kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let mut found = names.map(|name| {
                let at = subscript(&kept, &mut state, name);
                (name.to_owned(), work(&kept, &mut state, "a", &[at]))
            });
            let total = found.iter().map(|(_, (work, _))| work).sum::<usize>();
            found.sort();
            (total, found.map(|(name, (_, over))| (name, over)))
        };
        let (work, forward) = read(["k", "m"]);
        let (_, backward) = read(["m", "k"]);
        assert_eq!(forward, backward, "{count} rounds");
        assert!(
            forward.iter().all(|(_, over)| *over),
            "{count} rounds: {forward:?}"
        );
        work
    });
    eprintln!("6 and 12 rounds under a ceiling of {ceiling}: {works:?}");
    assert!(2 * works[1] <= 5 * works[0], "{works:?}");

    let small = rounds("u64", 1, across);
    let mut state = small
        .state()
        .expect("the state forms")
        .tried(ATOMS, Trial::default());
    let k = subscript(&small, &mut state, "k");
    assert!(
        !work(&small, &mut state, "a", &[k]).1,
        "one round is within the ceiling"
    );
}

/// [STATE-3, DER-2] a window no call writes keeps its elements and its length
/// after more calls than the ceiling, and so does the capacity of the ones
/// they do write.
#[test]
fn what_no_moving_call_writes_is_read_after_more_of_them_than_the_ceiling() {
    let kept = rounds("u64", 8, across);
    let mut state = kept
        .state()
        .expect("the state forms")
        .tried(2, Trial::default());
    let k = subscript(&kept, &mut state, "k");
    for (name, path) in [
        ("kept", vec![k]),
        ("kept", vec![Step::Measure(CheckedMeasure::Length)]),
        ("a", vec![Step::Measure(CheckedMeasure::Capacity)]),
    ] {
        let before = state
            .entry_value(referent(&kept, name), &path)
            .expect("a value")
            .expect("the root holds a value");
        let after = held(&kept, &mut state, end(&kept), name, &path);
        assert_eq!(before, after, "{name} at {path:?}: {:?}", state.node(after));
    }
}

/// [DER-2] an element's own element is read after the calls that move it with
/// the values its window's is: a level of nesting adds a step to each path and
/// no case.
#[test]
fn a_level_of_nesting_adds_no_case_to_a_moved_element() {
    let round = |at: usize| format!("{}{JOIN}", cut("a", "b", &format!("p{at}")));
    let works = [
        ("u64", 0),
        ("Array<u64, 4>", 1),
        ("Array<Array<u64, 4>, 4>", 2),
    ]
    .map(|(element, below)| {
        let kept = rounds(element, 4, round);
        let mut state = kept.state().expect("the state forms");
        let k = subscript(&kept, &mut state, "k");
        let m = subscript(&kept, &mut state, "m");
        let path = [vec![k], vec![m; below]].concat();
        let (work, over) = work(&kept, &mut state, "a", &path);
        assert!(!over, "{element}");
        work
    });
    eprintln!("an element, one of its elements and one of theirs: {works:?}");
    assert!(
        works[1] <= works[0] + works[0] / 4 && works[2] <= works[1] + works[1] / 4,
        "{works:?}"
    );
}
