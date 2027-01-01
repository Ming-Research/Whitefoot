//! What the obligations at one point share [DER-1]: the state's facts are
//! taken from it once, and it is asked once whether it is contradictory, so
//! a point's obligations cost what its facts and they do, not the product.

use std::cell::Cell;
use std::fmt::Write as _;

use super::combinations::{judged, with_values, within};
use super::*;
use crate::semantic::kernel::derive::contradictory;

/// [DER-1] obligations judged one after another at one point share its
/// facts: twice the obligations over twice the facts take twice the facts
/// from the state, and the state is asked once whether it is contradictory.
/// A fact added there is read by the next obligation.
#[test]
fn obligations_at_one_point_share_its_facts() {
    let taken = [16, 32, 64].map(|count: i128| {
        let found = Cell::new(0);
        with_values(|state, point, x, y| {
            for at in 0..count {
                state.add(
                    point,
                    Fact::Relation(compare(
                        &difference(x, y),
                        Written::NotEqual,
                        &constant(at + 3),
                    )),
                );
            }
            let before = (state.judged.taken, state.judged.asked);
            for at in 0..count {
                let goal = compare(&difference(x, y), Written::NotEqual, &constant(at + 3));
                assert_eq!(judged(state, point, &[], &goal).outcome, Outcome::Proved);
                assert!(!contradictory(state, point).expect("asked").0);
            }
            found.set(state.judged.taken - before.0);
            assert_eq!(state.judged.asked - before.1, 1, "one state is asked once");
            state.add(point, Fact::Relation(within(x, 5)));
            assert_eq!(
                judged(state, point, &[], &within(x, 5)).outcome,
                Outcome::Proved,
                "a later fact is read"
            );
            state.add(point, Fact::Relation(Relation::Not(Box::new(within(x, 5)))));
            assert!(
                contradictory(state, point).expect("asked").0,
                "a later contradiction is found"
            );
        });
        found.get()
    });
    assert!(
        taken.windows(2).all(|pair| 2 * pair[1] <= 5 * pair[0]),
        "facts taken: {taken:?}"
    );
}

/// A type whose value carries `2^depth` invariants, each part the two of a
/// pair one level down, and a call that owes them all.
fn carrying(depth: usize) -> String {
    let mut items = "struct Part0 {\n  low: u64;\n  high: u64;\n  invariant ordered(part): part.low <= part.high;\n}\n".to_owned();
    for level in 1..=depth {
        let below = level - 1;
        write!(
            items,
            "\nstruct Part{level} {{\n  left: Part{below};\n  right: Part{below};\n}}\n"
        )
        .expect("written");
    }
    write!(
        items,
        "\nfn take(part: &Part{depth}) -> result: unit pure {{\n  return unit;\n}}\n\nfn probe(part: &Part{depth}) -> result: unit pure {{\n  take(part: part);\n  return unit;\n}}\n"
    )
    .expect("written");
    items
}

/// [DER-1, INV-2] a call that owes 2^n carried invariants takes the state's
/// facts and forms problems in the number of the invariants, twice for
/// twice as many.
#[test]
fn a_call_that_owes_carried_invariants_takes_its_facts_once() {
    let counts = [4, 5, 6, 7].map(|depth| {
        let (kept, _) = checked(&carrying(depth), "probe");
        let mut state = kept.state().expect("the state forms");
        let (sources, _) = kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        assert!(
            sources.own_answers.len() >= 1 << depth,
            "{} goals at depth {depth}",
            sources.own_answers.len()
        );
        (state.judged.taken, state.judged.problems)
    });
    for (name, counts) in [
        ("facts", counts.map(|count| count.0)),
        ("problems", counts.map(|count| count.1)),
    ] {
        assert!(
            counts[0] >= 16,
            "{name} of at least the 16 invariants: {counts:?}"
        );
        assert!(
            counts.windows(2).all(|pair| 2 * pair[1] <= 5 * pair[0]),
            "{name}: {counts:?}"
        );
    }
}
