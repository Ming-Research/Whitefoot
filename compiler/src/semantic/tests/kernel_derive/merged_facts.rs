//! [STATE-4, DER-1, DER-2] a fact that reaches a point on several paths is one entry under a
//! condition the paths share. The reference is the specification's rule read path by path: the same
//! facts, one entry for each path, under the arms that path took alone.

use std::collections::HashSet;

use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge_with};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::reference::{Listed, by_paths};
use crate::semantic::kernel::state::facts::{Fact, FamilySum, Selected};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, Trial};

use super::executed_exits::{Program, Stream};
use super::invariants::walk;
use super::only_value;
use super::reads::Posed;

fn bounded(value: ValueId, written: Written, constant: i128) -> Relation<ValueId> {
    compare(
        &Sum::term(value),
        written,
        &Sum::constant(Num::from(constant)),
    )
}

/// A fact of each kind the sources publish that has a form of its own in a
/// problem, about the parameters `a`.
fn fact(random: &mut Stream, a: [ValueId; 2]) -> Fact {
    let one = random.below(2);
    let (value, other) = (a[one], a[1 - one]);
    let constant = random.below(3) as i128;
    match random.below(6) {
        0 => Fact::Relation(bounded(value, Written::LessEqual, constant)),
        1 => Fact::Relation(compare(
            &Sum::term(value),
            Written::LessEqual,
            &Sum::term(other),
        )),
        2 => Fact::Bound {
            relation: bounded(value, Written::GreaterEqual, constant),
        },
        3 => Fact::Selection {
            value,
            selected: Selected::Other(vec![constant]),
        },
        4 => Fact::When {
            guard: Box::new(Fact::Relation(bounded(value, Written::LessEqual, constant))),
            fact: Box::new(Fact::Relation(bounded(other, Written::LessEqual, constant))),
        },
        // For each j, `other <= 2 * j + constant` where `value <= j`.
        _ => Fact::Family {
            when: FamilySum {
                terms: vec![(value, 1, 0)],
                constant: (0, -1),
            },
            then: FamilySum {
                terms: vec![(other, 1, 0)],
                constant: (-constant, -2),
            },
        },
    }
}

/// `listed` as the state's facts, each path's condition of its own.
fn apart(state: &State<'_>, listed: Vec<Listed>) -> Vec<Fact> {
    let under = |listed: Listed| {
        listed
            .under
            .into_iter()
            .rev()
            .fold(listed.fact, |fact, (join, arms)| {
                state.on_arms(join, arms, fact).expect("a condition")
            })
    };
    listed.into_iter().map(under).collect()
}

/// The goals asked at one point: the one written there, and one that no fact
/// of a path taken by itself decides.
fn goals(random: &mut Stream, goal: Relation<ValueId>, a: [ValueId; 2]) -> Vec<Relation<ValueId>> {
    let one = bounded(
        a[random.below(2)],
        Written::LessEqual,
        1 + random.below(3) as i128,
    );
    let sum = compare(&Sum::term(a[0]), Written::LessEqual, &Sum::term(a[1]));
    vec![
        goal.clone(),
        one.clone(),
        Relation::Or(vec![goal, one]),
        sum,
    ]
}

/// [STATE-4, DER-1, DER-2] each goal over generated functions has the outcome
/// it has with an entry for each path, the joins left undecided and the
/// ceiling on a problem's atoms included.
#[test]
fn a_goal_has_the_outcome_it_has_with_an_entry_for_each_path() {
    let (mut merged, mut needed, mut over, mut open) = (0, 0, 0, 0);
    // Of the first 24, those whose paths share the most for their length.
    for seed in [0, 2, 4, 5, 16, 17, 21] {
        let program = Program::generated(1000 + seed);
        let mut random = Stream(seed.wrapping_mul(104_729) + 3);
        let posed = Posed::of(&program.items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let a = ["pa0", "pa1"].map(|name| only_value(&posed.goal(&mut state, name).1));
        let blocks = state.order().to_vec();
        for _ in 0..blocks.len() {
            let block = blocks[random.below(blocks.len())];
            let added = fact(&mut random, a);
            state.add(Point::at(block, 0).expect("a point"), added);
        }
        walk(&posed.kept, &mut state, Shortcuts::On);
        for (name, _, _) in posed
            .goals
            .iter()
            .filter(|(name, _, _)| name.starts_with('g'))
        {
            let (point, goal) = posed.goal(&mut state, name);
            let facts = state.facts_at(point).expect("facts");
            let listed = by_paths(&state, &facts).expect("the conditions are the state's");
            let shares = facts.len() < listed.len();
            merged += usize::from(shares);
            // The facts in entries that several paths share.
            let mut once = HashSet::new();
            let mut twice = HashSet::new();
            for one in &listed {
                if !once.insert(one.fact.clone()) {
                    twice.insert(one.fact.clone());
                }
            }
            let without = listed
                .iter()
                .filter(|one| !twice.contains(&one.fact))
                .cloned()
                .collect::<Vec<_>>();
            let goals = goals(&mut random, goal, a);
            for (ceiling, shortcuts) in [
                (4096, Shortcuts::On),
                (4096, Shortcuts::Off),
                (12, Shortcuts::Off),
                (24, Shortcuts::Off),
            ] {
                let shared = state.clone().tried(ceiling, Trial::default());
                // The facts where the function begins alone hold at the point
                // of this copy, and those of the point are given beside them.
                let mut each = shared.clone();
                each.withhold(Point::at(blocks[0], 0).expect("a point"), point);
                let mut shared = shared;
                let given = apart(&each, listed.clone());
                let fewer = apart(&each, without.clone());
                for goal in &goals {
                    let found = judge_with(&mut shared, point, &[], goal, shortcuts)
                        .expect("judged")
                        .outcome;
                    let expected = judge_with(&mut each, point, &given, goal, shortcuts)
                        .expect("judged")
                        .outcome;
                    assert_eq!(
                        found, expected,
                        "seed {seed}, {goal:?} at {name}, a ceiling of {ceiling}, {shortcuts:?}\n{}\n{facts:#?}",
                        program.items
                    );
                    over += usize::from(matches!(found, Outcome::OverCeiling(_)));
                    open += usize::from(
                        matches!(&found, Outcome::Open { undecided } if !undecided.is_empty()),
                    );
                    if shares
                        && ceiling == 4096
                        && shortcuts == Shortcuts::Off
                        && found == Outcome::Proved
                    {
                        let left = judge_with(&mut each, point, &fewer, goal, shortcuts)
                            .expect("judged")
                            .outcome;
                        needed += usize::from(left != Outcome::Proved);
                    }
                }
            }
        }
    }
    assert!(
        merged > 20 && needed > 3 && over > 20 && open > 20,
        "{merged} goals where paths share an entry, {needed} proved by such entries, {over} over a ceiling, {open} open at a join"
    );
}
