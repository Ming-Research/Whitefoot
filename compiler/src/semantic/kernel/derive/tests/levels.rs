//! DER-1 step 4's levels: problems whose level is known, what settling adds,
//! and that no further literal and no way of answering sooner changes an
//! outcome.

use super::super::held::Held;
use super::super::search::TRIAL_LEVELS;
use super::super::theory::Tags;
use super::properties::{atoms, literals, problem_over, shuffle};
use super::*;

/// The least level that refutes the problem, within `most`.
fn level(problem: &Problem, most: u8) -> Option<u8> {
    (0..=most).find(|level| problem.contradictory_within(*level).0)
}

/// `count` integers within `1..=values`, pairwise unequal.
fn pigeons(count: u32, values: i128) -> Problem {
    let mut literals = Vec::new();
    for left in 0..count {
        literals.push(Literal::at_most(&c(1), &x(left)));
        literals.push(Literal::at_most(&x(left), &c(values)));
        for right in left + 1..count {
            literals.push(Literal::unequal(&x(left), &x(right)));
        }
    }
    Problem {
        atoms: plain(count as usize),
        given: given(literals),
        ..Problem::default()
    }
}

/// The number DER-1 of the draft writes is the one the decision nests
/// trials to.
#[test]
fn the_levels_are_the_draft_s() {
    let draft = include_str!("../../../../../../spec/next/kernel-spec.md");
    let numerals = ["zero", "one", "two", "three", "four"];
    let written = format!("The decision is made at level {}", numerals[usize::from(TRIAL_LEVELS)]);
    assert_eq!(draft.matches(written.as_str()).count(), 1, "the draft writes `{written}` once");
    assert_eq!(draft.matches("The decision is made at level ").count(), 1, "the draft writes one level");
}

/// [DER-1] step 4: problems refuted at a known level and at none below it.
#[test]
fn problems_of_known_levels_are_refuted_there_and_not_below() {
    // Two values: the first two integers fix each other in one trial, and
    // the third has none left.
    assert_eq!(level(&pigeons(3, 2), 3), Some(1));
    // Three values: a trial places one integer at an end, and two are left
    // for three.
    assert_eq!(level(&pigeons(4, 3), 4), Some(2));
    assert_eq!(level(&pigeons(3, 3), 3), None);
}

/// [DER-1] step 4: a premise that follows from the literals is added as a
/// literal and so is the negation of one that contradicts them, so facts
/// added to a set keep its refutation at the same level. With `w >= 1`,
/// `v + a <= 1` and `v <= a`, the instances `x >= 1 => w <= 0` and
/// `x + v <= 0 => w <= 0` leave `x <= 0` and `x + v >= 1`, whose sum the
/// integers cannot meet; `x + y <= 1` and `x <= y` make the first premise
/// contradictory by elimination alone, which gives `x <= 1/2` and not
/// `x <= 0`. The mirror has a premise entailed that way.
#[test]
fn facts_that_decide_a_premise_keep_a_refutation() {
    let (w, v, a, x_, y) = (0, 1, 2, 3, 4);
    let rule = |guard: Literal| Rule {
        condition: Vec::new(),
        guards: vec![guard],
        conclusions: vec![Literal::at_most(&x(w), &c(0))],
        reaches: true,
    };
    for sign in [1, -1] {
        // The mirror asks whether `-x' <= 0` where the first asks `x >= 1`.
        let problem = |facts: &[Literal]| {
            let mut literals = vec![
                Literal::at_most(&c(1), &x(w)),
                Literal::at_most(&lin(&[(v, 1), (a, 1)], 0), &c(1)),
                Literal::at_most(&x(v), &x(a)),
            ];
            literals.extend(facts.iter().cloned());
            let first = Literal::at_most(&c(1), &lin(&[(x_, sign)], 0));
            let second = Literal::at_most(&lin(&[(x_, sign), (v, 1)], 0), &c(0));
            Problem {
                atoms: plain(5),
                given: given(literals),
                rules: vec![rule(first), rule(second)],
                ..Problem::default()
            }
        };
        let bare = level(&problem(&[]), 3).expect("the set has no integer valuation");
        let facts = [
            Literal::at_most(&lin(&[(x_, sign), (y, 1)], 0), &c(1)),
            Literal::at_most(&lin(&[(x_, sign)], 0), &x(y)),
        ];
        for count in 1..=2 {
            let with = level(&problem(&facts[..count]), 3);
            assert!(with.is_some_and(|with| with <= bare), "{bare} alone, {with:?} with {count} facts");
        }
    }
    // An entailed premise is needed in its integer form: `x >= 1/2` entails
    // `x >= 1`, whose instance gives nothing, and a second instance needs
    // the literal.
    let entailed = |facts: &[Literal]| {
        let mut literals = vec![
            Literal::at_most(&c(1), &x(w)),
            Literal::at_most(&c(1), &lin(&[(v, 1), (a, 1)], 0)),
            Literal::at_most(&x(a), &x(v)),
        ];
        literals.extend(facts.iter().cloned());
        let idle = Rule {
            condition: Vec::new(),
            guards: vec![Literal::at_most(&c(1), &x(x_))],
            conclusions: vec![Literal::at_most(&c(0), &x(w))],
            reaches: true,
        };
        Problem {
            atoms: plain(5),
            given: given(literals),
            rules: vec![
                idle,
                rule(Literal::at_most(&x(x_), &c(0))),
                rule(Literal::at_most(&c(2), &lin(&[(x_, 1), (v, 1)], 0))),
            ],
            ..Problem::default()
        }
    };
    let bare = level(&entailed(&[]), 3).expect("one of the instances applies");
    let facts = [
        Literal::at_most(&c(1), &lin(&[(x_, 1), (y, 1)], 0)),
        Literal::at_most(&x(y), &x(x_)),
    ];
    let with = level(&entailed(&facts), 3);
    assert!(with.is_some_and(|with| with <= bare), "{bare} alone, {with:?} with the facts");
}

/// [DER-1] step 4: a definition a case of which the solutions fix false
/// needs no trial.
#[test]
fn settling_takes_what_the_solutions_fix() {
    let (tag, value) = (0, 1);
    let choice = |kept: i128| Problem {
        atoms: plain(2),
        given: given(vec![Literal::equal(&x(tag), &c(kept)), Literal::at_most(&c(1), &x(value))]),
        choices: vec![Choice {
            alternatives: vec![
                vec![Literal::equal(&x(tag), &c(0)), Literal::equal(&x(value), &c(0))],
                vec![Literal::equal(&x(tag), &c(1)), Literal::equal(&x(value), &c(1))],
            ],
            join: None,
        }],
        ..Problem::default()
    };
    assert_eq!(level(&choice(0), 2), Some(0));
    assert_eq!(level(&choice(1), 2), None);
}

/// [DER-1] step 3 over literals added in parts: the set a decision holds
/// finds a contradiction where the theory step finds one in all of them.
#[test]
fn literals_added_in_parts_are_decided_as_together() {
    let mut stream = Stream(0x1749_4e1d);
    let mut refuted = 0;
    for _ in 0..4000 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), true, 8);
        let theory = Theory { atoms: &atoms };
        let none = Tags::default();
        let mut held = Held::new(&atoms);
        let mut from = 0;
        while from < literals.len() {
            let upto = (from + 1 + stream.next(3) as usize).min(literals.len());
            let found = held
                .add(literals[from..upto].iter().map(|literal| (literal, &none)), &mut TheoryWork::default())
                .is_some();
            let units = literals[..upto].iter().cloned().map(Unit::given).collect::<Vec<_>>();
            let expected = theory.contradiction(&units, &mut TheoryWork::default()).is_some();
            assert_eq!(found, expected, "{:?} then {:?} over {atoms:?}", &literals[..from], &literals[from..upto]);
            if found {
                refuted += 1;
                break;
            }
            from = upto;
        }
    }
    assert!(refuted > 500, "{refuted} refuted");
}

/// [DER-1] step 4: a level refutes what a lower one does, a refutation
/// stays with a literal added, and following one branch down first changes
/// no outcome.
#[test]
fn a_refutation_stays_at_higher_levels_and_with_literals_added() {
    let mut stream = Stream(0x1749_0b0e);
    let mut refuted = [0; 3];
    for _ in 0..1500 {
        let atoms = atoms(&mut stream);
        let mut problem = problem_over(&mut stream, atoms, true);
        let levels = [0, 1, 2].map(|level| problem.contradictory_within(level).0);
        for (level, answer) in levels.iter().enumerate() {
            refuted[level] += usize::from(*answer);
            assert_eq!(
                problem.contradictory_trying_all(level as u8),
                *answer,
                "level {level} without following a branch: {problem:#?}"
            );
        }
        assert!(levels[0] <= levels[1] && levels[1] <= levels[2], "{levels:?}: {problem:#?}");
        let added = literals(&mut stream, problem.atoms.len(), true, 2);
        problem.given.extend(given(added));
        shuffle(&mut stream, &mut problem.given);
        shuffle(&mut stream, &mut problem.choices);
        for (level, answer) in levels.iter().enumerate() {
            assert!(
                !answer || problem.contradictory_within(level as u8).0,
                "level {level} with literals added: {problem:#?}"
            );
        }
    }
    assert!(refuted[0] > 200 && refuted[1] > refuted[0], "{refuted:?} refuted at levels 0 to 2");
}
