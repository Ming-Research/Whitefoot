//! DER-1 step 4's levels: problems whose level is known, what settling adds,
//! and that no further literal and no way of answering sooner changes an
//! outcome.

use super::super::held::Held;
use super::super::points::{Point, Trail};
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

/// `pigeons` with each inequality stated by a fact under a guard, as a
/// `when` clause is: where `left <= right`, `left < right`.
fn guarded_pigeons(count: u32, values: i128) -> Problem {
    let mut problem = pigeons(count, values);
    problem.given.retain(|given| given.literal.rel != Rel::Ne);
    for left in 0..count {
        for right in left + 1..count {
            problem.rules.push(Rule {
                condition: Vec::new(),
                under: None,
                guards: vec![Literal::at_most(&x(left), &x(right))],
                conclusions: vec![Literal::at_most(&x(left).plus(&c(1)), &x(right))],
            });
        }
    }
    problem
}

/// The number DER-1 writes is the one the decision nests
/// trials to.
#[test]
fn the_levels_are_the_specification_s() {
    let specification = crate::ACTIVE_KERNEL_SPEC_TEXT;
    let numerals = ["zero", "one", "two", "three", "four"];
    let written = format!(
        "The decision is made at level {}",
        numerals[usize::from(TRIAL_LEVELS)]
    );
    assert_eq!(
        specification.matches(written.as_str()).count(),
        1,
        "the specification writes `{written}` once"
    );
    assert_eq!(
        specification
            .matches("The decision is made at level ")
            .count(),
        1,
        "the specification writes one level"
    );
}

/// [DER-1] step 4: problems refuted at a known level and at none below it.
#[test]
fn problems_of_known_levels_are_refuted_there_and_not_below() {
    // An order of three integers over two values is contradictory once two
    // of its comparisons are assumed; one assumed leaves the third integer
    // both of its orders with each of the two.
    assert_eq!(level(&pigeons(3, 2), 3), Some(2));
    assert_eq!(level(&pigeons(4, 3), 4), Some(3));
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
        under: None,
        guards: vec![guard],
        conclusions: vec![Literal::at_most(&x(w), &c(0))],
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
            assert!(
                with.is_some_and(|with| with <= bare),
                "{bare} alone, {with:?} with {count} facts"
            );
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
            under: None,
            guards: vec![Literal::at_most(&c(1), &x(x_))],
            conclusions: vec![Literal::at_most(&c(0), &x(w))],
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
    assert!(
        with.is_some_and(|with| with <= bare),
        "{bare} alone, {with:?} with the facts"
    );
}

/// [DER-1] step 4: a definition a case of which the solutions fix false
/// needs no trial.
#[test]
fn settling_takes_what_the_solutions_fix() {
    let (tag, value) = (0, 1);
    let choice = |kept: i128| Problem {
        atoms: plain(2),
        given: given(vec![
            Literal::equal(&x(tag), &c(kept)),
            Literal::at_most(&c(1), &x(value)),
        ]),
        choices: vec![Choice {
            alternatives: vec![
                vec![
                    Literal::equal(&x(tag), &c(0)),
                    Literal::equal(&x(value), &c(0)),
                ],
                vec![
                    Literal::equal(&x(tag), &c(1)),
                    Literal::equal(&x(value), &c(1)),
                ],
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
    let (mut refuted, mut pointed, mut spared) = (0, 0, 0);
    for _ in 0..4000 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), true, 8);
        let theory = Theory { atoms: &atoms };
        let none = Tags::default();
        let mut held = Held::new(&atoms);
        let mut point = Point::default();
        let mut from = 0;
        while from < literals.len() {
            let upto = (from + 1 + stream.next(3) as usize).min(literals.len());
            let new = literals[from..upto].iter().map(|literal| (literal, &none));
            let consistent = from > 0
                && literals[..upto]
                    .iter()
                    .all(|literal| point.holds(literal) != Some(false))
                && point.clash(&atoms).is_none();
            spared += usize::from(consistent);
            let mut trail = Trail::default();
            let found = held
                .add(
                    new,
                    consistent,
                    Some(&mut trail),
                    &mut TheoryWork::default(),
                )
                .is_some();
            if !found
                && !consistent
                && let Some(read) = held.point(&trail, &mut point)
            {
                let holds = literals[..upto]
                    .iter()
                    .all(|literal| read.holds(literal) != Some(false));
                assert!(
                    holds && read.clash(&atoms).is_none(),
                    "{read:?} for {:?} over {atoms:?}",
                    &literals[..upto]
                );
                pointed += 1;
                point = read;
            }
            let units = literals[..upto]
                .iter()
                .cloned()
                .map(Unit::given)
                .collect::<Vec<_>>();
            let expected = theory
                .contradiction(&units, &mut TheoryWork::default())
                .is_some();
            assert_eq!(
                found,
                expected,
                "{:?} then {:?} over {atoms:?}",
                &literals[..from],
                &literals[from..upto]
            );
            if found {
                refuted += 1;
                break;
            }
            from = upto;
        }
    }
    assert!(
        refuted > 500 && pointed > 1000 && spared > 200,
        "{refuted} refuted, {pointed} points, {spared} spared"
    );
}

/// [DER-1] step 4: a level refutes what a lower one does, a refutation
/// stays with a literal added, and neither following one branch down first
/// nor leaving out the items a case of which holds changes an outcome.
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
            for closed in [false, true] {
                assert_eq!(
                    problem.contradictory_trying_all(level as u8, closed),
                    *answer,
                    "level {level} without following a branch, closed items tried: {closed}: {problem:#?}"
                );
            }
        }
        assert!(
            levels[0] <= levels[1] && levels[1] <= levels[2],
            "{levels:?}: {problem:#?}"
        );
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
    assert!(
        refuted[0] > 200 && refuted[1] > refuted[0],
        "{refuted:?} refuted at levels 0 to 2"
    );
}

/// [DER-1] step 4: trials nest two deep, so what is tried is at most a
/// constant times the square of the cases open at the root, and not one
/// branch for each way to order the integers. With at least five integers
/// over one value fewer, three orders assumed together leave a chain of at
/// most four integers, which four values hold, so nothing is refuted within
/// two trials and nothing is added: with C cases open, the root tries each
/// at level 1 and at level 2, and each trial at level 2 tries each case
/// once more; and each of these C + 2 sets is followed down one branch for
/// each level it is tried at, at most C cases each. That is at most
/// 2 C + C * C + (2 + C) * C, below 3 C * C for C of 4 and more. An item is
/// a disequality or a fact under a guard, each of two cases. Of either kind,
/// at the largest size, trials nested without a limit pass the bound.
#[test]
fn what_is_tried_grows_with_the_square_of_the_open_cases() {
    const LARGEST: usize = 8;
    for (kind, guarded) in [("disequalities", false), ("guarded facts", true)] {
        for count in 5..=LARGEST {
            let (integers, values) = (count as u32, count as i128 - 1);
            let problem = if guarded {
                guarded_pigeons(integers, values)
            } else {
                pigeons(integers, values)
            };
            let cases = count * (count - 1);
            let bound = 3 * cases * cases;
            let (refuted, work) = problem.contradictory();
            assert!(!refuted, "{count} integers by {kind}");
            assert!(
                work.trials <= bound,
                "{count} integers by {kind}: {} trials of {cases} cases",
                work.trials
            );
            if count == LARGEST {
                let unlimited = problem.refuted_unlimited(bound);
                assert!(
                    unlimited.is_none(),
                    "{count} integers by {kind}, with no limit: {unlimited:?}"
                );
            }
        }
    }
}

fn open_premises(n: u32, first_bound: i128) -> Problem {
    Problem {
        atoms: vec![AtomKind::Plain; 2 * n as usize + 1],
        given: given(
            (0..n)
                .map(|index| Literal::unequal(&x(index), &c(0)))
                .collect(),
        ),
        rules: (0..n)
            .map(|index| Rule {
                condition: Vec::new(),
                under: None,
                guards: vec![Literal::at_most(&x(n + index), &c(0))],
                conclusions: vec![Literal::at_most(
                    &x(2 * n),
                    &c(first_bound + i128::from(index)),
                )],
            })
            .collect(),
        ..Problem::default()
    }
}

#[test]
fn an_integer_point_for_all_rules_skips_case_trials() {
    // Moving each atom named by a disequality away from zero leaves every
    // guard and conclusion true at zero for the remaining atoms.
    let (refuted, work) = open_premises(3, 0).contradictory();
    assert!(!refuted);
    assert_eq!(work.trials, 0, "{work:?}");
}

#[test]
fn a_root_witness_checks_givens_and_entire_alternatives() {
    let zero = Literal::equal(&x(0), &c(0));
    let one = Literal::equal(&x(0), &c(1));
    let point = Point::default();
    let mut problem = Problem {
        atoms: plain(1),
        given: given(vec![zero.clone()]),
        choices: vec![join_choice(
            0,
            0,
            vec![0],
            vec![vec![zero.clone()], vec![one.clone()]],
        )],
        ..Problem::default()
    };
    assert!(problem.holds_at(&point));
    problem.given = given(vec![one.clone()]);
    assert!(!problem.holds_at(&point));
    problem.given = given(vec![zero.clone()]);
    // A true literal in an otherwise false case cannot witness the choice.
    problem.choices[0].alternatives[0] = vec![zero, one];
    assert!(!problem.holds_at(&point));
}

#[test]
fn a_root_witness_checks_guarded_conclusions_and_read_congruence() {
    let zero = Literal::equal(&x(0), &c(0));
    let one = Literal::equal(&x(0), &c(1));
    let domain = Literal::domain(4, [x(0)], true);
    let mut point = Point::default();
    point.set(2, n(1));
    let mut problem = Problem {
        atoms: vec![
            AtomKind::Plain,
            AtomKind::Read {
                base: 0,
                subscripts: vec![x(0)],
            },
            AtomKind::Read {
                base: 0,
                subscripts: vec![c(1)],
            },
        ],
        rules: vec![Rule {
            condition: vec![one.clone()],
            under: None,
            guards: vec![one.clone()],
            conclusions: vec![zero.clone(), one.clone()],
        }],
        ..Problem::default()
    };
    assert!(problem.holds_at(&point));
    problem.rules[0].guards = vec![zero.clone()];
    assert!(!problem.holds_at(&point));
    problem.rules[0].guards = vec![domain.clone()];
    assert!(!problem.holds_at(&point));
    problem.rules[0].conclusions = vec![domain];
    assert!(!problem.holds_at(&point));
    problem.rules[0].conclusions = vec![zero];
    assert!(problem.holds_at(&point));
    point.set(0, n(1));
    problem.rules[0].conclusions = vec![one];
    assert!(!problem.holds_at(&point));
    point.set(1, n(1));
    assert!(problem.holds_at(&point));
}

/// [DER-1] step 4 asks each side of every premise again whenever a literal is
/// added. Those still open are answered by points kept from before: a row of
/// `n` open premises beside `n` disequalities asks the theory step in
/// proportion to `n`, not to its square.
#[test]
fn premises_that_stay_open_are_asked_once() {
    for n in [8_u32, 16, 32] {
        // The root points leave the conclusion's atom at zero, which
        // violates the first implication. At -1 all conclusions hold.
        let problem = open_premises(n, -1);
        let (refuted, work) = problem.contradictory();
        assert!(!refuted);
        assert!(work.trials > 0, "{n}: {work:?}");
        assert!(work.theory.calls <= 8 * n as usize, "{n}: {work:?}");
    }
}
