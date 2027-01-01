//! [DER-1, REL-1] step 2's combinations and step 4's conditional facts: a
//! nested combination is one truth value, so what a relation costs grows
//! with its size; an exclusive or is one value however it is associated; and
//! an instance is tried by its premises holding or failing.

use std::cell::Cell;
use std::fmt::Write as _;
use std::sync::Arc;

use super::*;
use crate::semantic::kernel::derive::instances::ATOMS;
use crate::semantic::kernel::derive::{Judgment, Posed, basis_with, decide_goal_in};
use crate::semantic::kernel::relation::{DomainSide, RangeClause, Root, Version};
use crate::semantic::kernel::state::facts::Instance;

/// Runs `run` at `close` with the values x and y, no fact added.
pub(super) fn with_values(run: impl Fn(&mut State<'_>, Point, ValueId, ValueId)) {
    at_close(
        |_, _, _| Vec::new(),
        |state, point, goal| {
            let values = values_of(goal);
            let [x, y] = values.as_slice() else {
                panic!("x and y: {values:?}");
            };
            run(state, point, *x, *y);
        },
    );
}

pub(super) fn judged(
    state: &mut State<'_>,
    point: Point,
    facts: &[Relation<ValueId>],
    goal: &Relation<ValueId>,
) -> Judgment {
    let facts = facts
        .iter()
        .cloned()
        .map(Fact::Relation)
        .collect::<Vec<_>>();
    judge_with(state, point, &facts, goal, Shortcuts::Off).expect("judged")
}

/// `value <= bound`.
pub(super) fn within(value: ValueId, bound: i128) -> Relation<ValueId> {
    at_most(&Sum::term(value), &constant(bound))
}

/// Comparisons told apart by their bounds, none decided by a fact.
fn sides(x: ValueId, y: ValueId, count: usize) -> Vec<Relation<ValueId>> {
    (0..count)
        .map(|at| within(if at % 2 == 0 { x } else { y }, 10 + at as i128))
        .collect()
}

/// The exclusive or of `sides`, associated to the left or to the right.
fn odd(sides: &[Relation<ValueId>], left: bool) -> Relation<ValueId> {
    let sides = sides.iter().cloned();
    if left {
        sides.reduce(Relation::xor).expect("a side")
    } else {
        let mut sides = sides.rev();
        let last = sides.next().expect("a side");
        sides.fold(last, |right, side| Relation::xor(side, right))
    }
}

/// Each count is at most five times the one at half the size.
fn five_fold(name: &str, counts: &[usize]) {
    for pair in counts.windows(2) {
        assert!(pair[1] <= 5 * pair[0].max(1), "{name}: {counts:?}");
    }
}

/// [DER-1] step 2: a conjunction of disjunctions, assumed and owed, costs a
/// theory step count that grows with its groups and not with its ways to
/// hold; one group more than is assumed leaves it open at the like cost.
#[test]
fn a_conjunction_of_disjunctions_costs_its_groups() {
    let (proved, open): (Vec<_>, Vec<_>) = [8, 16, 32].map(calls_over_groups).into_iter().unzip();
    five_fold("proved", &proved);
    five_fold("open", &open);
}

/// The theory's calls to prove `groups` disjunctions from themselves, and to
/// find one more open.
fn calls_over_groups(groups: usize) -> (usize, usize) {
    let found = Cell::new((0, 0));
    with_values(|state, point, x, y| {
        let group = |at: usize| {
            let mut sum = Sum::term(x);
            sum.add_term(y, &Num::from(at as i128 + 2));
            let far = compare(&sum, Written::GreaterEqual, &constant(3 * at as i128 + 7));
            Relation::Or(vec![within(x, at as i128), far])
        };
        let all = Relation::And((0..groups).map(group).collect());
        let same = judged(state, point, std::slice::from_ref(&all), &all);
        assert_eq!(same.outcome, Outcome::Proved, "{groups} groups");
        let more = judged(state, point, &[all], &group(groups));
        assert!(
            matches!(more.outcome, Outcome::Open { .. }),
            "{groups} groups: {:?}",
            more.outcome
        );
        found.set((same.work.theory.calls, more.work.theory.calls));
    });
    found.get()
}

/// [DER-3] a combination in the facts and in what is asked is one truth
/// value, whose variant the basis reads, so each is decided by itself. A
/// conjunction and a disjunction are also decided by their members, each
/// decided alone; an exclusive or is not, though the derivation proves it
/// from them.
#[test]
fn the_basis_reads_a_combination_as_one_truth_value_and_by_its_members() {
    with_values(|state, point, x, y| {
        let mut both = Sum::term(x);
        both.add_term(y, &Num::from(1_i128));
        let last = at_most(&both, &constant(12));
        let either = |bound| Relation::Or(vec![within(x, 10), within(y, bound)]);
        let whole = Relation::And(vec![either(11), last.clone()]);
        let odd = |bound| Relation::xor(within(x, 10), within(y, bound));
        let mut decided = |facts: &[Relation<ValueId>], asked: &Relation<ValueId>| {
            let facts = facts
                .iter()
                .cloned()
                .map(Fact::Relation)
                .collect::<Vec<_>>();
            basis_with(state, point, &facts, Some(asked))
                .expect("a basis")
                .0
        };
        assert!(decided(std::slice::from_ref(&whole), &whole));
        assert!(decided(&[odd(11)], &odd(11)));
        assert!(!decided(&[odd(12)], &odd(11)));
        let members = [within(x, 10), last];
        assert!(decided(&members, &whole));
        assert!(!decided(&members[..1], &whole));
        let sides = [within(x, 10), Relation::Not(Box::new(within(y, 11)))];
        assert!(!decided(&sides, &odd(11)));
        assert_eq!(
            judged(state, point, &sides, &odd(11)).outcome,
            Outcome::Proved
        );
    });
}

/// [DER-1] step 2: an exclusive or in two associations is one value, by the
/// parity of its sides, with no case tried; with one side left out it is
/// another.
#[test]
fn an_exclusive_or_is_one_value_in_every_association() {
    with_values(|state, point, x, y| {
        for count in [3, 4, 8, 16, 32] {
            let sides = sides(x, y, count);
            for (from, to) in [(true, false), (false, true)] {
                let same = judged(state, point, &[odd(&sides, from)], &odd(&sides, to));
                assert_eq!(
                    (&same.outcome, same.work.trials),
                    (&Outcome::Proved, 0),
                    "{count} sides"
                );
                let [denied, other] =
                    [from, to].map(|left| Relation::Not(Box::new(odd(&sides, left))));
                let even = judged(state, point, &[denied], &other);
                assert_eq!(
                    (&even.outcome, even.work.trials),
                    (&Outcome::Proved, 0),
                    "{count} sides, denied"
                );
            }
        }
        for count in [3, 4, 6] {
            let sides = sides(x, y, count);
            let short = judged(state, point, &[odd(&sides, true)], &odd(&sides[1..], false));
            assert!(
                matches!(short.outcome, Outcome::Open { .. }),
                "{count} sides: {:?}",
                short.outcome
            );
        }
    });
}

/// [DER-1] step 2: the parity a problem states excludes nothing that holds:
/// every exclusive or of up to four sides, in each association, has the
/// truth its sides give it at every truth of theirs.
#[test]
fn a_parity_agrees_with_every_truth_of_the_sides() {
    with_values(|state, point, x, y| {
        // x and y are at most 100; a side holds where its value is at most 50.
        let leaf = [
            within(x, 50),
            within(y, 50),
            Relation::Not(Box::new(within(x, 50))),
        ];
        for picks in 0..81_usize {
            let picked = (0..4)
                .map(|at| picks / 3_usize.pow(at) % 3)
                .collect::<Vec<_>>();
            for count in 2..=4 {
                let sides = picked[..count]
                    .iter()
                    .map(|at| leaf[*at].clone())
                    .collect::<Vec<_>>();
                for truths in 0..4 {
                    let holds = [truths & 1 == 1, truths & 2 == 2, truths & 1 == 0];
                    let at = |value: ValueId, low: bool| {
                        compare(
                            &Sum::term(value),
                            Written::Equal,
                            &constant(if low { 50 } else { 51 }),
                        )
                    };
                    let facts = [at(x, holds[0]), at(y, holds[1])];
                    let expected = picked[..count].iter().filter(|at| holds[**at]).count() % 2 == 1;
                    for left in [true, false] {
                        let found = judged(state, point, &facts, &odd(&sides, left)).outcome;
                        let outcome = if expected {
                            Outcome::Proved
                        } else {
                            Outcome::Refuted
                        };
                        assert_eq!(
                            found, outcome,
                            "{picked:?} of {count} at {holds:?}, left {left}"
                        );
                    }
                }
            }
        }
    });
}

/// [DER-1] step 2: members of a disjunction nested in a disjunction are its
/// own, so an association changes no work, and a combination that is passed
/// on as it was assumed is proved with no case tried.
#[test]
fn an_association_of_a_disjunction_changes_no_work() {
    with_values(|state, point, x, y| {
        let sides = sides(x, y, 4);
        let or = |parts: Vec<Relation<ValueId>>| Relation::Or(parts);
        let [a, b, c, d] = [0, 1, 2, 3].map(|at| sides[at].clone());
        let ways = [
            or(vec![a.clone(), b.clone(), c.clone(), d.clone()]),
            or(vec![
                or(vec![or(vec![a.clone(), b.clone()]), c.clone()]),
                d.clone(),
            ]),
            or(vec![
                a.clone(),
                or(vec![b.clone(), or(vec![c.clone(), d.clone()])]),
            ]),
        ];
        // The greatest bound of each value is the weakest of its sides.
        let goal = or(vec![within(x, 12), within(y, 13)]);
        let found = ways.each_ref().map(|way| {
            let judged = judged(state, point, std::slice::from_ref(way), &goal);
            assert_eq!(judged.outcome, Outcome::Proved);
            judged.work
        });
        assert!(found.iter().all(|work| *work == found[0]), "{found:?}");
        let nested = Relation::And(vec![
            or(vec![odd(&sides[..2], true), odd(&sides[2..], true)]),
            or(vec![a, b]),
        ]);
        let passed = judged(state, point, std::slice::from_ref(&nested), &nested);
        assert_eq!((passed.outcome, passed.work.trials), (Outcome::Proved, 0));
    });
}

/// [DER-1] step 4: a clause "when G:" is an item: what follows both where G
/// holds and where it fails is proved, and what follows from one of the two
/// alone is not.
#[test]
fn a_conditional_fact_is_tried_both_ways() {
    with_values(|state, point, x, y| {
        let when = |guard: Relation<ValueId>, fact: Relation<ValueId>| Fact::When {
            guard: Box::new(Fact::Relation(guard)),
            fact: Box::new(Fact::Relation(fact)),
        };
        let low = within(x, 50);
        let both = [
            when(low.clone(), within(y, 60)),
            when(Relation::Not(Box::new(low)), within(y, 70)),
        ];
        let outcome = |state: &mut State<'_>, facts: &[Fact], bound: i128| {
            judge_with(state, point, facts, &within(y, bound), Shortcuts::Off)
                .expect("judged")
                .outcome
        };
        assert_eq!(outcome(state, &both, 70), Outcome::Proved);
        assert!(matches!(outcome(state, &both, 69), Outcome::Open { .. }));
        assert!(matches!(
            outcome(state, &both[..1], 70),
            Outcome::Open { .. }
        ));
    });
}

/// [DER-1, REL-6] an owed instance asserted to refute it is the same item as
/// any other: its premises with its conclusion, or a premise failing. With
/// `y != z`, `y <= x` and `z <= x + 2 * y`, each side of the disequality
/// refutes `x < 1`, and `z > y` leaves the theory step x = y = 1/2. There
/// `4 * x + y <= 3` holds, so `where 1 <= x, 4 * x + y <= 3` is refuted only
/// with its premise beside its conclusion.
#[test]
fn an_owed_instance_is_refuted_with_its_premises() {
    let facts = |x: ValueId, y: ValueId, z: ValueId| {
        let mut above = Sum::term(x);
        above.add_term(y, &Num::from(2_i128));
        vec![
            Fact::Relation(compare(&Sum::term(y), Written::NotEqual, &Sum::term(z))),
            Fact::Relation(at_most(&Sum::term(y), &Sum::term(x))),
            Fact::Relation(at_most(&Sum::term(z), &above)),
        ]
    };
    at_close(facts, |state, point, goal| {
        let values = values_of(goal);
        for (most, expected) in [(3, Some(Outcome::Refuted)), (4, None)] {
            let owed = Instance {
                clause: weighed(most),
                at: point,
                roots: Vec::new(),
                values: values.clone(),
            };
            let judged = decide_goal_in(
                state,
                point,
                None,
                &[],
                Posed::Instance(&owed),
                Shortcuts::Off,
            )
            .expect("judged");
            let outcome = judged.expect("a judgment").outcome;
            match expected {
                Some(expected) => assert_eq!(outcome, expected, "at most {most}"),
                None => assert!(
                    matches!(outcome, Outcome::Open { .. }),
                    "at most {most}: {outcome:?}"
                ),
            }
        }
    });
}

/// `forall i, j in 0..2^64 when 1 <= i: 4 * i + j <= most`.
fn weighed(most: i128) -> RangeClause<Read> {
    let bound = |position| Read {
        root: Root::Bound(position),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::HoldsWhereDefined,
    };
    let number = |value: i128| Sum::<Read>::constant(Num::from(value));
    let mut weighed = Sum::term(bound(1));
    weighed.add_term(bound(0), &Num::from(4_i128));
    RangeClause {
        binders: vec![(number(0).linear(), number(1 << 64).linear()); 2],
        endpoints: Vec::new(),
        path_reads: Vec::new(),
        guards: vec![compare(
            &number(1),
            Written::LessEqual,
            &Sum::term(bound(0)),
        )],
        conclusions: vec![compare(&weighed, Written::LessEqual, &number(most))],
        written: Arc::default(),
        guard_reads: Vec::new(),
        conclusion_reads: vec![Vec::new()],
    }
}

fn not(relation: Relation<ValueId>) -> Relation<ValueId> {
    Relation::Not(Box::new(relation))
}

/// The facts and the goal a case poses over two comparisons.
type PosedOver = dyn Fn([Relation<ValueId>; 2]) -> (Vec<Relation<ValueId>>, Relation<ValueId>);

/// [DER-1, DER-2] each of a goal's two problems counts the truth values its
/// own side names. The negation of `p || q` is two literals, so the goal is
/// proved within the atoms of the same state with those literals as facts,
/// and refuted only with one atom more, the truth value of `p || q` where it
/// holds. The negation of `p && q` has that value itself. So it is with an
/// instance among the facts, whose problems are formed apart.
#[test]
fn each_problem_of_a_goal_counts_its_own_truth_values() {
    let (kept, records) = checked(GAP, "gap");
    for ranged in [false, true] {
        // The outcome under `ceiling` with `x + y` bounded by `sum`, the
        // facts and the goal over `x <= 20` and `y <= 20`.
        let outcome = |ceiling: usize, sum: (Written, i128), posed: &PosedOver| {
            let mut state = kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let mut found = None;
            each_invariant_of(
                &kept,
                &records,
                &mut state,
                |_, state, point, invariant, goal| {
                    if invariant != "close" {
                        return;
                    }
                    let values = values_of(goal);
                    let [x, y] = values.as_slice() else {
                        panic!("x and y: {values:?}");
                    };
                    let mut both = Sum::term(*x);
                    both.add_term(*y, &Num::ONE);
                    let (more, goal) = posed([within(*x, 20), within(*y, 20)]);
                    let mut facts = vec![Fact::Relation(compare(&both, sum.0, &constant(sum.1)))];
                    facts.extend(more.into_iter().map(Fact::Relation));
                    if ranged {
                        facts.push(Fact::Instance(Instance {
                            clause: weighed(1000),
                            at: point,
                            roots: Vec::new(),
                            values: values.clone(),
                        }));
                    }
                    found = Some(
                        judge_with(state, point, &facts, &goal, Shortcuts::Off)
                            .expect("judged")
                            .outcome,
                    );
                },
            );
            found.expect("the goal is judged")
        };
        let over = Outcome::OverCeiling(Ceiling::Atoms);
        let apart = |[p, q]: [Relation<ValueId>; 2]| (vec![not(p), not(q)], Relation::False);
        let neither = |[p, q]: [Relation<ValueId>; 2]| {
            (
                vec![not(p.clone()), not(q.clone())],
                Relation::Or(vec![p, q]),
            )
        };
        let either = |sides: [Relation<ValueId>; 2]| (Vec::new(), Relation::Or(sides.to_vec()));
        let both = |sides: [Relation<ValueId>; 2]| (Vec::new(), Relation::And(sides.to_vec()));
        let (low, high) = ((Written::LessEqual, 40), (Written::GreaterEqual, 42));

        let atoms = (1..ATOMS)
            .find(|ceiling| outcome(*ceiling, high, &apart) != over)
            .expect("a ceiling");
        assert!(atoms > 1, "ranged {ranged}: a smaller ceiling is passed");
        assert_eq!(
            outcome(atoms, low, &either),
            Outcome::Proved,
            "ranged {ranged}"
        );
        assert_eq!(outcome(atoms - 1, low, &either), over, "ranged {ranged}");

        let open = outcome(atoms, high, &neither);
        assert!(
            matches!(open, Outcome::Open { .. }),
            "ranged {ranged}: {open:?}"
        );
        assert_eq!(
            outcome(atoms + 1, high, &neither),
            Outcome::Refuted,
            "ranged {ranged}"
        );
        assert_eq!(outcome(atoms, high, &both), over, "ranged {ranged}");
        assert_eq!(
            outcome(atoms + 1, high, &both),
            Outcome::Refuted,
            "ranged {ranged}"
        );
    }
}

fn nodes(relation: &Relation<Read>) -> usize {
    1 + match relation {
        Relation::True | Relation::False | Relation::Atom(_) => 0,
        Relation::Not(inner) => nodes(inner),
        Relation::And(parts) | Relation::Or(parts) => parts.iter().map(nodes).sum(),
        Relation::Xor(sides) => sides.iter().map(nodes).sum(),
    }
}

/// [REL-1] an exclusive or holds each of its sides once, and so does the
/// equality of two truth values, its negation: one nested n deep is formed
/// in nodes that grow with n.
#[test]
fn a_nested_exclusive_or_and_a_truth_equality_form_their_sides_once() {
    for combined in ["bxor(allBELOW, sideAT)", "bnot(bxor(allBELOW, sideAT))"] {
        let formed = [8, 16, 32].map(|depth| {
            let mut defines = "  define all0 = x == 1_u64;\n".to_owned();
            for at in 1..=depth {
                let whole = combined.replace("BELOW", &(at - 1).to_string()).replace("AT", &at.to_string());
                write!(defines, "  define side{at} = x == {at}_u64;\n  define all{at} = {whole};\n").expect("written");
            }
            let items = format!(
                "fn probe(x: u64) -> result: u64 pure contract {{\n{defines}  requires all{depth};\n}} {{\n  let same = x + 0_u64;\n  return same;\n}}\n"
            );
            let (_, records) = checked(&items, "probe");
            let most = records.iter().filter_map(|record| match &record.new {
                Ok(Formed::Plain(relation)) => Some(nodes(relation)),
                _ => None,
            });
            let most = most.max().expect("the requirement is formed");
            assert!(most > depth, "{depth} deep in {most} nodes");
            most
        });
        five_fold(combined, &formed);
    }
}
