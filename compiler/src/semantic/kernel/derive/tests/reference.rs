//! A second decision of a finite problem, written from the sentences of
//! DER-1 step 4 and nothing else: a set is a list of literals, every
//! question is the theory step asked of the whole list, and nothing is kept
//! from one question to the next. It knows no trial a contradiction rests
//! on, no integer point and no closed item. The checker's decision is
//! compared with it at each level on generated problems whose instances
//! share premises and stand under joins' conditions.

use std::collections::BTreeSet;

use crate::semantic::kernel::derive::literal::{AtomId, Lin, Literal, Rel, gaps};
use crate::semantic::kernel::derive::search::{Choice, Problem, Rule, Verdict};
use crate::semantic::kernel::derive::theory::{AtomKind, Theory, TheoryWork, Unit};

use super::properties::{literals, nested_atoms, problem_over};
use super::{Stream, c};

/// A set of literals, the values a join's choice is near through, the
/// instances that take part and the joins left with one case.
#[derive(Clone)]
struct Set {
    literals: Vec<Literal>,
    reached: BTreeSet<AtomId>,
    live: Vec<bool>,
    joined: Vec<bool>,
}

struct Reference<'p> {
    problem: &'p Problem,
    /// The cases of each two reads the problem's own literals leave open.
    pairs: Vec<Vec<Vec<Literal>>>,
}

impl<'p> Reference<'p> {
    fn units(literals: &[Literal]) -> Vec<Unit> {
        literals.iter().cloned().map(Unit::given).collect()
    }

    /// Whether the theory step finds the literals with `more` contradictory.
    fn clash(&self, set: &Set, more: &[Literal]) -> bool {
        let mut literals = set.literals.clone();
        literals.extend(more.iter().cloned());
        Theory {
            atoms: &self.problem.atoms,
        }
        .contradiction(&Self::units(&literals), &mut TheoryWork::default())
        .is_some()
    }

    /// "the literals with each case of its negation being contradictory"
    fn entails(&self, set: &Set, literal: &Literal) -> bool {
        literal
            .negation()
            .into_iter()
            .all(|case| self.clash(set, &[case]))
    }

    fn new(problem: &'p Problem) -> (Self, Set) {
        let given = problem
            .given
            .iter()
            .map(|given| given.literal.clone())
            .collect::<Vec<_>>();
        let mut reached = BTreeSet::new();
        for given in &problem.given {
            if given.reaches
                || matches!(
                    given.literal.rel,
                    Rel::Ne | Rel::Excluded(_) | Rel::Included(_)
                )
            {
                reached.extend(given.literal.names());
            }
        }
        let live = problem
            .rules
            .iter()
            .map(|rule| rule.condition.is_empty())
            .collect::<Vec<_>>();
        for (rule, live) in problem.rules.iter().zip(&live) {
            if *live {
                reached.extend(
                    rule.guards
                        .iter()
                        .chain(&rule.conclusions)
                        .flat_map(Literal::names),
                );
            }
        }
        for choice in problem
            .choices
            .iter()
            .filter(|choice| choice.join.is_none())
        {
            reached.extend(
                choice
                    .alternatives
                    .iter()
                    .flatten()
                    .flat_map(Literal::names),
            );
        }
        let solved = Theory {
            atoms: &problem.atoms,
        }
        .solve(&Self::units(&given));
        let over = |lin: &Lin| solved.substituted(lin).0;
        // The differences "of the two sides of a disequality or a strict
        // comparison": `e <= 0` is `e - 1 < 0`.
        let apart = given
            .iter()
            .filter_map(|literal| match literal.rel {
                Rel::Ne => Some(over(&literal.lin).up_to_sign()),
                Rel::Le => Some(over(&literal.lin.minus(&c(1))).up_to_sign()),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut pairs = Vec::new();
        for (left_read, left) in problem.atoms.iter().enumerate() {
            for (right_read, right) in problem.atoms.iter().enumerate().skip(left_read + 1) {
                let (
                    AtomKind::Read {
                        base,
                        subscripts: left,
                    },
                    AtomKind::Read {
                        base: other,
                        subscripts: right,
                    },
                ) = (left, right)
                else {
                    continue;
                };
                if base != other || left.len() != right.len() {
                    continue;
                }
                let differing = left
                    .iter()
                    .zip(right)
                    .map(|(left, right)| (left, right, over(&left.minus(right))))
                    .filter(|(_, _, difference)| *difference != c(0))
                    .collect::<Vec<_>>();
                let held_apart = differing.iter().any(|(_, _, difference)| {
                    difference.is_constant() || apart.contains(&difference.up_to_sign())
                });
                if differing.is_empty() || held_apart {
                    continue;
                }
                reached.extend([left_read as AtomId, right_read as AtomId]);
                reached.extend(left.iter().chain(right).flat_map(Lin::atoms));
                let mut cases = vec![
                    differing
                        .iter()
                        .map(|(left, right, _)| Literal::equal(left, right))
                        .collect(),
                ];
                cases.extend(
                    differing
                        .iter()
                        .map(|(left, right, _)| vec![Literal::unequal(left, right)]),
                );
                pairs.push(cases);
            }
        }
        let set = Set {
            literals: given,
            reached,
            live,
            joined: vec![false; problem.choices.len()],
        };
        (Self { problem, pairs }, set)
    }

    /// Adds literals; whether one is new.
    fn add(set: &mut Set, literals: &[Literal]) -> bool {
        let mut new = false;
        for literal in literals {
            set.reached.extend(literal.names());
            if !set.literals.contains(literal) {
                set.literals.push(literal.clone());
                new = true;
            }
        }
        new
    }

    /// Whether settling refutes the set.
    fn settle(&self, set: &mut Set) -> bool {
        loop {
            if self.clash(set, &[]) {
                return true;
            }
            let mut changed = false;
            for (index, rule) in self.problem.rules.iter().enumerate() {
                if !set.live[index] {
                    if !rule
                        .condition
                        .iter()
                        .all(|literal| self.entails(set, literal))
                    {
                        continue;
                    }
                    set.live[index] = true;
                    set.reached.extend(
                        rule.guards
                            .iter()
                            .chain(&rule.conclusions)
                            .flat_map(Literal::names),
                    );
                    changed = true;
                }
                for premise in &rule.guards {
                    if self.entails(set, premise) {
                        changed |= Self::add(set, std::slice::from_ref(premise));
                    } else if self.clash(set, std::slice::from_ref(premise)) {
                        changed |= Self::add(set, &[premise.complement()]);
                    }
                }
                if rule
                    .guards
                    .iter()
                    .all(|premise| set.literals.contains(premise))
                {
                    changed |= Self::add(set, &rule.conclusions);
                }
            }
            for (index, choice) in self.problem.choices.iter().enumerate() {
                if let Some(join) = &choice.join
                    && (set.joined[index]
                        || !join.names.iter().any(|name| set.reached.contains(name)))
                {
                    continue;
                }
                let left = choice
                    .alternatives
                    .iter()
                    .filter(|case| !self.clash(set, case))
                    .collect::<Vec<_>>();
                match left.as_slice() {
                    [] => return true,
                    [case] => {
                        changed |=
                            Self::add(set, case) | (choice.join.is_some() && !set.joined[index]);
                        set.joined[index] = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return false;
            }
        }
    }

    fn items(&self, set: &Set) -> Vec<Vec<Vec<Literal>>> {
        let mut items = self.pairs.clone();
        for choice in self
            .problem
            .choices
            .iter()
            .filter(|choice| choice.join.is_none())
        {
            items.push(choice.alternatives.clone());
        }
        for (rule, live) in self.problem.rules.iter().zip(&set.live) {
            if *live && !rule.guards.is_empty() {
                let mut cases = vec![
                    rule.guards
                        .iter()
                        .chain(&rule.conclusions)
                        .cloned()
                        .collect::<Vec<_>>(),
                ];
                cases.extend(
                    rule.guards
                        .iter()
                        .flat_map(Literal::negation)
                        .map(|failing| vec![failing]),
                );
                items.push(cases);
            }
        }
        for literal in &set.literals {
            match &literal.rel {
                Rel::Excluded(members) => items.push(gaps(&literal.lin, members)),
                Rel::Included(members) => items.push(
                    members
                        .iter()
                        .map(|member| {
                            vec![Literal::equal(&literal.lin, &Lin::constant(member.clone()))]
                        })
                        .collect(),
                ),
                Rel::Ne => items.push(vec![
                    vec![Literal::below(&literal.lin, &c(0))],
                    vec![Literal::below(&c(0), &literal.lin)],
                ]),
                _ => {}
            }
        }
        items
    }

    fn refuted(&self, set: &mut Set, level: u8) -> bool {
        loop {
            if self.settle(set) {
                return true;
            }
            if level == 0 {
                return false;
            }
            let mut changed = false;
            for cases in self.items(set) {
                let left = cases
                    .iter()
                    .filter(|case| {
                        let mut with = set.clone();
                        Self::add(&mut with, case);
                        !self.refuted(&mut with, level - 1)
                    })
                    .collect::<Vec<_>>();
                match left.as_slice() {
                    [] => return true,
                    [case] => changed |= Self::add(set, case),
                    _ => {}
                }
            }
            if !changed {
                return false;
            }
        }
    }
}

/// [`problem_over`] with up to three more instances over two shared premises,
/// some under a condition, and one more definition.
fn rich(stream: &mut Stream) -> Problem {
    let atoms = nested_atoms(stream);
    let count = atoms.len();
    let mut problem = problem_over(stream, atoms, true);
    let premises = literals(stream, count, true, 1)
        .into_iter()
        .chain(literals(stream, count, true, 1))
        .collect::<Vec<_>>();
    for _ in 0..stream.next(4) {
        let condition = if stream.next(3) == 0 {
            literals(stream, count, true, 1)
        } else {
            Vec::new()
        };
        let shared = premises[stream.next(2) as usize].clone();
        let guards = match stream.next(4) {
            0 if !condition.is_empty() => Vec::new(),
            1 => premises.clone(),
            2 => vec![shared.complement()],
            _ => vec![shared],
        };
        problem.rules.push(Rule {
            condition,
            under: None,
            guards,
            conclusions: literals(stream, count, true, 2),
        });
    }
    if stream.next(2) == 0 {
        problem.choices.push(Choice {
            alternatives: (0..2 + stream.next(2))
                .map(|_| literals(stream, count, true, 2))
                .collect(),
            join: None,
        });
    }
    problem
}

/// [DER-1] step 4: at each level the checker refutes the problems the specification's sentences
/// refute and no other, and an open outcome names the joins those sentences leave undecided once
/// the problem is settled.
#[test]
fn the_decision_is_the_one_the_specification_s_sentences_give() {
    let mut stream = Stream(0x1749_0002);
    let (mut first, mut open, mut named, mut conditioned) = ([0_usize; 3], 0, 0, 0);
    for _ in 0..400 {
        let problem = rich(&mut stream);
        let (reference, root) = Reference::new(&problem);
        let mut refuted = false;
        for level in 0..=2_u8 {
            let expected = refuted || reference.refuted(&mut root.clone(), level);
            assert_eq!(
                problem.contradictory_within(level).0,
                expected,
                "level {level}: {problem:#?}"
            );
            first[usize::from(level)] += usize::from(expected && !refuted);
            refuted = expected;
        }
        conditioned += usize::from(problem.rules.iter().any(|rule| !rule.condition.is_empty()));
        if refuted {
            continue;
        }
        open += 1;
        let mut settled = root;
        assert!(!reference.settle(&mut settled));
        let mut expected = problem
            .choices
            .iter()
            .zip(&settled.joined)
            .filter(|(_, joined)| !**joined)
            .filter_map(|(choice, _)| Some(choice.join.as_ref()?.join))
            .collect::<Vec<_>>();
        expected.sort_unstable();
        let Verdict::Open { mut undecided } = problem.decide().0 else {
            panic!("refuted at no level: {problem:#?}");
        };
        undecided.sort_unstable();
        named += usize::from(!expected.is_empty());
        assert_eq!(undecided, expected, "{problem:#?}");
    }
    assert!(
        first[0] > 60
            && first[1] > 15
            && first[2] > 0
            && open > 60
            && named > 15
            && conditioned > 60,
        "{first:?} refuted first at each level, {open} open, {named} naming joins, {conditioned} with a condition"
    );
}

/// [`rich`] with conditions that name earlier ones, and most of its instances
/// under one of them. Some alternatives are given, and some instances
/// contradict a given literal, so that conditions decide problems.
fn layered(stream: &mut Stream) -> Problem {
    let mut problem = rich(stream);
    let given = problem
        .given
        .iter()
        .map(|given| given.literal.clone())
        .collect::<Vec<_>>();
    let count = problem.atoms.len();
    for number in 0..1 + stream.next(5) as usize {
        let alternatives = (0..1 + stream.next(3))
            .map(|_| {
                let further = (number > 0 && stream.next(2) == 0)
                    .then(|| stream.next(number as u64) as usize);
                let literal = if stream.next(2) == 0 && !given.is_empty() {
                    given[stream.next(given.len() as u64) as usize].clone()
                } else {
                    literals(stream, count, true, 1).remove(0)
                };
                (literal, further)
            })
            .collect();
        problem.conditions.push(alternatives);
    }
    for rule in &mut problem.rules {
        if stream.next(4) > 0 {
            rule.under = Some(stream.next(problem.conditions.len() as u64) as usize);
            if stream.next(3) == 0 {
                rule.guards.clear();
                rule.conclusions =
                    vec![given[stream.next(given.len() as u64) as usize].complement()];
            }
        }
    }
    problem
}

/// `problem` with an instance for each path of the condition it is under.
fn by_paths(problem: &Problem) -> Problem {
    fn paths(problem: &Problem, under: usize, passed: &[Literal], out: &mut Vec<Vec<Literal>>) {
        for (literal, further) in &problem.conditions[under] {
            let mut passed = passed.to_vec();
            passed.push(literal.clone());
            match further {
                Some(further) => paths(problem, *further, &passed, out),
                None => out.push(passed),
            }
        }
    }
    let mut rules = Vec::new();
    for rule in &problem.rules {
        let mut conditions = Vec::new();
        match rule.under {
            Some(under) => paths(problem, under, &rule.condition, &mut conditions),
            None => conditions.push(rule.condition.clone()),
        }
        rules.extend(conditions.into_iter().map(|condition| Rule {
            condition,
            under: None,
            ..rule.clone()
        }));
    }
    Problem {
        rules,
        conditions: Vec::new(),
        ..problem.clone()
    }
}

/// [DER-1] an instance under a condition that the paths of many joins share
/// takes part exactly where one with the literals of one path does.
#[test]
fn a_shared_condition_holds_where_one_of_its_paths_does() {
    let mut stream = Stream(0x1853_0002);
    let (mut refuted_with, mut open, mut shared) = (0, 0, 0);
    for _ in 0..120 {
        let problem = layered(&mut stream);
        let each = by_paths(&problem);
        let (reference, root) = Reference::new(&each);
        let mut refuted = false;
        for level in 0..=2_u8 {
            refuted = refuted || reference.refuted(&mut root.clone(), level);
            let found = problem.contradictory_within(level).0;
            assert_eq!(
                found,
                each.contradictory_within(level).0,
                "level {level}, by paths: {problem:#?}"
            );
            assert_eq!(
                found, refuted,
                "level {level}, by the sentences: {problem:#?}"
            );
        }
        let without = Problem {
            rules: problem
                .rules
                .iter()
                .filter(|rule| rule.under.is_none())
                .cloned()
                .collect(),
            ..problem.clone()
        };
        refuted_with += usize::from(refuted && !without.contradictory_within(2).0);
        open += usize::from(!refuted);
        shared += usize::from(each.rules.len() > problem.rules.len());
    }
    assert!(
        refuted_with > 5 && open > 20 && shared > 30,
        "{refuted_with} refuted by an instance under a condition, {open} open, {shared} with more paths than instances"
    );
}
