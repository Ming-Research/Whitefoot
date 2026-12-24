//! DER-1 step 4, the decision: whether every branch of a problem is
//! contradictory.
//!
//! Saturation runs at every branch: a rule whose premises the literals
//! entail asserts its conclusions, a premise being entailed when the
//! literals with each of its negations are contradictory; a choice with one
//! alternative the theory leaves consistent asserts it. A join's choice is
//! probed this way only while it is near, newest join first, and is never
//! split: it is near when a value it names, the one it defines or one its
//! inputs' facts name, is reached. A branch reaches the values named by a
//! literal that is no join's bound and no type's range, by an instance, by
//! every alternative of a choice that is no join's, by a case probing or a
//! fired rule has added, and by the two reads of each pair of reads open in
//! it or in a branch it was split from, with their subscripts' values; of
//! the reads of one version at equal solved subscripts, one is paired and
//! counted. Values are compared as atoms, and the reached values only grow
//! along a branch. Probing repeats until nothing changes. A branch
//! saturation leaves open is split on an open item into all of its cases: a
//! choice that is no join's (a definition of a written version, a truth
//! combination), two reads of one version whose subscripts neither agree nor
//! are held apart, an exclusion over its gaps, an inclusion over its
//! members, a disequality as `<` and `>`. Every split covers its item's
//! cases, the theory only grows with the literals and the reached values
//! only grow, so the verdict does not depend on the order of splits and
//! probes.
//!
//! A branch refuted without its own split's case refutes the split's other
//! branches too, which are not tried (backjumping, as the range judgment's
//! solver does); by the order independence above, the verdict is the full
//! case analysis's.

use std::collections::{BTreeMap, BTreeSet};

use super::literal::{AtomId, Lin, Literal, Rel, gaps};
use super::super::number::Num;
use super::theory::{AtomKind, Tags, Theory, TheoryWork, Unit};

/// A join's choice: which input the join took.
#[derive(Clone, Debug)]
pub(crate) struct JoinChoice {
    /// The join's block.
    pub(crate) join: u32,
    /// The join's place in the function's order: a greater one is newer.
    pub(crate) order: usize,
    /// The values the choice names: the value it defines and the values its
    /// inputs' facts name.
    pub(crate) names: Vec<AtomId>,
}

/// At least one alternative, a conjunction of literals, holds.
#[derive(Clone, Debug)]
pub(crate) struct Choice {
    pub(crate) alternatives: Vec<Vec<Literal>>,
    /// A join's choice, probed and never split.
    pub(crate) join: Option<JoinChoice>,
}

/// `guards => conclusions`. An instance's rule makes the values it names
/// reached [DER-1]; a fact under a join's condition, or a bypass, names its
/// values only once its guards are entailed and it asserts its conclusions.
#[derive(Clone, Debug)]
pub(crate) struct Rule {
    pub(crate) guards: Vec<Literal>,
    pub(crate) conclusions: Vec<Literal>,
    pub(crate) reaches: bool,
}

/// A literal of the problem, and whether it makes the values it names
/// reached: a join's bound and a type's range do not.
#[derive(Clone, Debug)]
pub(crate) struct Given {
    pub(crate) literal: Literal,
    pub(crate) reaches: bool,
}

/// One finite problem.
#[derive(Clone, Debug, Default)]
pub(crate) struct Problem {
    pub(crate) atoms: Vec<AtomKind>,
    pub(crate) given: Vec<Given>,
    pub(crate) choices: Vec<Choice>,
    pub(crate) rules: Vec<Rule>,
}

/// What the decision found of a problem.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(not(test), expect(dead_code, reason = "the derivation's tests decide a problem with no goal"))]
pub(crate) enum Verdict {
    /// Every branch is contradictory.
    Contradictory,
    /// Some branch stays consistent; the joins whose choice the root's
    /// probing left undecided, newest first.
    Open { undecided: Vec<u32> },
}

/// The work one decision did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Work {
    pub(crate) probes_root: usize,
    pub(crate) probes_below: usize,
    pub(crate) decided_by_probes: usize,
    pub(crate) splits: usize,
    /// The cases of splits examined; one a backjump skips is not.
    pub(crate) cases: usize,
    /// Decisions the shortcut proved [`super::shortcut`].
    pub(crate) shortcut: usize,
    pub(crate) theory: TheoryWork,
}

enum Outcome {
    Refuted(Tags),
    Open,
}

/// What read congruence asks of one branch.
enum ReadPair {
    /// Disequalities the units force, not yet among them.
    Derived(Vec<Unit>),
    /// Two reads that may be one element: equal, or apart at one differing
    /// position.
    Split { equal: Vec<Literal>, apart: Vec<Literal> },
    /// Every pair is identical or held apart.
    Settled,
}

#[derive(Clone)]
struct Branch {
    units: Vec<Unit>,
    decided: Vec<bool>,
    fired: Vec<bool>,
    reached: BTreeSet<AtomId>,
}

/// One case of a split: the units it adds, and the position of the unit it
/// replaces where it splits a literal.
type Case = (Vec<Unit>, Option<usize>);

struct Run<'p> {
    problem: &'p Problem,
    theory: Theory<'p>,
    work: Work,
    /// Whether two reads of one version are in the problem.
    paired: bool,
}

impl Problem {
    /// Decides the problem: contradictory in every branch, or open, naming
    /// each join whose choice is undecided once the root is probed [DER-1].
    #[cfg_attr(not(test), expect(dead_code, reason = "the derivation's tests decide a problem with no goal"))]
    pub(crate) fn decide(&self) -> (Verdict, Work) {
        let (contradictory, mut work) = self.contradictory();
        if contradictory {
            return (Verdict::Contradictory, work);
        }
        let (undecided, more) = self.undecided();
        work = super::add(work, more);
        (Verdict::Open { undecided }, work)
    }

    /// Whether the problem is contradictory in every branch [DER-1].
    pub(crate) fn contradictory(&self) -> (bool, Work) {
        let mut run = self.run();
        let outcome = run.search(self.root(), 0);
        (matches!(outcome, Outcome::Refuted(_)), run.work)
    }

    /// The joins whose choice is undecided once the problem's root is
    /// probed, newest first [DER-1]: at the root only a join's choice is
    /// probed, and every other open item waits for a split. The search
    /// probes those too, which a split's other cases being contradictory
    /// makes the same branch, so the root it reaches may decide more joins.
    pub(crate) fn undecided(&self) -> (Vec<u32>, Work) {
        let mut run = self.run();
        let mut root = self.root();
        if run.saturate(&mut root, 0, false).is_some() {
            return (Vec::new(), run.work);
        }
        let mut undecided = self
            .choices
            .iter()
            .enumerate()
            .filter_map(|(index, choice)| {
                let join = choice.join.as_ref()?;
                (!root.decided[index]).then_some((join.order, join.join))
            })
            .collect::<Vec<_>>();
        undecided.sort_by(|left, right| right.cmp(left));
        undecided.dedup();
        (undecided.into_iter().map(|(_, join)| join).collect(), run.work)
    }

    fn run(&self) -> Run<'_> {
        let mut bases = BTreeSet::new();
        let paired = self
            .atoms
            .iter()
            .any(|kind| matches!(kind, AtomKind::Read { base, .. } if !bases.insert(*base)));
        Run {
            problem: self,
            theory: Theory { atoms: &self.atoms },
            work: Work::default(),
            paired,
        }
    }

    /// The root branch: the given literals, nothing decided or fired, and
    /// the atoms its literals, rules and open items name reached.
    fn root(&self) -> Branch {
        let mut reached = BTreeSet::new();
        for given in &self.given {
            if given.reaches {
                reached.extend(given.literal.atoms());
            }
        }
        for rule in self.rules.iter().filter(|rule| rule.reaches) {
            for literal in rule.guards.iter().chain(&rule.conclusions) {
                reached.extend(literal.atoms());
            }
        }
        for choice in &self.choices {
            if choice.join.is_none() {
                for literal in choice.alternatives.iter().flatten() {
                    reached.extend(literal.atoms());
                }
            }
        }
        Branch {
            units: self.given.iter().map(|given| Unit::given(given.literal.clone())).collect(),
            decided: vec![false; self.choices.len()],
            fired: vec![false; self.rules.len()],
            reached,
        }
    }
}

impl Run<'_> {
    fn contradiction(&mut self, units: &[Unit]) -> Option<Tags> {
        self.theory.contradiction(units, &mut self.work.theory)
    }

    fn count_probe(&mut self, depth: usize) {
        if depth == 0 {
            self.work.probes_root += 1;
        } else {
            self.work.probes_below += 1;
        }
    }

    /// The choices' order of probing: every choice that is no join's in the
    /// problem's order, whose cases an obligation's negation and the facts
    /// state, then each join's choice newest first. The order changes the
    /// work, not the outcome [DER-1].
    fn probe_order(&self) -> Vec<usize> {
        let mut joins = Vec::new();
        let mut others = Vec::new();
        for (index, choice) in self.problem.choices.iter().enumerate() {
            match &choice.join {
                Some(join) => joins.push((join.order, index)),
                None => others.push(index),
            }
        }
        joins.sort_by(|left, right| right.cmp(left));
        others.into_iter().chain(joins.into_iter().map(|(_, index)| index)).collect()
    }

    fn near(choice: &Choice, reached: &BTreeSet<AtomId>) -> bool {
        match &choice.join {
            None => true,
            Some(join) => join.names.iter().any(|name| reached.contains(name)),
        }
    }

    /// Saturates the branch: `Some` with the splits a refutation rests on.
    /// With `others`, a choice that is no join's is probed as well, which
    /// adds only a case a split would leave alone uncontradicted.
    fn saturate(&mut self, branch: &mut Branch, depth: usize, others: bool) -> Option<Tags> {
        let problem = self.problem;
        let order = self.probe_order();
        // A guard entailed once stays so, since the units only grow here, and
        // the instances of one clause share their guards.
        let mut entailed = BTreeMap::new();
        loop {
            if let Some(core) = self.contradiction(&branch.units) {
                return Some(core);
            }
            // Two reads an open item pairs name their values for the
            // nearness of a join.
            if self.paired {
                let solved = self.theory.solve(&branch.units);
                for (first, second) in self.open_pairs(&branch.units, &solved) {
                    for read in [first, second] {
                        branch.reached.insert(read);
                        if let Some(AtomKind::Read { subscripts, .. }) = problem.atoms.get(read as usize) {
                            branch.reached.extend(subscripts.iter().flat_map(Lin::atoms));
                        }
                    }
                }
            }
            let mut changed = false;
            for &index in &order {
                if branch.decided[index]
                    || (!others && problem.choices[index].join.is_none())
                    || !Self::near(&problem.choices[index], &branch.reached)
                {
                    continue;
                }
                let choice = &problem.choices[index];
                let mut open = Vec::new();
                let mut excluded = Tags::default();
                for alternative in &choice.alternatives {
                    let mut with = branch.units.clone();
                    with.extend(Unit::resting_on(alternative, &Tags::single(depth)));
                    self.count_probe(depth);
                    match self.contradiction(&with) {
                        Some(core) => excluded.union(&core.without(depth)),
                        None => open.push(alternative),
                    }
                }
                match open.as_slice() {
                    [] => return Some(excluded),
                    [only] => {
                        branch.units.extend(Unit::resting_on(only, &excluded));
                        for literal in *only {
                            branch.reached.extend(literal.atoms());
                        }
                        branch.decided[index] = true;
                        if choice.join.is_some() {
                            self.work.decided_by_probes += 1;
                        }
                        changed = true;
                        // A case probing added may make a newer join near.
                        // A definition's case goes to the choices after it
                        // in the same pass, so a chain of definitions, each
                        // opened after the one that names it, is decided in
                        // one.
                        if choice.join.is_some() {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if changed {
                continue;
            }
            for index in 0..problem.rules.len() {
                if branch.fired[index] {
                    continue;
                }
                let rule = &problem.rules[index];
                if let Some(because) = self.entailment(&branch.units, &rule.guards, depth, &mut entailed) {
                    branch.units.extend(Unit::resting_on(&rule.conclusions, &because));
                    for literal in &rule.conclusions {
                        branch.reached.extend(literal.atoms());
                    }
                    branch.fired[index] = true;
                    changed = true;
                }
            }
            if !changed {
                return None;
            }
        }
    }

    /// The splits the units' entailment of every guard rests on, or `None`
    /// when one guard is not entailed. `entailed` keeps each guard found
    /// entailed by some of the units, with its splits. The units are
    /// consistent, so a comparison of constants is entailed where it is true.
    fn entailment<'g>(
        &mut self,
        units: &[Unit],
        guards: &'g [Literal],
        depth: usize,
        entailed: &mut BTreeMap<&'g Literal, Tags>,
    ) -> Option<Tags> {
        let mut because = Tags::default();
        for guard in guards {
            match guard.constant_truth() {
                Some(true) => continue,
                Some(false) => return None,
                None => {}
            }
            if let Some(known) = entailed.get(guard) {
                because.union(known);
                continue;
            }
            let mut rests = Tags::default();
            for negation in guard.negation() {
                let mut with = units.to_vec();
                with.push(Unit {
                    literal: negation,
                    tags: Tags::single(depth),
                });
                let core = self.contradiction(&with)?;
                rests.union(&core.without(depth));
            }
            because.union(&rests);
            entailed.insert(guard, rests);
        }
        Some(because)
    }

    fn search(&mut self, mut branch: Branch, depth: usize) -> Outcome {
        let problem = self.problem;
        if let Some(core) = self.saturate(&mut branch, depth, true) {
            return Outcome::Refuted(core);
        }
        // A choice that is no join's.
        if let Some(index) = (0..problem.choices.len())
            .find(|index| !branch.decided[*index] && problem.choices[*index].join.is_none())
        {
            branch.decided[index] = true;
            let cases = self.choice_cases(index, depth);
            return self.split(&branch, cases, depth);
        }
        let solved = self.theory.solve(&branch.units);
        match self.open_read_pair(&branch.units, &solved, depth) {
            ReadPair::Derived(derived) => {
                branch.units.extend(derived);
                return self.search(branch, depth);
            }
            ReadPair::Split { equal, apart } => {
                let cases = pair_cases(&equal, apart, depth);
                return self.split(&branch, cases, depth);
            }
            ReadPair::Settled => {}
        }
        if let Some(cases) = branch
            .units
            .iter()
            .enumerate()
            .find_map(|(position, unit)| literal_cases(position, unit, &solved, depth))
        {
            return self.split(&branch, cases, depth);
        }
        Outcome::Open
    }

    /// The cases of the choice at `index`, one for each alternative.
    fn choice_cases(&self, index: usize, depth: usize) -> Vec<Case> {
        let tags = Tags::single(depth);
        self.problem.choices[index]
            .alternatives
            .iter()
            .map(|alternative| (Unit::resting_on(alternative, &tags).collect::<Vec<_>>(), None))
            .collect()
    }

    /// The branch a case makes of `branch`.
    fn case_branch(branch: &Branch, (case, replaces): Case) -> Branch {
        let mut units = branch.units.clone();
        if let Some(position) = replaces {
            units.remove(position);
        }
        let mut reached = branch.reached.clone();
        for unit in &case {
            reached.extend(unit.literal.atoms());
        }
        units.extend(case);
        Branch {
            units,
            decided: branch.decided.clone(),
            fired: branch.fired.clone(),
            reached,
        }
    }

    /// Tries each case of the split at `depth` in order, each in place of
    /// the unit at its position where it names one.
    fn split(&mut self, branch: &Branch, cases: Vec<(Vec<Unit>, Option<usize>)>, depth: usize) -> Outcome {
        self.work.splits += 1;
        let mut core = Tags::default();
        for case in cases {
            self.work.cases += 1;
            let next = Self::case_branch(branch, case);
            let refuted = match self.contradiction(&next.units) {
                Some(why) => why,
                None => match self.search(next, depth + 1) {
                    Outcome::Refuted(why) => why,
                    Outcome::Open => return Outcome::Open,
                },
            };
            if !refuted.contains(depth) {
                return Outcome::Refuted(refuted);
            }
            core.union(&refuted.without(depth));
        }
        Outcome::Refuted(core)
    }

    /// Read congruence's question about the reads of one version: two
    /// reads whose solved subscripts differ are held apart at a position
    /// whose difference is constant or a disequality or strict comparison
    /// of the units states; of the pairs not held apart, each the units
    /// force apart at its only differing position gives that disequality,
    /// and failing those the first pair is split.
    fn open_read_pair(&mut self, units: &[Unit], solved: &super::theory::Solved, depth: usize) -> ReadPair {
        let problem = self.problem;
        let mut derived = Vec::new();
        let mut split = None;
        for (first, second) in self.open_pairs(units, solved) {
            let (
                Some(AtomKind::Read {
                    subscripts: first_subscripts,
                    ..
                }),
                Some(AtomKind::Read {
                    subscripts: second_subscripts,
                    ..
                }),
            ) = (problem.atoms.get(first as usize), problem.atoms.get(second as usize))
            else {
                continue;
            };
            let (equal, apart) = pair_literals(first_subscripts, second_subscripts, solved);
            let mut with = units.to_vec();
            with.extend(Unit::resting_on(&equal, &Tags::single(depth)));
            match (self.contradiction(&with), apart.as_slice()) {
                (Some(core), [single]) => derived.push(Unit {
                    literal: single.clone(),
                    tags: core.without(depth),
                }),
                _ => {
                    if split.is_none() {
                        split = Some(ReadPair::Split { equal, apart });
                    }
                }
            }
        }
        if !derived.is_empty() {
            return ReadPair::Derived(derived);
        }
        split.unwrap_or(ReadPair::Settled)
    }

    /// The open items of read congruence [DER-1]: each two reads of one
    /// version whose solved subscripts differ and are held apart at no
    /// position, a position being held apart when its difference is
    /// constant, or is up to sign the difference of the two sides of a
    /// disequality or a strict comparison of the units. Reads at equal
    /// solved subscripts count once.
    fn open_pairs(&self, units: &[Unit], solved: &super::theory::Solved) -> Vec<(AtomId, AtomId)> {
        let mut by_base: BTreeMap<u32, Vec<(Vec<Lin>, AtomId)>> = BTreeMap::new();
        for (index, kind) in self.problem.atoms.iter().enumerate() {
            let AtomKind::Read { base, subscripts } = kind else {
                continue;
            };
            let reduced = subscripts
                .iter()
                .map(|subscript| solved.substituted(subscript).0)
                .collect::<Vec<_>>();
            let classes = by_base.entry(*base).or_default();
            if !classes.iter().any(|(tuple, _)| *tuple == reduced) {
                classes.push((reduced, AtomId::try_from(index).unwrap_or(AtomId::MAX)));
            }
        }
        let mut pairs = Vec::new();
        if by_base.values().all(|classes| classes.len() < 2) {
            return pairs;
        }
        let mut separated = BTreeSet::new();
        for unit in units {
            let literal = &unit.literal;
            // A disequality `e != 0` holds e's two sides apart, and a bound
            // `e <= 0` is the strict comparison `e - 1 < 0`, whose sides
            // differ by `e - 1`.
            let difference = match literal.rel {
                Rel::Ne => literal.lin.clone(),
                Rel::Le => literal.lin.plus_constant(&Num::from(-1_i128)),
                _ => continue,
            };
            separated.insert(solved.substituted(&difference).0.up_to_sign());
        }
        for classes in by_base.values() {
            for (position, (first, first_read)) in classes.iter().enumerate() {
                for (second, second_read) in &classes[position + 1..] {
                    if first.len() != second.len() {
                        continue;
                    }
                    let held_apart = first.iter().zip(second).any(|(left, right)| {
                        let difference = left.minus(right);
                        left != right && (difference.is_constant() || separated.contains(&difference.up_to_sign()))
                    });
                    if !held_apart {
                        pairs.push((*first_read, *second_read));
                    }
                }
            }
        }
        pairs
    }
}

/// What keeps two reads one element, and each way of holding them apart, over
/// the positions their solved subscripts differ at.
fn pair_literals(first: &[Lin], second: &[Lin], solved: &super::theory::Solved) -> (Vec<Literal>, Vec<Literal>) {
    let differing = first
        .iter()
        .zip(second)
        .enumerate()
        .filter(|(_, (left, right))| solved.substituted(left).0 != solved.substituted(right).0)
        .map(|(index, _)| index)
        .collect::<Vec<_>>();
    let equal = differing
        .iter()
        .map(|index| Literal::equal(&first[*index], &second[*index]))
        .collect();
    let apart = differing
        .iter()
        .map(|index| Literal::unequal(&first[*index], &second[*index]))
        .collect();
    (equal, apart)
}

/// The cases of a split on two reads that may be one element.
fn pair_cases(equal: &[Literal], apart: Vec<Literal>, depth: usize) -> Vec<Case> {
    let tags = Tags::single(depth);
    let mut cases = vec![(Unit::resting_on(equal, &tags).collect::<Vec<_>>(), None)];
    for literal in apart {
        cases.push((vec![Unit { literal, tags: tags.clone() }], None));
    }
    cases
}

/// The cases of a split on the unit at `position`, where it is an open
/// exclusion, inclusion or disequality.
fn literal_cases(position: usize, unit: &Unit, solved: &super::theory::Solved, depth: usize) -> Option<Vec<Case>> {
    let literal = &unit.literal;
    let (value, _) = solved.substituted(&literal.lin);
    if value.is_constant() {
        return None;
    }
    let mut tags = unit.tags.clone();
    tags.insert(depth);
    let alternatives: Vec<Vec<Literal>> = match &literal.rel {
        Rel::Excluded(set) => gaps(&literal.lin, set),
        Rel::Included(set) => set
            .iter()
            .map(|member| vec![Literal::equal(&literal.lin, &Lin::constant(member.clone()))])
            .collect(),
        Rel::Ne => vec![
            vec![Literal::below(&literal.lin, &Lin::default())],
            vec![Literal::below(&Lin::default(), &literal.lin)],
        ],
        Rel::Le | Rel::Eq | Rel::Domain { .. } => return None,
    };
    Some(
        alternatives
            .into_iter()
            .map(|alternative| (Unit::resting_on(&alternative, &tags).collect::<Vec<_>>(), Some(position)))
            .collect(),
    )
}

#[cfg(test)]
mod bounded;
