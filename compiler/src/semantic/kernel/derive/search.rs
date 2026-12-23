//! DER-1 step 4, the decision: whether a problem is refuted by trying the
//! cases of its open items, trials nested at most [`TRIAL_LEVELS`] deep.
//!
//! A set of literals settles by what follows from it with no case assumed:
//! the theory step finds it contradictory; an instance's premise the theory
//! step finds entailed is added, and the negation of one it finds
//! contradictory; an instance whose premises are all among the literals
//! adds its conclusions; a case one of whose literals the solutions fix
//! false, or whose negation is among the literals, is dropped, and an item
//! left with one case adds it; and a near join's choice is probed, each of
//! its cases against the literals by the theory step alone. A set is
//! refuted at level 0 where settling refutes it. At level n + 1 each open
//! item's cases are tried as well, a case refuted at level n together with
//! the literals being dropped as a fixed one is.
//!
//! The items are a choice that is no join's (a definition by cases, a
//! combination's ways to hold), an instance's conclusion (its premises all
//! holding with it, or one of them failing), an exclusion over its gaps, an
//! inclusion over its members, a disequality as `<` and `>`, and two reads
//! of one version whose subscripts neither agree nor are held apart. An
//! instance under a join's condition takes part only once that condition is
//! entailed. Every step only adds literals, and what lets it add or drop
//! stays true as literals are added, so neither the order of the steps nor
//! a further literal takes a refutation away.
//!
//! Two things answer sooner and change no answer. Before the trials of a
//! level, one branch is followed down, the first case that settles taken at
//! each item: a set with no open item that is not refuted at level 0 is
//! refuted at no level, and nor is any set it extends. And a contradiction
//! names the trials it rests on, so a case refuted without its own literals
//! refutes the set it was tried against.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use super::super::number::Num;
use super::held::Held;
use super::literal::{AtomId, Lin, Literal, Rel, gaps};
use super::theory::{AtomKind, Tags, TheoryWork};

/// How deeply the trials of cases nest [DER-1].
pub(crate) const TRIAL_LEVELS: u8 = 2;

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
    /// A join's choice, probed and never an item.
    pub(crate) join: Option<JoinChoice>,
}

/// `condition and guards => conclusions`. An instance's rule makes the
/// values it names reached [DER-1]; a fact under a join's condition, or a
/// bypass, names its values only once its condition is entailed, whether its
/// conclusions or the negation of a guard is then added.
#[derive(Clone, Debug)]
pub(crate) struct Rule {
    /// What the joins the fact is under must have taken: asked of the theory
    /// step and never assumed.
    pub(crate) condition: Vec<Literal>,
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
    /// Each named combination's truth value, with the choices that define it.
    pub(crate) named: Vec<(AtomId, Vec<usize>)>,
}

/// What the decision found of a problem.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(not(test), expect(dead_code, reason = "the derivation's tests decide a problem with no goal"))]
pub(crate) enum Verdict {
    /// Refuted within the levels.
    Contradictory,
    /// Not refuted; the joins whose choice settling left undecided, newest
    /// first.
    Open { undecided: Vec<u32> },
}

/// The work one decision did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Work {
    /// Cases of joins' choices, and of other choices before any join is
    /// read, asked of the theory step alone.
    pub(crate) probes: usize,
    pub(crate) decided_by_probes: usize,
    /// Cases of open items tried.
    pub(crate) trials: usize,
    /// Decisions the shortcut proved [`super::shortcut`].
    pub(crate) shortcut: usize,
    pub(crate) theory: TheoryWork,
}

/// The literals a branch holds, with the trials each rests on, over those of
/// the branch it was tried against.
#[derive(Clone, Default)]
struct Known {
    own: HashMap<Literal, Tags>,
    below: Option<Rc<Known>>,
}

impl Known {
    fn get(&self, literal: &Literal) -> Option<&Tags> {
        let mut layer = self;
        loop {
            if let Some(tags) = layer.own.get(literal) {
                return Some(tags);
            }
            layer = layer.below.as_deref()?;
        }
    }
}

#[derive(Clone)]
struct Branch<'p> {
    held: Held<'p>,
    known: Rc<Known>,
    /// The choices a case of which is among the literals or fixed.
    decided: Vec<bool>,
    /// The rules whose conclusions are among the literals or one of whose
    /// guards' negations is.
    closed: Vec<bool>,
    /// The rules whose condition is entailed, with the trials that rests on.
    live: Vec<Option<Tags>>,
    reached: BTreeSet<AtomId>,
}

impl<'p> Branch<'p> {
    /// A branch to try literals in.
    fn child(&self) -> Self {
        let mut child = self.clone();
        child.known = Rc::new(Known {
            own: HashMap::new(),
            below: Some(Rc::clone(&self.known)),
        });
        child
    }

    /// Takes the place of `child`, a child of this branch.
    fn become_child(&mut self, child: Self) {
        let own = child.known.own.clone();
        let mut known = std::mem::take(&mut self.known);
        *self = child;
        // The child's literals lie over these, which no other branch holds
        // once the child's own are taken from it.
        self.known = Rc::default();
        Rc::make_mut(&mut known).own.extend(own);
        self.known = known;
    }

    /// Adds literals that rest on `tags`; `Err` with the trials a
    /// contradiction rests on.
    fn add(&mut self, literals: &[Literal], tags: &Tags, work: &mut Work) -> Result<(), Tags> {
        self.add_all(&[(literals, tags.clone())], work)
    }

    /// Adds several sets of literals, each resting on its own trials, in one
    /// theory step. The values a literal names are reached whether or not it
    /// was held, so that what is near rests on the literals alone and not on
    /// the order they came in.
    fn add_all(&mut self, sets: &[(&[Literal], Tags)], work: &mut Work) -> Result<(), Tags> {
        let mut new = Vec::new();
        for (literals, tags) in sets {
            for literal in *literals {
                self.reached.extend(literal.atoms());
                if self.known.get(literal).is_none() {
                    Rc::make_mut(&mut self.known).own.insert(literal.clone(), tags.clone());
                    new.push((literal, tags));
                }
            }
        }
        if new.is_empty() {
            return Ok(());
        }
        match self.held.add(new, &mut work.theory) {
            Some(core) => Err(core),
            None => Ok(()),
        }
    }

    /// Whether `literal` is among the literals or fixed by the solutions, or
    /// its negation is: whether it holds, with the trials that rests on.
    fn truth(&self, literal: &Literal) -> Option<(bool, Tags)> {
        if let Some(tags) = self.known.get(literal) {
            return Some((true, tags.clone()));
        }
        if let Some(fixed) = self.held.fixes(literal) {
            return Some(fixed);
        }
        self.known.get(&literal.complement()).map(|tags| (false, tags.clone()))
    }

    /// Whether the solutions fix one of `case`'s literals false or its
    /// negation is among the literals, with the trials that rests on.
    fn drops(&self, case: &[Literal]) -> Option<Tags> {
        case.iter().find_map(|literal| match self.truth(literal) {
            Some((false, tags)) => Some(tags),
            _ => None,
        })
    }

    fn holds(&self, case: &[Literal]) -> bool {
        case.iter().all(|literal| matches!(self.truth(literal), Some((true, _))))
    }
}

/// An item to try the cases of, and what it closes.
struct Item {
    source: Source,
    cases: Vec<Vec<Literal>>,
    /// The trials an item that is a literal of the branch rests on.
    tags: Tags,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Source {
    Choice(usize),
    Rule(usize),
    /// An exclusion, a disequality, an inclusion or two reads, which the
    /// literals of its case close.
    Literals,
}

/// What the literals say of one literal.
struct Answer {
    holds: bool,
    tags: Tags,
    /// Whether the theory step found it, and it is not among the literals.
    new: bool,
}

struct Run<'p> {
    problem: &'p Problem,
    work: Work,
    /// Whether two reads of one version are in the problem.
    paired: bool,
    /// The joins' choices, newest first.
    joins: Vec<usize>,
    /// Whether one branch is followed down before the trials of a level.
    follow: bool,
}

impl Problem {
    /// Decides the problem: contradictory, or open, naming each join whose
    /// choice is undecided once the problem is settled [DER-1].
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

    /// Whether the problem is refuted at [`TRIAL_LEVELS`] [DER-1].
    pub(crate) fn contradictory(&self) -> (bool, Work) {
        self.contradictory_within(TRIAL_LEVELS)
    }

    /// Whether the problem is refuted at `level`.
    pub(crate) fn contradictory_within(&self, level: u8) -> (bool, Work) {
        let mut run = self.run();
        let refuted = match run.root() {
            Err(_) => true,
            Ok(mut root) => run.refuted(&mut root, level, 0).is_err(),
        };
        (refuted, run.work)
    }

    /// [`Self::contradictory_within`] with no branch followed down before the
    /// trials.
    #[cfg(test)]
    pub(crate) fn contradictory_trying_all(&self, level: u8) -> bool {
        let mut run = self.run();
        run.follow = false;
        match run.root() {
            Err(_) => true,
            Ok(mut root) => run.refuted(&mut root, level, 0).is_err(),
        }
    }

    /// The joins whose choice is undecided once the problem is settled,
    /// newest first [DER-1].
    pub(crate) fn undecided(&self) -> (Vec<u32>, Work) {
        let mut run = self.run();
        let Ok(mut root) = run.root() else {
            return (Vec::new(), run.work);
        };
        if run.settle(&mut root).is_err() {
            return (Vec::new(), run.work);
        }
        let mut undecided = run
            .joins
            .iter()
            .filter(|index| !root.decided[**index])
            .filter_map(|index| Some(self.choices[*index].join.as_ref()?.join))
            .collect::<Vec<_>>();
        undecided.dedup();
        (undecided, run.work)
    }

    fn run(&self) -> Run<'_> {
        let mut bases = BTreeSet::new();
        let paired = self
            .atoms
            .iter()
            .any(|kind| matches!(kind, AtomKind::Read { base, .. } if !bases.insert(*base)));
        let mut joins = self
            .choices
            .iter()
            .enumerate()
            .filter_map(|(index, choice)| Some((choice.join.as_ref()?, index)))
            .collect::<Vec<_>>();
        joins.sort_by_key(|(join, index)| std::cmp::Reverse((join.order, join.join, *index)));
        Run {
            problem: self,
            work: Work::default(),
            paired,
            joins: joins.into_iter().map(|(_, index)| index).collect(),
            follow: true,
        }
    }
}

impl<'p> Run<'p> {
    /// The given literals with nothing decided, and the atoms the problem's
    /// literals, instances and items name reached; `Err` where the literals
    /// are contradictory.
    fn root(&mut self) -> Result<Branch<'p>, Tags> {
        let problem = self.problem;
        let mut reached = BTreeSet::new();
        // One of these is an open item whoever states it.
        for given in problem
            .given
            .iter()
            .filter(|given| given.reaches || matches!(given.literal.rel, Rel::Ne | Rel::Excluded(_) | Rel::Included(_)))
        {
            reached.extend(given.literal.atoms());
        }
        for rule in problem.rules.iter().filter(|rule| rule.reaches || rule.condition.is_empty()) {
            for literal in rule.guards.iter().chain(&rule.conclusions) {
                reached.extend(literal.atoms());
            }
        }
        for choice in problem.choices.iter().filter(|choice| choice.join.is_none()) {
            for literal in choice.alternatives.iter().flatten() {
                reached.extend(literal.atoms());
            }
        }
        let none = Tags::default();
        let mut held = Held::new(&problem.atoms);
        let literals = problem.given.iter().map(|given| (&given.literal, &none));
        if let Some(core) = held.add(literals, &mut self.work.theory) {
            return Err(core);
        }
        let mut root = Branch {
            held,
            known: Rc::new(Known {
                own: problem.given.iter().map(|given| (given.literal.clone(), Tags::default())).collect(),
                below: None,
            }),
            decided: vec![false; problem.choices.len()],
            closed: vec![false; problem.rules.len()],
            live: problem
                .rules
                .iter()
                .map(|rule| rule.condition.is_empty().then(Tags::default))
                .collect(),
            reached,
        };
        self.reach_pairs(&mut root);
        Ok(root)
    }

    /// Reaches the reads and subscripts of each two reads that the given
    /// literals leave an open item. No literal added opens another, so what
    /// is near does not rest on when it is asked.
    fn reach_pairs(&self, root: &mut Branch<'p>) {
        if !self.paired {
            return;
        }
        let open = self.open_pairs(root, false).into_iter().flat_map(|(left, right)| [left, right]).collect::<BTreeSet<_>>();
        let subscripts_of = |read: AtomId| match self.problem.atoms.get(read as usize) {
            Some(AtomKind::Read { base, subscripts }) => Some((*base, subscripts)),
            _ => None,
        };
        let solved = root.held.solved();
        let at = |read: AtomId| {
            let (base, subscripts) = subscripts_of(read)?;
            Some((base, subscripts.iter().map(|subscript| solved.substituted(subscript).0).collect::<Vec<_>>()))
        };
        // A read at the solved subscripts of one of a pair is one of a pair.
        let places = open.iter().filter_map(|read| at(*read)).collect::<BTreeSet<_>>();
        let mut reached = BTreeSet::new();
        for read in 0..AtomId::try_from(self.problem.atoms.len()).unwrap_or(AtomId::MAX) {
            if at(read).is_some_and(|place| places.contains(&place)) {
                reached.insert(read);
                reached.extend(subscripts_of(read).into_iter().flat_map(|(_, subscripts)| subscripts.iter().flat_map(Lin::atoms)));
            }
        }
        root.reached.extend(reached);
    }

    /// Whether the literals entail `literal` or, where `both`, its negation:
    /// which of the two, with the trials that rests on.
    fn follows(&mut self, branch: &Branch<'p>, literal: &Literal, both: bool) -> Option<Answer> {
        if let Some((holds, tags)) = branch.truth(literal) {
            return Some(Answer { holds, tags, new: false });
        }
        let none = Tags::default();
        let mut because = Tags::default();
        let mut entailed = true;
        for negation in literal.negation() {
            match branch.held.refutes([&negation], &none, &mut self.work.theory) {
                Some(core) => because.union(&core),
                None => {
                    entailed = false;
                    break;
                }
            }
        }
        if entailed {
            return Some(Answer { holds: true, tags: because, new: true });
        }
        if !both {
            return None;
        }
        let tags = branch.held.refutes([literal], &none, &mut self.work.theory)?;
        Some(Answer { holds: false, tags, new: true })
    }

    /// Settles the branch; `Err` with the trials a contradiction rests on.
    fn settle(&mut self, branch: &mut Branch<'p>) -> Result<(), Tags> {
        while self.settle_choices(branch)? || self.settle_rules(branch)? || self.probe_joins(branch)? {}
        Ok(())
    }

    /// Settles the branch where cases are to be tried after: a case of a
    /// choice that is no join's that the theory step alone refutes is then
    /// refuted at every level, so it is dropped before any join is probed. A
    /// goal is often refuted here, with no join read.
    fn settle_trying(&mut self, branch: &mut Branch<'p>) -> Result<(), Tags> {
        while self.settle_choices(branch)? || self.settle_rules(branch)? || self.refute_cases(branch)? {}
        self.settle(branch)
    }

    /// Drops each case of a choice that is no join's that the theory step
    /// finds contradictory with the literals, and adds the one case left of a
    /// choice; whether it added one.
    fn refute_cases(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        let none = Tags::default();
        let mut changed = false;
        for (index, choice) in problem.choices.iter().enumerate() {
            if branch.decided[index] || choice.join.is_some() {
                continue;
            }
            let mut dropped = Tags::default();
            let mut left = None;
            let mut several = false;
            for case in &choice.alternatives {
                self.work.probes += 1;
                let refuted = branch
                    .drops(case)
                    .or_else(|| branch.held.refutes(case, &none, &mut self.work.theory));
                match refuted {
                    Some(tags) => dropped.union(&tags),
                    None if left.is_some() => {
                        several = true;
                        break;
                    }
                    None => left = Some(case),
                }
            }
            if several {
                continue;
            }
            let Some(case) = left else {
                return Err(dropped);
            };
            branch.decided[index] = true;
            branch.add(case, &dropped, &mut self.work)?;
            changed = true;
        }
        Ok(changed)
    }

    /// Adds the one case left of each choice that is no join's; whether it
    /// added one.
    fn settle_choices(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        let mut changed = false;
        for (index, choice) in problem.choices.iter().enumerate() {
            if branch.decided[index] || choice.join.is_some() {
                continue;
            }
            let mut dropped = Tags::default();
            let mut left = None;
            let mut several = false;
            for case in &choice.alternatives {
                match branch.drops(case) {
                    Some(tags) => dropped.union(&tags),
                    None if left.is_some() => {
                        several = true;
                        break;
                    }
                    None => left = Some(case),
                }
            }
            if several {
                branch.decided[index] = choice.alternatives.iter().any(|case| branch.holds(case));
                continue;
            }
            let Some(case) = left else {
                return Err(dropped);
            };
            branch.decided[index] = true;
            branch.add(case, &dropped, &mut self.work)?;
            changed = true;
        }
        Ok(changed)
    }

    /// Adds each guard of an instance that follows from the literals and the
    /// negation of each that contradicts them, and the conclusions of each
    /// instance whose guards all hold; whether it added any.
    fn settle_rules(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        let mut changed = false;
        let mut concluded = Vec::new();
        // The guards the literals leave open, which the instances of one fact
        // share: none is asked again until a literal is added.
        let mut open = HashSet::new();
        'rules: for (index, rule) in problem.rules.iter().enumerate() {
            if branch.closed[index] {
                continue;
            }
            if branch.live[index].is_none() {
                let mut because = Tags::default();
                for literal in &rule.condition {
                    match self.follows(branch, literal, false) {
                        Some(known) if known.holds => because.union(&known.tags),
                        _ => continue 'rules,
                    }
                }
                branch.live[index] = Some(because);
                // It is an open item from here on.
                for literal in rule.guards.iter().chain(&rule.conclusions) {
                    branch.reached.extend(literal.atoms());
                }
            }
            let mut because = branch.live[index].clone().unwrap_or_default();
            let mut all = true;
            for guard in &rule.guards {
                if open.contains(guard) {
                    all = false;
                    continue;
                }
                let Some(known) = self.follows(branch, guard, true) else {
                    open.insert(guard);
                    all = false;
                    continue;
                };
                if known.new {
                    open.clear();
                    let literal = if known.holds { guard.clone() } else { guard.complement() };
                    branch.add(&[literal], &known.tags, &mut self.work)?;
                    changed = true;
                }
                if !known.holds {
                    branch.closed[index] = true;
                    continue 'rules;
                }
                because.union(&known.tags);
            }
            if all {
                branch.closed[index] = true;
                concluded.push((rule.conclusions.as_slice(), because));
                changed = true;
            }
        }
        // The conclusions of one pass in one theory step: one instance's are
        // as many as the parts of its element.
        branch.add_all(&concluded, &mut self.work)?;
        Ok(changed)
    }

    /// Probes the near joins' choices, newest first: adds the first one left
    /// with one case; whether there was one.
    fn probe_joins(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        let none = Tags::default();
        for position in 0..self.joins.len() {
            let index = self.joins[position];
            let choice = &problem.choices[index];
            let Some(join) = &choice.join else {
                continue;
            };
            if branch.decided[index] {
                continue;
            }
            if !join.names.iter().any(|name| branch.reached.contains(name)) {
                continue;
            }
            let mut dropped = Tags::default();
            let mut left = Vec::new();
            for case in &choice.alternatives {
                self.work.probes += 1;
                let refuted = branch
                    .drops(case)
                    .or_else(|| branch.held.refutes(case, &none, &mut self.work.theory));
                match refuted {
                    Some(tags) => dropped.union(&tags),
                    None => left.push(case),
                }
            }
            match left.as_slice() {
                [] => return Err(dropped),
                [case] => {
                    branch.decided[index] = true;
                    self.work.decided_by_probes += 1;
                    branch.add(case, &dropped, &mut self.work)?;
                    return Ok(true);
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// Whether the branch, `depth` trials deep, is refuted at `level`: `Err`
    /// with the trials the contradiction rests on.
    fn refuted(&mut self, branch: &mut Branch<'p>, level: u8, depth: usize) -> Result<(), Tags> {
        if level == 0 {
            return self.settle(branch);
        }
        self.settle_trying(branch)?;
        let mut trying = 1;
        while trying <= level {
            if self.follow && self.has_open_end(branch) {
                return Ok(());
            }
            trying = if self.try_items(branch, trying, depth)? { 1 } else { trying + 1 };
        }
        Ok(())
    }

    /// Tries the cases of each item open in the branch at `level - 1`, and
    /// adds each case that is the last one left; whether it added any.
    fn try_items(&mut self, branch: &mut Branch<'p>, level: u8, depth: usize) -> Result<bool, Tags> {
        let trial = Tags::single(depth);
        let mut changed = false;
        for item in self.items(branch, false) {
            if changed && !Self::open(branch, &item) {
                continue;
            }
            let mut dropped = item.tags.clone();
            let mut resting = item.tags.clone();
            resting.union(&trial);
            let mut left = None;
            let mut several = false;
            for case in &item.cases {
                if let Some(tags) = branch.drops(case) {
                    dropped.union(&tags);
                    continue;
                }
                self.work.trials += 1;
                let mut child = branch.child();
                let tried = child
                    .add(case, &resting, &mut self.work)
                    .and_then(|()| self.refuted(&mut child, level - 1, depth + 1));
                match tried {
                    // Refuted without this case, and so in every one.
                    Err(core) if !core.contains(depth) => return Err(core),
                    Err(core) => dropped.union(&core.without(depth)),
                    Ok(()) if left.is_some() => {
                        several = true;
                        break;
                    }
                    Ok(()) => left = Some(case),
                }
            }
            if several {
                continue;
            }
            let Some(case) = left else {
                return Err(dropped);
            };
            if let Source::Choice(index) = item.source {
                branch.decided[index] = true;
            }
            branch.add(case, &dropped, &mut self.work)?;
            self.settle(branch)?;
            changed = true;
        }
        Ok(changed)
    }

    /// Follows one branch down from `branch`, which is settled, taking at
    /// each open item the first case that settles: whether it ends at a
    /// branch with no open item, which no level refutes.
    fn has_open_end(&mut self, branch: &Branch<'p>) -> bool {
        let none = Tags::default();
        let mut at = branch.child();
        'items: loop {
            let Some(item) = self.items(&at, true).pop() else {
                return true;
            };
            for case in &item.cases {
                if at.drops(case).is_some() {
                    continue;
                }
                self.work.trials += 1;
                let mut child = at.child();
                if child.add(case, &none, &mut self.work).and_then(|()| self.settle(&mut child)).is_ok() {
                    at.become_child(child);
                    continue 'items;
                }
            }
            return false;
        }
    }

    fn open(branch: &Branch<'p>, item: &Item) -> bool {
        match item.source {
            Source::Choice(index) => !branch.decided[index],
            Source::Rule(index) => !branch.closed[index],
            Source::Literals => !item.cases.iter().any(|case| branch.holds(case)),
        }
    }

    /// The items open in the branch, or the first alone.
    fn items(&self, branch: &Branch<'p>, first: bool) -> Vec<Item> {
        let problem = self.problem;
        let mut items = Vec::new();
        for (index, choice) in problem.choices.iter().enumerate() {
            if choice.join.is_none() && !branch.decided[index] {
                items.push(Item {
                    source: Source::Choice(index),
                    cases: choice.alternatives.clone(),
                    tags: Tags::default(),
                });
                if first {
                    return items;
                }
            }
        }
        for exclusion in branch.held.exclusions() {
            if exclusion.solved.is_constant() {
                continue;
            }
            let lin = &exclusion.literal.lin;
            let item = Item {
                source: Source::Literals,
                cases: match &exclusion.literal.rel {
                    Rel::Excluded(set) => gaps(lin, set),
                    _ => vec![
                        vec![Literal::below(lin, &Lin::default())],
                        vec![Literal::below(&Lin::default(), lin)],
                    ],
                },
                tags: exclusion.tags.clone(),
            };
            if Self::open(branch, &item) {
                items.push(item);
                if first {
                    return items;
                }
            }
        }
        // Several values left to an expression, as where an excluding premise
        // fails.
        for (literal, tags) in branch.held.inclusions() {
            let Rel::Included(set) = &literal.rel else {
                continue;
            };
            let item = Item {
                source: Source::Literals,
                cases: set
                    .iter()
                    .map(|member| vec![Literal::equal(&literal.lin, &Lin::constant(member.clone()))])
                    .collect(),
                tags: tags.clone(),
            };
            if Self::open(branch, &item) {
                items.push(item);
                if first {
                    return items;
                }
            }
        }
        for (index, rule) in problem.rules.iter().enumerate() {
            if let Some(tags) = &branch.live[index]
                && !branch.closed[index]
                && !rule.guards.is_empty()
            {
                let mut cases = vec![rule.guards.iter().chain(&rule.conclusions).cloned().collect::<Vec<_>>()];
                cases.extend(rule.guards.iter().flat_map(Literal::negation).map(|failed| vec![failed]));
                items.push(Item {
                    source: Source::Rule(index),
                    cases,
                    tags: tags.clone(),
                });
                if first {
                    return items;
                }
            }
        }
        if self.paired {
            for (left, right) in self.open_pairs(branch, first) {
                items.extend(self.pair(branch, left, right));
            }
        }
        items
    }

    /// The item of two reads of one version: equal, or apart at one of the
    /// positions where their subscripts do not agree at every solution. That
    /// they agree at the others rests on the solutions' trials.
    fn pair(&self, branch: &Branch<'p>, left: AtomId, right: AtomId) -> Option<Item> {
        let (AtomKind::Read { subscripts: left, .. }, AtomKind::Read { subscripts: right, .. }) =
            (self.problem.atoms.get(left as usize)?, self.problem.atoms.get(right as usize)?)
        else {
            return None;
        };
        let mut equal = Vec::new();
        let mut apart = Vec::new();
        let mut tags = Tags::default();
        for (left, right) in left.iter().zip(right) {
            let literal = Literal::equal(left, right);
            let (difference, used) = branch.held.solved().substituted(&literal.lin);
            if difference.is_constant() && difference.constant.is_zero() {
                tags.union(&used);
            } else {
                apart.push(vec![Literal::unequal(left, right)]);
                equal.push(literal);
            }
        }
        let mut cases = vec![equal];
        cases.extend(apart);
        Some(Item {
            source: Source::Literals,
            cases,
            tags,
        })
    }

    /// Each two reads of one version whose solved subscripts differ and are
    /// held apart at no position, or the first two alone [DER-1]: a position
    /// is held apart when its difference is constant, or is up to sign the
    /// difference of the two sides of a disequality or a strict comparison
    /// among the literals. Reads at equal solved subscripts count once.
    fn open_pairs(&self, branch: &Branch<'p>, first: bool) -> Vec<(AtomId, AtomId)> {
        let solved = branch.held.solved();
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
        // A bound `e <= 0` is the strict comparison `e - 1 < 0`, whose sides
        // differ by `e - 1`.
        let separated = branch
            .held
            .exclusions()
            .filter(|exclusion| exclusion.literal.rel == Rel::Ne)
            .map(|exclusion| exclusion.solved.up_to_sign())
            .chain(
                branch
                    .held
                    .bounds()
                    .map(|bound| solved.substituted(&bound.plus_constant(&Num::from(-1_i128))).0.up_to_sign()),
            )
            .collect::<BTreeSet<_>>();
        for classes in by_base.values() {
            for (position, (left, left_read)) in classes.iter().enumerate() {
                for (right, right_read) in &classes[position + 1..] {
                    if left.len() != right.len() {
                        continue;
                    }
                    let held_apart = left.iter().zip(right).any(|(left, right)| {
                        let difference = left.minus(right);
                        left != right && (difference.is_constant() || separated.contains(&difference.up_to_sign()))
                    });
                    if !held_apart {
                        pairs.push((*left_read, *right_read));
                        if first {
                            return pairs;
                        }
                    }
                }
            }
        }
        pairs
    }
}
