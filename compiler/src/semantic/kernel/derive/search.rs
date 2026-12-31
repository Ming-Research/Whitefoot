//! DER-1 step 4, the decision: whether a problem is refuted by trying the
//! cases of its open items, trials nested at most [`TRIAL_LEVELS`] deep.
//!
//! A set of literals settles by what follows from it with no case assumed:
//! the theory step finds it contradictory; an instance's premise the theory
//! step finds entailed is added, and the negation of one it finds
//! contradictory; an instance whose premises are all among the literals
//! adds its conclusions; and a case of a definition or of a near join's
//! choice is dropped where the theory step finds it contradictory with the
//! literals or one of its literals' negation is among them, the last case
//! left being added. A set is refuted at level 0 where settling refutes it.
//! At level n + 1 each item's cases are tried as well, a case refuted at
//! level n together with the literals being dropped.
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
//! Several checks answer sooner and change no answer. An item is closed, and
//! not tried, once one of its cases holds: that case is refuted only where
//! the set is, and adds nothing. Before the trials of a level, one branch is
//! followed down, the first case that settles taken at each item: a set with
//! no open item that is not refuted at level 0 is refuted at no level, and
//! nor is any set it extends. A contradiction names the trials it rests on,
//! so a case refuted without its own literals refutes the set it was tried
//! against. And integer points at which every literal is true show literals
//! consistent that the theory step then need not be asked of
//! ([`super::points`]). A root point that also satisfies every choice and
//! rule witnesses non-refutation of the whole problem.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use super::super::number::Num;
#[cfg(test)]
use super::super::tallies::{self, Tally};
use super::held::Held;
use super::literal::{AtomId, Lin, Literal, Rel, gaps};
use super::points::{KEPT, Point, Trail};
use super::theory::{AtomKind, Solved, Tags, TheoryWork};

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

/// `condition and guards => conclusions`. A rule makes the values its guards
/// and conclusions name reached once its condition is entailed, so one with
/// no condition from the start [DER-1].
#[derive(Clone, Debug)]
pub(crate) struct Rule {
    /// What the joins the fact is under must have taken, `condition` and
    /// `under`, one of the problem's conditions: asked of the theory step and
    /// never assumed.
    pub(crate) condition: Vec<Literal>,
    pub(crate) under: Option<usize>,
    pub(crate) guards: Vec<Literal>,
    pub(crate) conclusions: Vec<Literal>,
}

impl Rule {
    fn unconditional(&self) -> bool {
        self.condition.is_empty() && self.under.is_none()
    }
}

/// Alternatives, one of which must be entailed: a literal and, with one, the
/// condition of that number among the problem's, which comes before this one.
pub(crate) type Condition = Vec<(Literal, Option<usize>)>;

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
    pub(crate) conditions: Vec<Condition>,
    /// Each named combination's truth value, with the choices that define it.
    pub(crate) named: Vec<(AtomId, Vec<usize>)>,
    /// Whether a literal stands for a value equality of more parts than a
    /// problem holds atoms, which counts as that many [DER-2].
    pub(crate) unlisted: bool,
}

/// What the decision found of a problem.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the derivation's tests decide a problem with no goal"
    )
)]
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
    /// Cases of definitions and of joins' choices asked of the theory step
    /// alone.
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
    /// The problem's conditions that are entailed, with the trials that rests
    /// on.
    entailed: Vec<Option<Tags>>,
    reached: BTreeSet<AtomId>,
    /// Integer points at which every literal is true; `None` where the theory
    /// step is asked everything.
    points: Option<Vec<Rc<Point>>>,
    /// A point at which the inequalities are true, to read others off: the
    /// newest of `points`, or the last there was.
    near: Rc<Point>,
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
                self.reached.extend(literal.names());
                if self.known.get(literal).is_none() {
                    Rc::make_mut(&mut self.known)
                        .own
                        .insert(literal.clone(), tags.clone());
                    new.push((literal, tags));
                }
            }
        }
        if new.is_empty() {
            return Ok(());
        }
        if let Some(points) = &mut self.points {
            let literals = new.iter().map(|(literal, _)| *literal).collect::<Vec<_>>();
            *points = std::mem::take(points)
                .into_iter()
                .filter_map(|point| {
                    if literals
                        .iter()
                        .all(|literal| point.holds(literal) != Some(false))
                    {
                        return Some(point);
                    }
                    self.held
                        .moved(point.as_ref().clone(), &literals)
                        .map(Rc::new)
                })
                .collect();
        }
        let newest = self.points.as_ref().and_then(|points| points.last());
        let consistent = newest.is_some();
        if let Some(newest) = newest {
            self.near = Rc::clone(newest);
        }
        let mut trail = Trail::default();
        let wanted = (self.points.is_some() && !consistent).then_some(&mut trail);
        let asked = wanted.is_some();
        if let Some(core) = self.held.add(new, consistent, wanted, &mut work.theory) {
            return Err(core);
        }
        if asked && let Some(point) = self.held.point(&trail, Rc::make_mut(&mut self.near)) {
            self.keep(Rc::new(point));
        }
        Ok(())
    }

    /// Keeps a point of the literals, in place of the newest where there are
    /// enough. Each is read off the newest, and so says of a premise what that
    /// one said except where it was asked to differ: the first and the last
    /// of a row of questions differ most.
    fn keep(&mut self, point: Rc<Point>) {
        if let Some(points) = &mut self.points
            && !points.contains(&point)
        {
            if points.len() == KEPT {
                points.pop();
            }
            self.near = Rc::clone(&point);
            points.push(point);
        }
    }

    /// The trials a contradiction of the literals with `more` rests on, or
    /// `None` where they are consistent, which a point at which `more` is
    /// true, or one moved to where it is, shows without the theory step.
    fn refutes(&mut self, more: &[Literal], work: &mut Work) -> Option<Tags> {
        // An equality can make two domain atoms one, which no point's literals
        // show, so a point answers one only where it tells them apart.
        let equates = more.iter().any(|literal| literal.rel == Rel::Eq);
        let apart = |point: &Point| !equates || self.held.tells_domains_apart(point);
        if self
            .points
            .iter()
            .flatten()
            .any(|point| point.holds_all(more) && apart(point))
        {
            return None;
        }
        if !more
            .iter()
            .any(|literal| matches!(literal.rel, Rel::Domain { .. }))
        {
            let wanted = more.iter().collect::<Vec<_>>();
            let mut points = self.points.iter().flatten().rev();
            if let Some(point) = points.find_map(|point| {
                self.held
                    .moved(point.as_ref().clone(), &wanted)
                    .filter(apart)
            }) {
                self.keep(Rc::new(point));
                return None;
            }
        }
        let none = Tags::default();
        let mut trail = Trail::default();
        let mut held = self.held.clone();
        let wanted = self.points.is_some().then_some(&mut trail);
        let core = held.add(
            more.iter().map(|literal| (literal, &none)),
            false,
            wanted,
            &mut work.theory,
        );
        if core.is_none() && self.points.is_some() {
            let mut near = Rc::clone(&self.near);
            let point = held.point(&trail, Rc::make_mut(&mut near));
            if self.points.as_ref().is_some_and(Vec::is_empty) {
                self.near = near;
            }
            if let Some(point) = point {
                self.keep(Rc::new(point));
            }
        }
        core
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
        self.known
            .get(&literal.complement())
            .map(|tags| (false, tags.clone()))
    }

    /// Whether the solutions fix one of `case`'s literals false or its
    /// negation is among the literals, with the trials that rests on.
    fn drops(&self, case: &[Literal]) -> Option<Tags> {
        case.iter().find_map(|literal| match self.truth(literal) {
            Some((false, tags)) => Some(tags),
            _ => None,
        })
    }

    /// Whether a join's choice names a value the literals reach.
    fn is_near(&self, choice: &Choice) -> bool {
        choice
            .join
            .as_ref()
            .is_some_and(|join| join.names.iter().any(|name| self.reached.contains(name)))
    }

    fn holds(&self, case: &[Literal]) -> bool {
        case.iter()
            .all(|literal| matches!(self.truth(literal), Some((true, _))))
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
    /// Whether points answer what the theory step need not be asked.
    points: bool,
    /// Every two reads that are an item, where closed items are tried too.
    closed: Option<Vec<(AtomId, AtomId)>>,
    /// What a test asks for beside the rule.
    #[cfg(test)]
    counted: counted::Counted,
}

impl Problem {
    /// Decides the problem: contradictory, or open, naming each join whose
    /// choice is undecided once the problem is settled [DER-1].
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the derivation's tests decide a problem with no goal"
        )
    )]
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
            Ok(root)
                if !self.rules.is_empty()
                    && root
                        .points
                        .iter()
                        .flatten()
                        .any(|point| self.holds_at(point)) =>
            {
                false
            }
            Ok(mut root) => run.refuted(&mut root, level, 0).is_err(),
        };
        (refuted, run.work)
    }

    /// Extend the point to one valuation for the theory step [DER-1].
    /// Give each operation-table domain predicate a fixed truth value per
    /// row and tuple of evaluated operands (all can be false). Interpret
    /// whole equality as equality of the evaluated operands, so it is
    /// reflexive and symmetric. The givens and the selected case of every
    /// choice already hold by integer evaluation. Each rule has a guard
    /// false by integer evaluation or has all conclusions true by it, so
    /// these implications hold under the extension too. Requiring them
    /// even under an inactive join condition may miss a witness.
    ///
    /// This valuation respects read congruence and survives settling:
    /// entailed literals hold in it, triggered conclusions hold, and
    /// probing keeps a true case of each choice. A rule trial has either
    /// a false guard's failure case or the case with all guards and
    /// conclusions true. Other items also have a true case. The same
    /// valuation survives those cases by induction on the trial level
    /// and witnesses only non-refutation.
    pub(super) fn holds_at(&self, point: &Point) -> bool {
        self.given
            .iter()
            .all(|given| point.holds(&given.literal) == Some(true))
            && self
                .choices
                .iter()
                .all(|choice| choice.alternatives.iter().any(|case| point.holds_all(case)))
            && self.rules.iter().all(|rule| {
                rule.guards
                    .iter()
                    .any(|guard| point.holds(guard) == Some(false))
                    || point.holds_all(&rule.conclusions)
            })
            && point.clash(&self.atoms).is_none()
    }

    /// [`Self::contradictory_within`] with no point kept, no branch followed
    /// down before the trials and, where `closed`, the closed items tried too.
    #[cfg(test)]
    pub(crate) fn contradictory_trying_all(&self, level: u8, closed: bool) -> bool {
        let mut run = self.run();
        run.follow = false;
        run.points = false;
        run.closed = closed.then(Vec::new);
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
            points: true,
            closed: None,
            #[cfg(test)]
            counted: counted::Counted::default(),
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
        for given in problem.given.iter().filter(|given| {
            given.reaches
                || matches!(
                    given.literal.rel,
                    Rel::Ne | Rel::Excluded(_) | Rel::Included(_)
                )
        }) {
            reached.extend(given.literal.names());
        }
        for rule in problem.rules.iter().filter(|rule| rule.unconditional()) {
            for literal in rule.guards.iter().chain(&rule.conclusions) {
                reached.extend(literal.names());
            }
        }
        for choice in problem
            .choices
            .iter()
            .filter(|choice| choice.join.is_none())
        {
            for literal in choice.alternatives.iter().flatten() {
                reached.extend(literal.names());
            }
        }
        let none = Tags::default();
        let mut held = Held::new(&problem.atoms);
        let literals = problem.given.iter().map(|given| (&given.literal, &none));
        let mut trail = Trail::default();
        let wanted = self.points.then_some(&mut trail);
        if let Some(core) = held.add(literals, false, wanted, &mut self.work.theory) {
            return Err(core);
        }
        let mut near = Point::default();
        let points = self.points.then(|| {
            held.point(&trail, &mut near)
                .map(Rc::new)
                .into_iter()
                .collect::<Vec<_>>()
        });
        let near = points
            .iter()
            .flatten()
            .next_back()
            .cloned()
            .unwrap_or_else(|| Rc::new(near));
        let mut root = Branch {
            held,
            known: Rc::new(Known {
                own: problem
                    .given
                    .iter()
                    .map(|given| (given.literal.clone(), Tags::default()))
                    .collect(),
                below: None,
            }),
            decided: vec![false; problem.choices.len()],
            closed: vec![false; problem.rules.len()],
            live: problem
                .rules
                .iter()
                .map(|rule| rule.unconditional().then(Tags::default))
                .collect(),
            entailed: vec![None; problem.conditions.len()],
            reached,
            points,
            near,
        };
        self.reach_pairs(&mut root);
        Ok(root)
    }

    /// Reaches the reads and subscripts of each two reads that the given
    /// literals leave an open item. No literal added opens another, so what
    /// is near does not rest on when it is asked.
    fn reach_pairs(&mut self, root: &mut Branch<'p>) {
        if !self.paired {
            return;
        }
        // Where the open pairs are not to be kept, each read's first partner
        // names the same reads.
        let pairs = if self.closed.is_some() {
            self.open_pairs(root, false)
        } else {
            self.open_reads(root)
        };
        if let Some(closed) = &mut self.closed {
            closed.clone_from(&pairs);
        }
        let open = pairs
            .into_iter()
            .flat_map(|(left, right)| [left, right])
            .collect::<BTreeSet<_>>();
        let subscripts_of = |read: AtomId| match self.problem.atoms.get(read as usize) {
            Some(AtomKind::Read { base, subscripts }) => Some((*base, subscripts)),
            _ => None,
        };
        let solved = root.held.solved();
        let at = |read: AtomId| {
            let (base, subscripts) = subscripts_of(read)?;
            Some((
                base,
                subscripts
                    .iter()
                    .map(|subscript| solved.substituted(subscript).0)
                    .collect::<Vec<_>>(),
            ))
        };
        // A read at the solved subscripts of one of a pair is one of a pair.
        let places = open
            .iter()
            .filter_map(|read| at(*read))
            .collect::<BTreeSet<_>>();
        let mut reached = BTreeSet::new();
        for read in 0..AtomId::try_from(self.problem.atoms.len()).unwrap_or(AtomId::MAX) {
            if at(read).is_some_and(|place| places.contains(&place)) {
                reached.insert(read);
                reached.extend(
                    subscripts_of(read)
                        .into_iter()
                        .flat_map(|(_, subscripts)| subscripts.iter().flat_map(Lin::atoms)),
                );
            }
        }
        root.reached.extend(reached);
    }

    /// Whether the literals entail `literal` or, where `both`, its negation:
    /// which of the two, with the trials that rests on.
    fn follows(
        &mut self,
        branch: &mut Branch<'p>,
        literal: &Literal,
        both: bool,
    ) -> Option<Answer> {
        if let Some((holds, tags)) = branch.truth(literal) {
            return Some(Answer {
                holds,
                tags,
                new: false,
            });
        }
        // Only a domain atom among the literals that is it or its negation
        // over the solutions decides it.
        if matches!(literal.rel, Rel::Domain { .. }) {
            return None;
        }
        let mut because = Tags::default();
        let mut entailed = true;
        for negation in literal.negation() {
            match branch.refutes(&[negation], &mut self.work) {
                Some(core) => because.union(&core),
                None => {
                    entailed = false;
                    break;
                }
            }
        }
        if entailed {
            return Some(Answer {
                holds: true,
                tags: because,
                new: true,
            });
        }
        if !both {
            return None;
        }
        let tags = branch.refutes(std::slice::from_ref(literal), &mut self.work)?;
        Some(Answer {
            holds: false,
            tags,
            new: true,
        })
    }

    /// Settles the branch; `Err` with the trials a contradiction rests on.
    /// The joins are probed last: a goal is often refuted with none read.
    fn settle(&mut self, branch: &mut Branch<'p>) -> Result<(), Tags> {
        while self.settle_choices(branch, false)?
            || self.settle_rules(branch)?
            || self.settle_choices(branch, true)?
            || self.probe_joins(branch)?
        {}
        Ok(())
    }

    /// Adds the one case left of each choice that is no join's, `asking` the
    /// theory step of the cases the literals and the solutions do not drop;
    /// whether it added one.
    fn settle_choices(&mut self, branch: &mut Branch<'p>, asking: bool) -> Result<bool, Tags> {
        let problem = self.problem;
        let mut changed = false;
        for (index, choice) in problem.choices.iter().enumerate() {
            if branch.decided[index] || choice.join.is_some() {
                continue;
            }
            if self.settle_choice(branch, index, choice, asking)? {
                changed = true;
            } else if !asking {
                branch.decided[index] = choice.alternatives.iter().any(|case| branch.holds(case));
            }
        }
        Ok(changed)
    }

    /// Adds the case of `choice` left alone once each case contradictory
    /// with the literals is dropped; whether there was one.
    fn settle_choice(
        &mut self,
        branch: &mut Branch<'p>,
        index: usize,
        choice: &'p Choice,
        asking: bool,
    ) -> Result<bool, Tags> {
        let mut dropped = Tags::default();
        let mut left = None;
        for case in &choice.alternatives {
            let refuted = branch.drops(case).or_else(|| {
                if !asking {
                    return None;
                }
                self.work.probes += 1;
                branch.refutes(case, &mut self.work)
            });
            match refuted {
                Some(tags) => dropped.union(&tags),
                None if left.is_some() => return Ok(false),
                None => left = Some(case),
            }
        }
        let Some(case) = left else {
            return Err(dropped);
        };
        branch.decided[index] = true;
        branch.add(case, &dropped, &mut self.work)?;
        Ok(true)
    }

    /// Finds which conditions of the rules not yet live the literals entail,
    /// each condition asked once however many rules and conditions name it.
    fn settle_conditions(&mut self, branch: &mut Branch<'p>) {
        let problem = self.problem;
        let conditions = &problem.conditions;
        let mut asked = vec![false; conditions.len()];
        for (index, rule) in problem.rules.iter().enumerate() {
            if let Some(under) = rule.under
                && !branch.closed[index]
                && branch.live[index].is_none()
            {
                asked[under] = true;
            }
        }
        // A condition names only earlier ones: each is asked after all that
        // name it, where the literal beside it is entailed, and answered
        // before them.
        let mut waiting = Vec::new();
        for number in (0..conditions.len()).rev() {
            if !asked[number] || branch.entailed[number].is_some() {
                continue;
            }
            let mut further = Vec::new();
            for (literal, next) in &conditions[number] {
                #[cfg(test)]
                super::super::state::conditions::counted::add(1);
                let Some(known) = self
                    .follows(branch, literal, false)
                    .filter(|known| known.holds)
                else {
                    continue;
                };
                let Some(next) = next else {
                    branch.entailed[number] = Some(known.tags);
                    break;
                };
                asked[*next] = true;
                further.push((known.tags, *next));
            }
            waiting.push((number, further));
        }
        for (number, further) in waiting.into_iter().rev() {
            if branch.entailed[number].is_none() {
                branch.entailed[number] = further.into_iter().find_map(|(mut tags, next)| {
                    tags.union(branch.entailed[next].as_ref()?);
                    Some(tags)
                });
            }
        }
    }

    /// Adds each guard of an instance that follows from the literals and the
    /// negation of each that contradicts them, and the conclusions of each
    /// instance whose guards all hold; whether it added any.
    fn settle_rules(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        let mut changed = false;
        let mut concluded = Vec::new();
        // What the literals say of each guard, which the instances of one
        // fact share, and the guards the theory step answered. All are added
        // at the end, in one theory step: a guard they leave open is asked
        // again only after that.
        let mut asked: HashMap<Literal, Option<(bool, Tags)>> = HashMap::new();
        let mut found = Vec::new();
        self.settle_conditions(branch);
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
                if let Some(under) = rule.under {
                    let Some(tags) = &branch.entailed[under] else {
                        continue;
                    };
                    because.union(tags);
                }
                branch.live[index] = Some(because);
                // It is an open item from here on.
                for literal in rule.guards.iter().chain(&rule.conclusions) {
                    branch.reached.extend(literal.names());
                }
            }
            let mut because = branch.live[index].clone().unwrap_or_default();
            let mut all = true;
            for guard in &rule.guards {
                let answer = match asked.get(guard) {
                    Some(answer) => answer.clone(),
                    None => {
                        let answer = self.follows(branch, guard, true);
                        if let Some(known) = &answer {
                            let other = guard.complement();
                            if known.new {
                                let literal = if known.holds {
                                    guard.clone()
                                } else {
                                    other.clone()
                                };
                                found.push((literal, known.tags.clone()));
                            }
                            asked.insert(other, Some((!known.holds, known.tags.clone())));
                        }
                        let answer = answer.map(|known| (known.holds, known.tags));
                        asked.insert(guard.clone(), answer.clone());
                        answer
                    }
                };
                let Some((holds, tags)) = answer else {
                    all = false;
                    continue;
                };
                if !holds {
                    branch.closed[index] = true;
                    continue 'rules;
                }
                because.union(&tags);
            }
            if all {
                branch.closed[index] = true;
                concluded.push((rule.conclusions.as_slice(), because));
                changed = true;
            }
        }
        // One instance's conclusions are as many as the parts of its element.
        let mut sets = found
            .iter()
            .map(|(literal, tags)| (std::slice::from_ref(literal), tags.clone()))
            .collect::<Vec<_>>();
        sets.append(&mut concluded);
        branch.add_all(&sets, &mut self.work)?;
        Ok(changed || !found.is_empty())
    }

    /// Probes the near joins' choices, newest first: adds the first one left
    /// with one case; whether there was one.
    fn probe_joins(&mut self, branch: &mut Branch<'p>) -> Result<bool, Tags> {
        let problem = self.problem;
        for position in 0..self.joins.len() {
            let index = self.joins[position];
            let choice = &problem.choices[index];
            if branch.is_near(choice)
                && !branch.decided[index]
                && self.settle_choice(branch, index, choice, true)?
            {
                self.work.decided_by_probes += 1;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the branch, `depth` trials deep, is refuted at `level`: `Err`
    /// with the trials the contradiction rests on.
    fn refuted(&mut self, branch: &mut Branch<'p>, level: u8, depth: usize) -> Result<(), Tags> {
        self.settle(branch)?;
        let mut trying = 1;
        while trying <= level {
            #[cfg(test)]
            if self.counted.out {
                return Ok(());
            }
            if self.follow && self.has_open_end(branch) {
                return Ok(());
            }
            trying = if self.try_items(branch, trying, depth)? {
                1
            } else {
                trying + 1
            };
        }
        Ok(())
    }

    /// Tries the cases of each item open in the branch at `level - 1`, and
    /// adds each case that is the last one left; whether it added any.
    fn try_items(
        &mut self,
        branch: &mut Branch<'p>,
        level: u8,
        depth: usize,
    ) -> Result<bool, Tags> {
        let trial = Tags::single(depth);
        let mut changed = false;
        for item in self.items(branch, false) {
            if changed && !self.open(branch, &item) {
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
                #[cfg(test)]
                if self.work.trials > self.counted.most {
                    self.counted.out = true;
                    return Ok(false);
                }
                let mut child = branch.child();
                let tried = child
                    .add(case, &resting, &mut self.work)
                    .and_then(|()| self.refuted(&mut child, level - 1, depth + 1));
                // A point of more literals is one of these.
                for point in child.points.iter().flatten() {
                    if branch
                        .points
                        .as_ref()
                        .is_some_and(|points| points.len() < KEPT)
                    {
                        branch.keep(Rc::clone(point));
                    }
                }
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
            if self.closed.is_some() && branch.holds(case) {
                continue;
            }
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
                if child
                    .add(case, &none, &mut self.work)
                    .and_then(|()| self.settle(&mut child))
                    .is_ok()
                {
                    at.become_child(child);
                    continue 'items;
                }
            }
            return false;
        }
    }

    /// Whether no case of the item holds, or closed items are tried too.
    fn open(&self, branch: &Branch<'p>, item: &Item) -> bool {
        self.closed.is_some()
            || match item.source {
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
            if choice.join.is_none() && (!branch.decided[index] || self.closed.is_some()) {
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
            if self.open(branch, &item) {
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
                    .map(|member| {
                        vec![Literal::equal(&literal.lin, &Lin::constant(member.clone()))]
                    })
                    .collect(),
                tags: tags.clone(),
            };
            if self.open(branch, &item) {
                items.push(item);
                if first {
                    return items;
                }
            }
        }
        for (index, rule) in problem.rules.iter().enumerate() {
            if let Some(tags) = &branch.live[index]
                && (!branch.closed[index] || self.closed.is_some())
                && !rule.guards.is_empty()
            {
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
                        .map(|failed| vec![failed]),
                );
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
            let pairs = match &self.closed {
                Some(pairs) => pairs.clone(),
                None => self.open_pairs(branch, first),
            };
            for (left, right) in pairs {
                items.extend(self.pair(branch, left, right));
            }
        }
        items
    }

    /// The item of two reads of one version: equal, or apart at one of the
    /// positions where their subscripts do not agree at every solution. That
    /// they agree at the others rests on the solutions' trials.
    fn pair(&self, branch: &Branch<'p>, left: AtomId, right: AtomId) -> Option<Item> {
        let (
            AtomKind::Read {
                subscripts: left, ..
            },
            AtomKind::Read {
                subscripts: right, ..
            },
        ) = (
            self.problem.atoms.get(left as usize)?,
            self.problem.atoms.get(right as usize)?,
        )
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

    /// For each version, the first read at each tuple of solved subscripts.
    fn classes(&self, solved: &Solved) -> BTreeMap<u32, Vec<(Vec<Lin>, AtomId)>> {
        let mut by_base: BTreeMap<u32, BTreeMap<Vec<Lin>, AtomId>> = BTreeMap::new();
        for (index, kind) in self.problem.atoms.iter().enumerate() {
            let AtomKind::Read { base, subscripts } = kind else {
                continue;
            };
            let reduced = subscripts
                .iter()
                .map(|subscript| solved.substituted(subscript).0)
                .collect::<Vec<_>>();
            by_base
                .entry(*base)
                .or_default()
                .entry(reduced)
                .or_insert(AtomId::try_from(index).unwrap_or(AtomId::MAX));
        }
        let in_order = |classes: BTreeMap<Vec<Lin>, AtomId>| {
            let mut classes = classes.into_iter().collect::<Vec<_>>();
            classes.sort_by_key(|(_, read)| *read);
            classes
        };
        by_base
            .into_iter()
            .map(|(base, classes)| (base, in_order(classes)))
            .collect()
    }

    /// Pairs among those of [`Self::open_pairs`] that name each read one of
    /// them names. Two tuples whose subscripts differ by constants alone are
    /// held apart, so only tuples of two different variable parts are
    /// compared, each until one is found open.
    fn open_reads(&self, branch: &Branch<'p>) -> Vec<(AtomId, AtomId)> {
        type Group = Vec<(Vec<Lin>, AtomId)>;
        let mut by_base = Vec::new();
        for classes in self.classes(branch.held.solved()).into_values() {
            let mut groups: BTreeMap<Vec<Lin>, Group> = BTreeMap::new();
            for (tuple, read) in classes {
                let parts = tuple
                    .iter()
                    .map(|subscript| Lin {
                        terms: subscript.terms.clone(),
                        constant: Num::default(),
                    })
                    .collect();
                groups.entry(parts).or_default().push((tuple, read));
            }
            if groups.len() > 1 {
                by_base.push(groups.into_values().collect::<Vec<_>>());
            }
        }
        let mut pairs = Vec::new();
        if by_base.is_empty() {
            return pairs;
        }
        let separated = Separated::of(&branch.held);
        for groups in by_base {
            let mut named = BTreeSet::new();
            for (position, group) in groups.iter().enumerate() {
                for (left, left_read) in group {
                    if named.contains(left_read) {
                        continue;
                    }
                    let partner = groups
                        .iter()
                        .enumerate()
                        .filter(|(other, _)| *other != position)
                        .flat_map(|(_, other)| other)
                        .find(|(right, _)| separated.leaves_open(left, right));
                    if let Some((_, right_read)) = partner {
                        named.extend([*left_read, *right_read]);
                        pairs.push((*left_read, *right_read));
                    }
                }
            }
        }
        pairs
    }

    /// Each two reads of one version whose solved subscripts differ and are
    /// held apart at no position, or the first two alone [DER-1]. Reads at
    /// equal solved subscripts count once.
    fn open_pairs(&self, branch: &Branch<'p>, first: bool) -> Vec<(AtomId, AtomId)> {
        let by_base = self.classes(branch.held.solved());
        let mut pairs = Vec::new();
        if by_base.values().all(|classes| classes.len() < 2) {
            return pairs;
        }
        let separated = Separated::of(&branch.held);
        for classes in by_base.values() {
            for (position, (left, left_read)) in classes.iter().enumerate() {
                for (right, right_read) in &classes[position + 1..] {
                    if separated.leaves_open(left, right) {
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

/// The differences, up to sign, that the literals hold to be nonzero: of the
/// two sides of a disequality or a strict comparison among them [DER-1].
struct Separated(BTreeSet<Lin>);

impl Separated {
    fn of(held: &Held<'_>) -> Self {
        let unequal = held
            .exclusions()
            .filter(|exclusion| exclusion.literal.rel == Rel::Ne)
            .map(|exclusion| exclusion.solved.up_to_sign());
        // A bound `e <= 0` is the strict comparison `e - 1 < 0`, whose sides
        // differ by `e - 1`.
        let strict = held.bounds().map(|bound| {
            held.solved()
                .substituted(&bound.plus_constant(&Num::from(-1_i128)))
                .0
                .up_to_sign()
        });
        Self(unequal.chain(strict).collect())
    }

    /// Whether reads at two different tuples of solved subscripts are held
    /// apart at no position: at each the difference is zero, or is neither
    /// constant nor held to be nonzero.
    fn leaves_open(&self, left: &[Lin], right: &[Lin]) -> bool {
        #[cfg(test)]
        tallies::add(Tally::ReadPair);
        left.len() == right.len()
            && !left.iter().zip(right).any(|(left, right)| {
                let difference = left.minus(right);
                left != right
                    && (difference.is_constant() || self.0.contains(&difference.up_to_sign()))
            })
    }
}

#[cfg(test)]
mod counted;
