//! A consistent set of literals a decision holds, solved by the theory step
//! [DER-1], to which it adds literals one trial at a time.
//!
//! The set keeps its solved equalities and each of its inequalities as the
//! theory step writes it: over the solutions, tightened and made strict
//! where its end value is excluded. Literals added to it are written the
//! same way, an equality among them rewriting only the literals that name an
//! atom it solves. The set was consistent before, and inequalities that
//! share no atom, directly or through others, have a rational solution
//! together where each part has one, so only the parts with an inequality
//! that is new or was rewritten are eliminated again. The answer is that of
//! [`Theory::contradiction`] over all the literals.

use std::collections::BTreeMap;
use std::rc::Rc;

use super::super::number::Num;
use super::literal::{DomainOf, Lin, Literal, Rel};
use super::points::{Point, Trail};
use super::theory::{
    AtomKind, Exclusions, Parts, Solved, Tags, Theory, TheoryWork, ZERO, eliminate_along, tightened,
};

#[derive(Clone)]
pub(crate) struct Held<'a> {
    atoms: &'a [AtomKind],
    solved: Rc<Solved>,
    bounds: Vec<Rc<Bound>>,
    exclusions: Vec<Rc<Excluded>>,
    included: Vec<Rc<(Literal, Tags)>>,
    domains: BTreeMap<(DomainOf, bool), Tags>,
}

/// An inequality `lin <= 0` of the set.
#[derive(Clone)]
struct Bound {
    /// As the literal states it, and the trials that literal rests on.
    written: Lin,
    tags: Tags,
    /// Over the solutions and tightened.
    tight: (Lin, Tags),
    /// Made strict where its end value is excluded.
    strict: (Lin, Tags),
}

/// A disequality or an exclusion of the set, its expression over the
/// solutions.
#[derive(Clone)]
pub(crate) struct Excluded {
    pub(crate) literal: Literal,
    pub(crate) tags: Tags,
    pub(crate) solved: Lin,
    because: Tags,
}

impl<'a> Held<'a> {
    pub(crate) fn new(atoms: &'a [AtomKind]) -> Self {
        Self {
            atoms,
            solved: Rc::new(Theory { atoms }.unsolved()),
            bounds: Vec::new(),
            exclusions: Vec::new(),
            included: Vec::new(),
            domains: BTreeMap::new(),
        }
    }

    pub(crate) fn solved(&self) -> &Solved {
        &self.solved
    }

    /// The disequalities and exclusions of the set.
    pub(crate) fn exclusions(&self) -> impl Iterator<Item = &Excluded> {
        self.exclusions.iter().map(Rc::as_ref)
    }

    /// The inclusions of the set, with the trials each rests on.
    pub(crate) fn inclusions(&self) -> impl Iterator<Item = &(Literal, Tags)> {
        self.included.iter().map(Rc::as_ref)
    }

    /// The inequalities of the set as their literals state them.
    pub(crate) fn bounds(&self) -> impl Iterator<Item = &Lin> {
        self.bounds.iter().map(|bound| &bound.written)
    }

    /// Whether the solutions fix `literal`, a domain atom counting as fixed
    /// where one that is it over the solutions, or that one's opposite, is in
    /// the set, or where it holds of itself: whether it holds, with the trials
    /// that rests on.
    pub(crate) fn fixes(&self, literal: &Literal) -> Option<(bool, Tags)> {
        if let Rel::Domain { atom, positive } = &literal.rel {
            if let Some(why) = self.solved.holds_alone(atom) {
                return Some((*positive, why));
            }
            return self.domains.iter().find_map(|((other, held), tags)| {
                let mut why = self.solved.one(atom, other)?;
                why.union(tags);
                Some((held == positive, why))
            });
        }
        let (lin, why) = self.solved.substituted(&literal.lin);
        if !lin.is_constant() {
            return None;
        }
        let holds = match &literal.rel {
            Rel::Le => !lin.constant.is_positive(),
            Rel::Eq => lin.constant.is_zero(),
            Rel::Ne => !lin.constant.is_zero(),
            Rel::Excluded(set) => set.binary_search(&lin.constant).is_err(),
            Rel::Included(set) => set.binary_search(&lin.constant).is_ok(),
            Rel::Domain { .. } => return None,
        };
        Some((holds, why))
    }

    /// An integer point at which every literal of the set is true, read off
    /// the `trail` of the elimination that left it consistent and, for the
    /// atoms that names not, off `near`, a point at which every inequality of
    /// the set before was true. `near` becomes such a point of this set where
    /// the integers so chosen make one; `None` where no point is found.
    pub(super) fn point(&self, trail: &Trail, near: &mut Point) -> Option<Point> {
        let mut point = near.clone();
        if !point.follow(trail) {
            return None;
        }
        self.complete(&mut point);
        if !self.bounds_hold(&point) {
            return None;
        }
        near.clone_from(&point);
        self.moved(point, &[])
    }

    /// `point`, at which every inequality of the set is true, moved so that
    /// every literal of the set and of `more` is: for each that is false, one
    /// atom as little as that one needs. `None` where no such moves serve.
    /// Domain atoms are not looked at ([`Self::tells_domains_apart`]).
    pub(super) fn moved(&self, mut point: Point, more: &[&Literal]) -> Option<Point> {
        let holds = |point: &Point, literal: &Literal| point.holds(literal) != Some(false);
        // The literals made true, which stay so.
        let mut made: Vec<Literal> = Vec::new();
        while let Some(wanted) = self.wanted(&point, more) {
            let mut found = None;
            'moves: for literal in wanted {
                let (form, _) = self.solved.substituted(&literal.lin);
                let value = point.value(&form);
                for (atom, weight) in &form.terms {
                    for step in steps(&literal.rel, &value, weight) {
                        let mut moved = point.clone();
                        moved.set(*atom, moved.at(*atom).plus(&step));
                        self.complete(&mut moved);
                        if holds(&moved, &literal)
                            && made.iter().all(|known| holds(&moved, known))
                            && more
                                .iter()
                                .all(|known| !holds(&point, known) || holds(&moved, known))
                            && self.bounds_hold(&moved)
                        {
                            found = Some((moved, literal));
                            break 'moves;
                        }
                    }
                }
            }
            let (moved, literal) = found?;
            point = moved;
            made.push(literal);
        }
        self.bounds_hold(&point).then_some(point)
    }

    /// The first literal of `more` or of the set, its inequalities apart,
    /// that is false at the point; for two reads that clash, what tells them
    /// apart or makes them one, any of which serves. `None` where all is true.
    fn wanted(&self, point: &Point, more: &[&Literal]) -> Option<Vec<Literal>> {
        let kept = self.exclusions.iter().map(|exclusion| &exclusion.literal);
        let kept = kept.chain(self.included.iter().map(|included| &included.0));
        if let Some(literal) = more
            .iter()
            .copied()
            .chain(kept)
            .find(|literal| point.holds(literal) == Some(false))
        {
            return Some(vec![literal.clone()]);
        }
        let (left, right) = point.clash(self.atoms)?;
        let mut wanted = vec![Literal::equal(&Lin::atom(left), &Lin::atom(right))];
        if let (
            Some(AtomKind::Read {
                subscripts: left, ..
            }),
            Some(AtomKind::Read {
                subscripts: right, ..
            }),
        ) = (
            self.atoms.get(left as usize),
            self.atoms.get(right as usize),
        ) {
            wanted.extend(
                left.iter()
                    .zip(right)
                    .map(|(left, right)| Literal::unequal(left, right)),
            );
        }
        Some(wanted)
    }

    /// Gives each solved atom its solution's value at the point.
    fn complete(&self, point: &mut Point) {
        for (atom, solution) in &self.solved.solution {
            let value = point.value(&solution.0);
            point.set(*atom, value);
        }
    }

    /// Whether each two domain atoms of the set of one row and of opposite
    /// polarity differ in an operand at the point, a whole equality's in
    /// either order, and so do the two values of each negated whole equality.
    /// Where they do, no literal that is true there makes the two one, or that
    /// equality hold of itself [DER-1].
    pub(super) fn tells_domains_apart(&self, point: &Point) -> bool {
        let differ = |(left, right): (&Lin, &Lin)| point.value(left) != point.value(right);
        self.denied()
            .all(|(atom, _)| atom.compared().is_none_or(differ))
            && self.opposed().all(|((left, _), (right, _))| {
                let exchanged = left.compared().zip(right.compared());
                left.operands.iter().zip(right.operands.iter()).any(differ)
                    && exchanged.is_none_or(|((first, second), (one, other))| {
                        differ((first, other)) || differ((second, one))
                    })
            })
    }

    /// Each negated domain atom of the set, and the trials it rests on.
    fn denied(&self) -> impl Iterator<Item = (&DomainOf, &Tags)> {
        self.domains
            .iter()
            .filter(|((_, positive), _)| !positive)
            .map(|((atom, _), tags)| (atom, tags))
    }

    /// Each negated domain atom of the set with each one of its row that is
    /// not, and the trials each rests on.
    fn opposed(&self) -> impl Iterator<Item = ((&DomainOf, &Tags), (&DomainOf, &Tags))> {
        self.denied().flat_map(move |(denied, denied_tags)| {
            self.domains
                .iter()
                .filter(move |((held, positive), _)| *positive && held.row == denied.row)
                .map(move |((held, _), tags)| ((denied, denied_tags), (held, tags)))
        })
    }

    fn bounds_hold(&self, point: &Point) -> bool {
        self.bounds
            .iter()
            .all(|bound| !point.value(&bound.written).is_positive())
    }

    /// Adds literals, each with the trials it rests on: the trials a
    /// contradiction rests on, after which the set is no longer one to add
    /// to, or `None` where it stays consistent.
    ///
    /// Where `consistent`, an integer point is known at which every literal
    /// is true, so nothing is eliminated. `trail` takes what an elimination
    /// leaves of each atom.
    pub(super) fn add<'l>(
        &mut self,
        literals: impl IntoIterator<Item = (&'l Literal, &'l Tags)>,
        consistent: bool,
        trail: Option<&mut Trail>,
        work: &mut TheoryWork,
    ) -> Option<Tags> {
        let mut read = 0;
        let refuted = self.take(literals, consistent, trail, &mut read);
        work.count(read);
        refuted
    }

    /// [`Held::add`], each literal the theory step reads counted in `read`,
    /// once however often it is read.
    fn take<'l>(
        &mut self,
        literals: impl IntoIterator<Item = (&'l Literal, &'l Tags)>,
        consistent: bool,
        trail: Option<&mut Trail>,
        read: &mut usize,
    ) -> Option<Tags> {
        let mut equalities = Vec::new();
        let first_domain = self.domains.len();
        let first_bound = self.bounds.len();
        let first_exclusion = self.exclusions.len();
        let first_included = self.included.len();
        for (literal, tags) in literals {
            *read += 1;
            match &literal.rel {
                Rel::Eq => equalities.push((literal.lin.clone(), tags.clone())),
                Rel::Le => self.bounds.push(Rc::new(Bound {
                    written: literal.lin.clone(),
                    tags: tags.clone(),
                    tight: Default::default(),
                    strict: Default::default(),
                })),
                Rel::Ne | Rel::Excluded(_) => self.exclusions.push(Rc::new(Excluded {
                    literal: literal.clone(),
                    tags: tags.clone(),
                    solved: Lin::default(),
                    because: Tags::default(),
                })),
                Rel::Included(_) => self.included.push(Rc::new((literal.clone(), tags.clone()))),
                Rel::Domain { atom, positive } => {
                    if let Some(other) = self.domains.get(&(atom.clone(), !positive)) {
                        let mut why = other.clone();
                        why.union(tags);
                        return Some(why);
                    }
                    self.domains
                        .entry((atom.clone(), *positive))
                        .or_insert_with(|| tags.clone());
                }
            }
        }
        let mut rewritten = false;
        if !equalities.is_empty() {
            let solved = Rc::make_mut(&mut self.solved);
            rewritten = solved.take(self.atoms, equalities);
            if let Some(why) = &solved.contradiction {
                return Some(why.clone());
            }
        } else if first_bound == 0 && first_exclusion == 0 && self.solved.solution.is_empty() {
            // The first literals: two reads can be written at one subscript.
            let solved = Rc::make_mut(&mut self.solved);
            rewritten = solved.take(self.atoms, Vec::new());
        }
        // Two atoms written alike were compared as they came in.
        if (rewritten || self.domains.len() > first_domain) && !self.solved.solution.is_empty() {
            let alone = self.denied().find_map(|(denied, denied_tags)| {
                let mut why = self.solved.holds_alone(denied)?;
                why.union(denied_tags);
                Some(why)
            });
            let clash = alone.or_else(|| {
                self.opposed()
                    .find_map(|((denied, denied_tags), (held, tags))| {
                        let mut why = self.solved.one(denied, held)?;
                        why.union(denied_tags);
                        why.union(tags);
                        Some(why)
                    })
            });
            if clash.is_some() {
                return clash;
            }
        }
        let mut excluded = false;
        for (index, exclusion) in self.exclusions.iter_mut().enumerate() {
            if index < first_exclusion && !(rewritten && self.solved.moves(&exclusion.solved)) {
                continue;
            }
            excluded = true;
            *read += usize::from(index < first_exclusion);
            let (lin, used) = self.solved.substituted(&exclusion.literal.lin);
            let mut because = exclusion.tags.clone();
            because.union(&used);
            if lin.is_constant()
                && members(&exclusion.literal)
                    .binary_search(&lin.constant)
                    .is_ok()
            {
                return Some(because);
            }
            let exclusion = Rc::make_mut(exclusion);
            exclusion.solved = lin;
            exclusion.because = because;
        }
        for (index, included) in self.included.iter().enumerate() {
            if index < first_included && !rewritten && !excluded {
                continue;
            }
            let (literal, tags) = included.as_ref();
            let Rel::Included(set) = &literal.rel else {
                continue;
            };
            let (lin, mut because) = self.solved.substituted(&literal.lin);
            if set.is_empty() || (lin.is_constant() && set.binary_search(&lin.constant).is_err()) {
                because.union(tags);
                return Some(because);
            }
            // The exclusion of the same set from the same expression.
            let denied = |exclusion: &&Rc<Excluded>| {
                exclusion.literal.rel == Rel::Excluded(set.clone()) && exclusion.solved == lin
            };
            if let Some(exclusion) = self.exclusions.iter().find(denied) {
                because.union(tags);
                because.union(&exclusion.because);
                return Some(because);
            }
        }
        let mut changed = Vec::new();
        for (index, bound) in self.bounds.iter_mut().enumerate() {
            let new = index >= first_bound || (rewritten && self.solved.moves(&bound.tight.0));
            if new {
                *read += usize::from(index < first_bound);
                let (lin, used) = self.solved.substituted(&bound.written);
                let bound = Rc::make_mut(bound);
                let mut because = bound.tags.clone();
                because.union(&used);
                bound.tight = (tightened(lin), because);
                bound.strict = bound.tight.clone();
                changed.push(index);
            }
        }
        let counted = changed.len();
        if excluded || (!changed.is_empty() && !self.exclusions.is_empty()) {
            let mut by_direction = Exclusions::default();
            for exclusion in &self.exclusions {
                by_direction.insert(
                    exclusion.solved.clone(),
                    members(&exclusion.literal),
                    exclusion.because.clone(),
                );
            }
            let candidates = if excluded {
                (0..self.bounds.len()).collect()
            } else {
                changed.clone()
            };
            for index in candidates {
                let mut strict = [self.bounds[index].tight.clone()];
                by_direction.strengthen(&mut strict);
                let [strict] = strict;
                if strict.0 != self.bounds[index].strict.0 {
                    Rc::make_mut(&mut self.bounds[index]).strict = strict;
                    if !changed.contains(&index) {
                        changed.push(index);
                    }
                }
            }
        }
        if changed.is_empty() || consistent {
            return None;
        }
        let part = self.connected(&changed);
        *read += part.len().saturating_sub(counted);
        eliminate_along(part, None, trail).err()
    }

    /// The inequalities that share an atom with one of `changed`, directly
    /// or through others, those of `changed` among them.
    fn connected(&self, changed: &[usize]) -> Vec<(Lin, Tags)> {
        let mut parts = Parts::of(self.bounds.iter().map(|bound| &bound.strict.0));
        let mut wanted = vec![false; parts.end()];
        for index in changed {
            if let Some(first) = self.bounds[*index].strict.0.atoms().next() {
                wanted[parts.of_atom(first) as usize] = true;
            }
        }
        self.bounds
            .iter()
            .enumerate()
            .filter(|(index, bound)| match bound.strict.0.atoms().next() {
                Some(first) => wanted[parts.of_atom(first) as usize],
                None => changed.contains(index),
            })
            .map(|(_, bound)| bound.strict.clone())
            .collect()
    }
}

/// The changes of an atom of coefficient `weight` that may make a literal of
/// `rel` true whose expression has the value `value`.
fn steps(rel: &Rel, value: &Num, weight: &Num) -> Vec<Num> {
    let to = |wanted: &Num| wanted.minus(value).div_exact(weight);
    match rel {
        Rel::Le if weight.is_positive() => value.neg().div_floor(weight).into_iter().collect(),
        Rel::Le => value.neg().div_ceil(weight).into_iter().collect(),
        Rel::Eq => to(&Num::ZERO).into_iter().collect(),
        Rel::Ne => vec![Num::ONE, Num::ONE.neg()],
        Rel::Excluded(set) => [Num::ONE, Num::ONE.neg()]
            .iter()
            .filter_map(|way| {
                let ahead = std::iter::successors(Some(way.clone()), |step| Some(step.plus(way)));
                ahead
                    .take(set.len())
                    .find(|step| set.binary_search(&value.plus(&weight.times(step))).is_err())
            })
            .collect(),
        Rel::Included(set) => set.iter().filter_map(to).collect(),
        Rel::Domain { .. } => Vec::new(),
    }
}

/// The values a disequality or an exclusion keeps its expression from.
fn members(literal: &Literal) -> &[Num] {
    match &literal.rel {
        Rel::Excluded(set) => set,
        _ => &ZERO,
    }
}
