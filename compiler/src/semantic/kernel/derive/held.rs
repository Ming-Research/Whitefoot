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
use super::literal::{AtomId, Lin, Literal, Rel};
use super::theory::{AtomKind, Exclusions, Solved, Tags, Theory, TheoryWork, ZERO, eliminate, tightened};

#[derive(Clone)]
pub(crate) struct Held<'a> {
    atoms: &'a [AtomKind],
    solved: Rc<Solved>,
    bounds: Vec<Rc<Bound>>,
    exclusions: Vec<Rc<Excluded>>,
    included: Vec<Rc<(Literal, Tags)>>,
    domains: BTreeMap<(u32, bool), Tags>,
}

/// An inequality `lin <= 0` of the set.
#[derive(Clone)]
struct Bound {
    /// As the literal states it, and the splits that literal rests on.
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

    /// The inclusions of the set, with the splits each rests on.
    pub(crate) fn inclusions(&self) -> impl Iterator<Item = &(Literal, Tags)> {
        self.included.iter().map(Rc::as_ref)
    }

    /// The inequalities of the set as their literals state them.
    pub(crate) fn bounds(&self) -> impl Iterator<Item = &Lin> {
        self.bounds.iter().map(|bound| &bound.written)
    }

    /// Whether the solutions fix `literal`, a domain atom counting as fixed
    /// where it or its opposite is in the set: whether it holds, with the
    /// splits that rests on.
    pub(crate) fn fixes(&self, literal: &Literal) -> Option<(bool, Tags)> {
        if let Rel::Domain { key, positive } = literal.rel {
            return [positive, !positive]
                .into_iter()
                .find_map(|held| Some((held == positive, self.domains.get(&(key, held))?.clone())));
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

    /// The splits a contradiction of the set with `literals` rests on, or
    /// `None` where they are consistent.
    pub(crate) fn refutes<'l>(
        &self,
        literals: impl IntoIterator<Item = &'l Literal>,
        tags: &'l Tags,
        work: &mut TheoryWork,
    ) -> Option<Tags> {
        self.clone().add(literals.into_iter().map(|literal| (literal, tags)), work)
    }

    /// Adds literals, each with the splits it rests on: the splits a
    /// contradiction rests on, after which the set is no longer one to add
    /// to, or `None` where it stays consistent.
    pub(crate) fn add<'l>(
        &mut self,
        literals: impl IntoIterator<Item = (&'l Literal, &'l Tags)>,
        work: &mut TheoryWork,
    ) -> Option<Tags> {
        work.calls += 1;
        let mut equalities = Vec::new();
        let first_bound = self.bounds.len();
        let first_exclusion = self.exclusions.len();
        let first_included = self.included.len();
        for (literal, tags) in literals {
            work.literals += 1;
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
                Rel::Domain { key, positive } => {
                    if let Some(other) = self.domains.get(&(*key, !positive)) {
                        let mut why = other.clone();
                        why.union(tags);
                        return Some(why);
                    }
                    self.domains.entry((*key, *positive)).or_insert_with(|| tags.clone());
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
        let mut excluded = false;
        for (index, exclusion) in self.exclusions.iter_mut().enumerate() {
            if index < first_exclusion && !(rewritten && self.solved.moves(&exclusion.solved)) {
                continue;
            }
            excluded = true;
            work.literals += 1;
            let (lin, used) = self.solved.substituted(&exclusion.literal.lin);
            let mut because = exclusion.tags.clone();
            because.union(&used);
            if lin.is_constant() && members(&exclusion.literal).binary_search(&lin.constant).is_ok() {
                return Some(because);
            }
            let exclusion = Rc::make_mut(exclusion);
            exclusion.solved = lin;
            exclusion.because = because;
        }
        for (index, included) in self.included.iter().enumerate() {
            if index < first_included && !rewritten {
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
        }
        let mut changed = Vec::new();
        for (index, bound) in self.bounds.iter_mut().enumerate() {
            let new = index >= first_bound || (rewritten && self.solved.moves(&bound.tight.0));
            if new {
                work.literals += 1;
                let (lin, used) = self.solved.substituted(&bound.written);
                let bound = Rc::make_mut(bound);
                let mut because = bound.tags.clone();
                because.union(&used);
                bound.tight = (tightened(lin), because);
                bound.strict = bound.tight.clone();
                changed.push(index);
            }
        }
        if excluded || (!changed.is_empty() && !self.exclusions.is_empty()) {
            let mut by_direction = Exclusions::default();
            for exclusion in &self.exclusions {
                by_direction.insert(exclusion.solved.clone(), members(&exclusion.literal), exclusion.because.clone());
            }
            let candidates = if excluded { (0..self.bounds.len()).collect() } else { changed.clone() };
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
        if changed.is_empty() {
            return None;
        }
        let part = self.connected(&changed);
        work.literals += part.len();
        eliminate(part, None).err()
    }

    /// The inequalities that share an atom with one of `changed`, directly
    /// or through others, those of `changed` among them.
    fn connected(&self, changed: &[usize]) -> Vec<(Lin, Tags)> {
        fn root(parents: &mut [AtomId], mut atom: AtomId) -> AtomId {
            while parents[atom as usize] != atom {
                let above = parents[parents[atom as usize] as usize];
                parents[atom as usize] = above;
                atom = above;
            }
            atom
        }
        let mut parents = (0..self.solved.names()).collect::<Vec<AtomId>>();
        for bound in &self.bounds {
            let mut atoms = bound.strict.0.atoms();
            if let Some(first) = atoms.next() {
                let first = root(&mut parents, first);
                for atom in atoms {
                    let other = root(&mut parents, atom);
                    parents[other as usize] = first;
                }
            }
        }
        let mut wanted = vec![false; parents.len()];
        for index in changed {
            if let Some(first) = self.bounds[*index].strict.0.atoms().next() {
                wanted[root(&mut parents, first) as usize] = true;
            }
        }
        self.bounds
            .iter()
            .enumerate()
            .filter(|(index, bound)| match bound.strict.0.atoms().next() {
                Some(first) => wanted[root(&mut parents, first) as usize],
                None => changed.contains(index),
            })
            .map(|(_, bound)| bound.strict.clone())
            .collect()
    }
}

/// The values a disequality or an exclusion keeps its expression from.
fn members(literal: &Literal) -> &[Num] {
    match &literal.rel {
        Rel::Excluded(set) => set,
        _ => &ZERO,
    }
}
