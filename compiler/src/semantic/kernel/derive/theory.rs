//! DER-1 step 3, the theory: whether a set of literals is contradictory.
//!
//! The equalities are solved over the integers by integer changes of
//! variables until each solved atom has a unit coefficient, so the free
//! atoms parametrize the integer solutions one to one; two reads of one
//! version along one path whose subscripts agree at every solution are one
//! value, an equality solved with the others. The set is contradictory when
//! the equalities have no integer solution, a disequality's two sides agree
//! at every solution, an excluded expression is fixed to a member of its set
//! (or an included one outside it), one expression is excluded from a set and
//! included in it, two domain atoms of one row and opposite polarities have
//! operands that agree at every solution, or the
//! inequalities, each tightened over the integers as it is written and made
//! strict where its end value is excluded, have no rational solution:
//! Fourier-Motzkin elimination, in any order, tightening nothing it derives.
//!
//! Ported from the range judgment's solver (`range_judgment/solver.rs`),
//! over exact numbers. Each literal carries the trials it rests on, so a
//! contradiction names the trials it needs.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::super::number::Num;
use super::literal::{AtomId, DomainOf, Lin, Literal, Rel};
use super::points::Trail;

/// What an atom is, as far as read congruence is concerned.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum AtomKind {
    /// An integer with no structure the theory reads.
    Plain,
    /// A read of one version along one path, `base` naming the version and
    /// the path with its subscripts left out, and the subscripts in order.
    Read { base: u32, subscripts: Vec<Lin> },
}

/// What one literal, solution or contradiction rests on, as a bit set: the
/// depths of the trials along the current branch in the search, and the
/// numbers of the facts at the point in the basis.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Tags(Vec<u64>);

impl Tags {
    pub(crate) fn single(depth: usize) -> Self {
        let mut tags = Self::default();
        tags.insert(depth);
        tags
    }

    pub(crate) fn insert(&mut self, depth: usize) {
        let word = depth / 64;
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << (depth % 64);
    }

    pub(crate) fn contains(&self, depth: usize) -> bool {
        self.0
            .get(depth / 64)
            .is_some_and(|word| word & (1 << (depth % 64)) != 0)
    }

    pub(crate) fn union(&mut self, other: &Self) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (word, other) in self.0.iter_mut().zip(&other.0) {
            *word |= other;
        }
    }

    pub(crate) fn without(&self, depth: usize) -> Self {
        let mut tags = self.clone();
        if let Some(word) = tags.0.get_mut(depth / 64) {
            *word &= !(1 << (depth % 64));
        }
        tags
    }
}

/// A literal a branch holds, with the trials it rests on.
#[derive(Clone, Debug)]
pub(crate) struct Unit {
    pub(crate) literal: Literal,
    pub(crate) tags: Tags,
}

impl Unit {
    pub(crate) fn given(literal: Literal) -> Self {
        Self {
            literal,
            tags: Tags::default(),
        }
    }
}

/// The work the theory did, for the counters a test reads.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct TheoryWork {
    pub(crate) calls: usize,
    pub(crate) literals: usize,
}

impl TheoryWork {
    /// One more call, handed `literals`.
    pub(super) fn count(&mut self, literals: usize) {
        self.calls += 1;
        self.literals += literals;
        #[cfg(test)]
        counted::add(literals);
    }
}

/// Solved equalities: each solved atom's value over the free atoms, with
/// the trials it rests on.
#[derive(Clone, Default)]
pub(crate) struct Solved {
    pub(crate) solution: BTreeMap<AtomId, Rc<(Lin, Tags)>>,
    fresh: AtomId,
    pub(crate) contradiction: Option<Tags>,
}

impl Solved {
    /// Takes `difference == 0` among the equalities: a contradiction where
    /// it has no integer solution, else one atom solved, after renaming
    /// atoms until one has a unit coefficient. Whether it solved an atom.
    fn equate(&mut self, difference: Lin, why: Tags) -> bool {
        let divisor = difference.divisor();
        if divisor.is_zero() || difference.constant.div_exact(&divisor).is_none() {
            if !difference.constant.is_zero() && self.contradiction.is_none() {
                self.contradiction = Some(why);
            }
            return false;
        }
        let mut difference = Lin {
            terms: difference
                .terms
                .iter()
                .map(|(atom, value)| (*atom, value.div_exact(&divisor).unwrap_or_default()))
                .collect(),
            constant: difference.constant.div_exact(&divisor).unwrap_or_default(),
        };
        loop {
            if let Some((atom, coefficient)) = difference
                .terms
                .iter()
                .rev()
                .find(|(_, coefficient)| coefficient.is_one_or_minus_one())
                .cloned()
            {
                // atom * c + rest = 0, so atom = -c * rest for c = +-1.
                let mut rest = difference;
                rest.terms.retain(|(candidate, _)| *candidate != atom);
                let solution = rest.scaled(&coefficient.neg());
                self.assign(atom, solution, why);
                return true;
            }
            // No unit coefficient, the coefficients coprime: with w the
            // least coefficient in magnitude, on atom x, rename
            // x = r - sum floor(a / w) y over the other atoms y, which leaves
            // w r + sum (a mod w) y + c = 0 with a smaller least coefficient.
            let Some((atom, weight)) = difference
                .terms
                .iter()
                .rev()
                .min_by(|left, right| left.1.abs().cmp(&right.1.abs()))
                .cloned()
            else {
                return false;
            };
            let renamed = self.fresh;
            self.fresh += 1;
            let mut value = Lin::atom(renamed);
            for (other, coefficient) in &difference.terms {
                if *other != atom {
                    let step = Lin::atom(*other)
                        .scaled(&coefficient.div_floor(&weight).unwrap_or_default());
                    value = value.minus(&step);
                }
            }
            difference = substitute_one(&difference, atom, &value);
            self.assign(atom, value, Tags::default());
        }
    }

    fn assign(&mut self, atom: AtomId, value: Lin, tags: Tags) {
        for solved in self.solution.values_mut() {
            if !solved.0.coefficient(atom).is_zero() {
                let (solution, why) = Rc::make_mut(solved);
                *solution = substitute_one(solution, atom, &value);
                why.union(&tags);
            }
        }
        self.solution.insert(atom, Rc::new((value, tags)));
    }

    /// `lin` with every solved atom replaced, and the trials the replaced
    /// solutions rest on.
    pub(crate) fn substituted(&self, lin: &Lin) -> (Lin, Tags) {
        let mut used = Tags::default();
        if !lin
            .terms
            .iter()
            .any(|(atom, _)| self.solution.contains_key(atom))
        {
            return (lin.clone(), used);
        }
        let mut out = Lin::constant(lin.constant.clone());
        for (atom, coefficient) in &lin.terms {
            match self.solution.get(atom) {
                Some(solved) => {
                    used.union(&solved.1);
                    out = out.plus(&solved.0.scaled(coefficient));
                }
                None => out = out.plus(&Lin::of([(*atom, coefficient.clone())], Num::ZERO)),
            }
        }
        (out, used)
    }
}

impl Solved {
    /// Takes each equality `difference == 0` of `pending` among those solved,
    /// then makes every two reads of one version whose subscripts agree at
    /// every solution one value [DER-1], until nothing changes. Whether it
    /// solved an atom.
    pub(super) fn take(&mut self, atoms: &[AtomKind], mut pending: Vec<(Lin, Tags)>) -> bool {
        let mut any = false;
        loop {
            let mut progressed = false;
            for (difference, mut why) in pending.drain(..) {
                let (difference, used) = self.substituted(&difference);
                why.union(&used);
                progressed |= self.equate(difference, why);
            }
            any |= progressed;
            if self.contradiction.is_some() {
                return any;
            }
            let mut seen: BTreeMap<(u32, Vec<Lin>), (AtomId, Tags)> = BTreeMap::new();
            for (index, kind) in atoms.iter().enumerate() {
                let AtomKind::Read { base, subscripts } = kind else {
                    continue;
                };
                let atom = AtomId::try_from(index).unwrap_or(AtomId::MAX);
                let mut why = Tags::default();
                let mut reduced = Vec::with_capacity(subscripts.len());
                for subscript in subscripts {
                    let (subscript, used) = self.substituted(subscript);
                    why.union(&used);
                    reduced.push(subscript);
                }
                match seen.get(&(*base, reduced.clone())) {
                    Some((other, other_why)) => {
                        let (difference, used) =
                            self.substituted(&Lin::atom(atom).minus(&Lin::atom(*other)));
                        if !(difference.is_constant() && difference.constant.is_zero()) {
                            why.union(other_why);
                            why.union(&used);
                            pending.push((difference, why));
                            progressed = true;
                        }
                    }
                    None => {
                        seen.insert((*base, reduced), (atom, why));
                    }
                }
            }
            if !progressed {
                return any;
            }
        }
    }

    /// What it rests on that `left` and `right` are one domain atom, of one
    /// row and with operands that agree at every solution, a whole equality's
    /// in either order; `None` where they are two.
    pub(super) fn one(&self, left: &DomainOf, right: &DomainOf) -> Option<Tags> {
        if left.row != right.row || left.operands.len() != right.operands.len() {
            return None;
        }
        self.agree(left.operands.iter().zip(right.operands.iter()))
            .or_else(|| {
                let ((first, second), (one, other)) = left.compared().zip(right.compared())?;
                self.agree([(first, other), (second, one)])
            })
    }

    /// What it rests on that `atom` holds of itself: a whole equality of two
    /// values that are one at every solution [REL-1].
    pub(super) fn holds_alone(&self, atom: &DomainOf) -> Option<Tags> {
        self.agree([atom.compared()?])
    }

    /// What it rests on that the two of each pair agree at every solution.
    fn agree<'l>(&self, pairs: impl IntoIterator<Item = (&'l Lin, &'l Lin)>) -> Option<Tags> {
        let mut why = Tags::default();
        for (left, right) in pairs {
            if left != right {
                let (difference, used) = self.substituted(&left.minus(right));
                if !(difference.is_constant() && difference.constant.is_zero()) {
                    return None;
                }
                why.union(&used);
            }
        }
        Some(why)
    }

    /// Whether `lin`, written over the atoms not solved when it was, names
    /// one solved since.
    pub(super) fn moves(&self, lin: &Lin) -> bool {
        lin.atoms().any(|atom| self.solution.contains_key(&atom))
    }
}

fn substitute_one(lin: &Lin, atom: AtomId, value: &Lin) -> Lin {
    let coefficient = lin.coefficient(atom);
    if coefficient.is_zero() {
        return lin.clone();
    }
    let mut rest = lin.clone();
    rest.terms.retain(|(candidate, _)| *candidate != atom);
    rest.plus(&value.scaled(&coefficient))
}

/// The theory over the atoms of one problem.
pub(crate) struct Theory<'a> {
    pub(crate) atoms: &'a [AtomKind],
}

impl Theory<'_> {
    /// Solves the equalities over the integers and closes read congruence.
    pub(crate) fn solve(&self, units: &[Unit]) -> Solved {
        let mut solved = self.unsolved();
        let pending = units
            .iter()
            .filter(|unit| unit.literal.rel == Rel::Eq)
            .map(|unit| (unit.literal.lin.clone(), unit.tags.clone()))
            .collect();
        solved.take(self.atoms, pending);
        solved
    }

    pub(super) fn unsolved(&self) -> Solved {
        Solved {
            fresh: AtomId::try_from(self.atoms.len()).unwrap_or(AtomId::MAX),
            ..Solved::default()
        }
    }

    /// The trials a contradiction among the units rests on, or `None` when
    /// they are consistent in the theory.
    pub(crate) fn contradiction(&self, units: &[Unit], work: &mut TheoryWork) -> Option<Tags> {
        work.count(units.len());
        let solved = self.solve(units);
        if let Some(why) = solved.contradiction {
            return Some(why);
        }
        let mut domains: Vec<(&DomainOf, bool, Tags)> = Vec::new();
        let mut inequalities = Vec::new();
        let mut exclusions = Exclusions::default();
        let mut inclusions = Vec::new();
        for unit in units {
            let (lin, used) = solved.substituted(&unit.literal.lin);
            let mut why = unit.tags.clone();
            why.union(&used);
            match &unit.literal.rel {
                Rel::Eq => {}
                Rel::Ne => {
                    if lin.is_constant() && lin.constant.is_zero() {
                        return Some(why);
                    }
                    exclusions.insert(lin, &ZERO, why);
                }
                Rel::Excluded(set) => {
                    if lin.is_constant() && set.binary_search(&lin.constant).is_ok() {
                        return Some(why);
                    }
                    exclusions.insert(lin, set, why);
                }
                Rel::Included(set) => {
                    if set.is_empty()
                        || (lin.is_constant() && set.binary_search(&lin.constant).is_err())
                    {
                        return Some(why);
                    }
                    inclusions.push((lin, set, why));
                }
                Rel::Domain { atom, positive } => {
                    if !positive && let Some(used) = solved.holds_alone(atom) {
                        why.union(&used);
                        return Some(why);
                    }
                    for (other, held, other_why) in &domains {
                        if held != positive
                            && let Some(used) = solved.one(atom, other)
                        {
                            why.union(other_why);
                            why.union(&used);
                            return Some(why);
                        }
                    }
                    domains.push((atom, *positive, why));
                }
                Rel::Le => inequalities.push((tightened(lin), why)),
            }
        }
        for (lin, set, why) in &mut inclusions {
            if let Some(other) = exclusions.denies(lin, set) {
                why.union(other);
                return Some(why.clone());
            }
        }
        exclusions.strengthen(&mut inequalities);
        eliminate(inequalities, None).err()
    }

    /// The tightest bounds the theory gives `form` under the units, with no
    /// case tried: `None` where the units are contradictory, and otherwise the
    /// least and greatest integers the form can take once tightened as a
    /// literal over it is [OP-18]. A side with no bound is `None`.
    pub(crate) fn bounds(
        &self,
        units: &[Unit],
        form: &Lin,
        work: &mut TheoryWork,
    ) -> Option<(Option<Num>, Option<Num>)> {
        work.count(units.len());
        let solved = self.solve(units);
        if solved.contradiction.is_some() {
            return None;
        }
        let mut domains: Vec<(&DomainOf, bool)> = Vec::new();
        let mut inequalities = Vec::new();
        let mut exclusions = Exclusions::default();
        let mut inclusions = Vec::new();
        for unit in units {
            let (lin, _) = solved.substituted(&unit.literal.lin);
            match &unit.literal.rel {
                Rel::Eq => {}
                Rel::Ne => {
                    if lin.is_constant() && lin.constant.is_zero() {
                        return None;
                    }
                    exclusions.insert(lin, &ZERO, Tags::default());
                }
                Rel::Excluded(set) => {
                    if lin.is_constant() && set.binary_search(&lin.constant).is_ok() {
                        return None;
                    }
                    exclusions.insert(lin, set, Tags::default());
                }
                Rel::Included(set) => {
                    if set.is_empty()
                        || (lin.is_constant() && set.binary_search(&lin.constant).is_err())
                    {
                        return None;
                    }
                    inclusions.push((lin, set));
                }
                Rel::Domain { atom, positive } => {
                    if !positive && solved.holds_alone(atom).is_some()
                        || domains.iter().any(|(other, held)| {
                            held != positive && solved.one(atom, other).is_some()
                        })
                    {
                        return None;
                    }
                    domains.push((atom, *positive));
                }
                Rel::Le => inequalities.push((tightened(lin), Tags::default())),
            }
        }
        if inclusions
            .iter()
            .any(|(lin, set)| exclusions.denies(lin, set).is_some())
        {
            return None;
        }
        exclusions.strengthen(&mut inequalities);
        // The form over the free atoms: k + g * m, m with coprime
        // coefficients. A literal `form <= c - 1` tightens to
        // `m <= floor((c - 1 - k) / g)`, contradictory exactly when that is
        // below the least rational value of m, so the least value is
        // k + g * ceil(min m), and the greatest k + g * floor(max m).
        let (form, _) = solved.substituted(form);
        if form.is_constant() {
            // A constant form is bounded by itself where the inequalities
            // have a solution, and has no bounds where they have none.
            return eliminate(inequalities, None)
                .ok()
                .map(|_| (Some(form.constant.clone()), Some(form.constant)));
        }
        let divisor = form.divisor();
        let reduced = Lin {
            terms: form
                .terms
                .iter()
                .map(|(atom, value)| (*atom, value.div_exact(&divisor).unwrap_or_default()))
                .collect(),
            constant: Num::ZERO,
        };
        let target = solved.fresh;
        // t - m <= 0 and m - t <= 0: t is m, exactly.
        let t = Lin::atom(target);
        inequalities.push((t.minus(&reduced), Tags::default()));
        inequalities.push((reduced.minus(&t), Tags::default()));
        let (least, greatest) = match eliminate(inequalities, Some(target)) {
            Err(_) => return None,
            Ok(range) => range,
        };
        // The literal `m <= v - 1` is made strict past each excluded value
        // too, so the least value is the first from there on that no literal
        // excludes, and the greatest the last.
        let (least, greatest) = (
            least.map(|value| exclusions.admitted(&reduced, value, &Num::ONE)),
            greatest.map(|value| exclusions.admitted(&reduced, value, &Num::ONE.neg())),
        );
        let scale = |value: Num| form.constant.plus(&divisor.times(&value));
        Some((least.map(scale), greatest.map(scale)))
    }
}

/// The one value a disequality excludes.
pub(super) static ZERO: [Num; 1] = [Num::ZERO];

/// The disequalities and exclusions of a set of literals, by the direction
/// their terms point: their coefficients over the common divisor, the first
/// of them positive.
#[derive(Default)]
pub(super) struct Exclusions<'u>(BTreeMap<Vec<(AtomId, Num)>, Vec<Exclusion<'u>>>);

/// `divisor * m + constant` is no member of `set`, `m` the direction it is
/// kept under.
pub(super) struct Exclusion<'u> {
    divisor: Num,
    constant: Num,
    set: &'u [Num],
    why: Tags,
}

impl<'u> Exclusions<'u> {
    /// `lin` is no member of `set`, which is sorted.
    pub(super) fn insert(&mut self, lin: Lin, set: &'u [Num], why: Tags) {
        if lin.is_constant() {
            return;
        }
        let (direction, flipped) = direction(&lin);
        let divisor = lin.divisor();
        self.0.entry(direction).or_default().push(Exclusion {
            divisor: if flipped { divisor.neg() } else { divisor },
            constant: lin.constant,
            set,
            why,
        });
    }

    /// The trials an exclusion of `set`, whole, from an expression that is
    /// `lin` at every solution rests on, or `None` where there is none: with
    /// it, that `lin` is a member of `set` is contradictory.
    fn denies(&self, lin: &Lin, set: &[Num]) -> Option<&Tags> {
        let (direction, flipped) = direction(lin);
        let divisor = if flipped {
            lin.divisor().neg()
        } else {
            lin.divisor()
        };
        self.0
            .get(&direction)?
            .iter()
            .find(|exclusion| {
                exclusion.divisor == divisor
                    && exclusion.constant == lin.constant
                    && exclusion.set == set
            })
            .map(|exclusion| &exclusion.why)
    }

    /// Each tightened bound `e <= 0` made `e + 1 <= 0` while the value `e`
    /// ends at is excluded.
    pub(super) fn strengthen(&self, inequalities: &mut [(Lin, Tags)]) {
        if self.0.is_empty() {
            return;
        }
        for (bound, why) in inequalities {
            // The bound's coefficients are coprime, so its terms take the
            // value `-constant` where it ends.
            let (direction, flipped) = direction(bound);
            while let Some(exclusion) = self.excluding(&direction, flipped, &bound.constant.neg()) {
                bound.constant = bound.constant.plus(&Num::ONE);
                why.union(&exclusion.why);
            }
        }
    }

    /// The first value from `value` on, going by `step`, that no literal
    /// excludes of the terms of `form`, whose coefficients are coprime.
    fn admitted(&self, form: &Lin, mut value: Num, step: &Num) -> Num {
        let (direction, flipped) = direction(form);
        while self.excluding(&direction, flipped, &value).is_some() {
            value = value.plus(step);
        }
        value
    }

    /// The literal that excludes `value` of terms with coprime coefficients
    /// that point along `direction`, or against it where `flipped`.
    fn excluding(
        &self,
        direction: &[(AtomId, Num)],
        flipped: bool,
        value: &Num,
    ) -> Option<&Exclusion<'u>> {
        let along = if flipped { value.neg() } else { value.clone() };
        self.0.get(direction)?.iter().find(|exclusion| {
            exclusion
                .set
                .binary_search(&exclusion.divisor.times(&along).plus(&exclusion.constant))
                .is_ok()
        })
    }
}

/// The terms of `lin` over their common divisor with the first coefficient
/// positive, and whether that turned their signs.
fn direction(lin: &Lin) -> (Vec<(AtomId, Num)>, bool) {
    let divisor = lin.divisor();
    let flipped = lin
        .terms
        .first()
        .is_some_and(|(_, coefficient)| coefficient.is_negative());
    let divisor = if flipped { divisor.neg() } else { divisor };
    let terms = lin
        .terms
        .iter()
        .map(|(atom, coefficient)| (*atom, coefficient.div_exact(&divisor).unwrap_or_default()))
        .collect();
    (terms, flipped)
}

/// `lin <= 0` divided by its coefficients' common divisor, the bound
/// floored: exact over the integers, the tightening each literal gets.
pub(super) fn tightened(lin: Lin) -> Lin {
    let divisor = lin.divisor();
    if divisor.is_zero() || divisor == Num::ONE {
        return lin;
    }
    // sum + c <= 0, so sum <= -c, and sum / g <= floor(-c / g).
    let bound = lin.constant.neg().div_floor(&divisor).unwrap_or_default();
    Lin {
        terms: lin
            .terms
            .iter()
            .map(|(atom, value)| (*atom, value.div_exact(&divisor).unwrap_or_default()))
            .collect(),
        constant: bound.neg(),
    }
}

/// `lin <= 0` divided by the common divisor of its coefficients and its
/// constant, which keeps its rational solutions.
fn reduced(lin: Lin) -> Lin {
    let divisor = lin.divisor().gcd(&lin.constant);
    if divisor.is_zero() || divisor == Num::ONE {
        return lin;
    }
    Lin {
        terms: lin
            .terms
            .iter()
            .map(|(atom, value)| (*atom, value.div_exact(&divisor).unwrap_or_default()))
            .collect(),
        constant: lin.constant.div_exact(&divisor).unwrap_or_default(),
    }
}

/// A set of inequalities `terms + c <= 0` that keeps, of those whose terms
/// point one way, only the tightest: the one whose constant is greatest
/// against its terms' common divisor. A looser one follows from it, so the
/// set has the same rational solutions.
#[derive(Default)]
struct Inequalities(BTreeMap<Vec<(AtomId, Num)>, (Lin, Tags)>);

impl Inequalities {
    fn insert(&mut self, inequality: Lin, why: Tags) {
        let divisor = inequality.divisor();
        let direction = inequality
            .terms
            .iter()
            .map(|(atom, coefficient)| (*atom, coefficient.div_exact(&divisor).unwrap_or_default()))
            .collect::<Vec<_>>();
        match self.0.entry(direction) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert((inequality, why));
            }
            std::collections::btree_map::Entry::Occupied(mut entry) => {
                let (known, _) = entry.get();
                let looser = fraction_below(
                    &(known.constant.clone(), known.divisor()),
                    &(inequality.constant.clone(), divisor),
                );
                if looser {
                    entry.insert((inequality, why));
                }
            }
        }
    }

    /// Eliminates at once every atom but `keep` that only bounds of its own
    /// name, as most atoms are named by their type's range alone. `Err` where
    /// one's bounds cross.
    fn settle_alone(
        &mut self,
        keep: Option<AtomId>,
        mut trail: Option<&mut Trail>,
    ) -> Result<(), Tags> {
        let mut shared = keep.into_iter().collect::<BTreeSet<_>>();
        for direction in self.0.keys().filter(|direction| direction.len() > 1) {
            shared.extend(direction.iter().map(|(atom, _)| *atom));
        }
        let mut bounds: BTreeMap<AtomId, Bounds> = BTreeMap::new();
        for (direction, bound) in std::mem::take(&mut self.0) {
            match direction.as_slice() {
                [(atom, coefficient)] if !shared.contains(atom) => {
                    let (upper, lower) = bounds.entry(*atom).or_default();
                    *(if coefficient.is_positive() {
                        upper
                    } else {
                        lower
                    }) = Some(bound);
                }
                _ => {
                    self.0.insert(direction, bound);
                }
            }
        }
        for (atom, bounds) in bounds {
            if let Some(trail) = &mut trail {
                let ends = [&bounds.0, &bounds.1].into_iter().flatten();
                trail.push((atom, ends.map(|(bound, _)| bound.clone()).collect()));
            }
            let (Some((upper, upper_why)), Some((lower, lower_why))) = bounds else {
                continue;
            };
            let sum = upper
                .scaled(&lower.coefficient(atom).neg())
                .plus(&lower.scaled(&upper.coefficient(atom)));
            if sum.constant.is_positive() {
                let mut why = upper_why;
                why.union(&lower_why);
                return Err(why);
            }
        }
        Ok(())
    }
}

/// An atom's upper and lower bound.
type Bounds = (Option<(Lin, Tags)>, Option<(Lin, Tags)>);

/// The parts inequalities fall into, two that share an atom being in one:
/// each atom's part, named by one of its atoms.
pub(super) struct Parts(Vec<AtomId>);

impl Parts {
    pub(super) fn of<'l>(inequalities: impl Iterator<Item = &'l Lin> + Clone) -> Self {
        let end = inequalities
            .clone()
            .flat_map(Lin::atoms)
            .max()
            .map_or(0, |atom| atom + 1);
        let mut parts = Self((0..end).collect());
        for inequality in inequalities {
            let mut atoms = inequality.atoms();
            if let Some(first) = atoms.next() {
                let first = parts.of_atom(first);
                for atom in atoms {
                    let other = parts.of_atom(atom);
                    parts.0[other as usize] = first;
                }
            }
        }
        parts
    }

    /// The part of an atom one of the inequalities names.
    pub(super) fn of_atom(&mut self, mut atom: AtomId) -> AtomId {
        while self.0[atom as usize] != atom {
            let above = self.0[self.0[atom as usize] as usize];
            self.0[atom as usize] = above;
            atom = above;
        }
        atom
    }

    /// One past the greatest atom named.
    pub(super) const fn end(&self) -> usize {
        self.0.len()
    }
}

/// Fourier-Motzkin elimination of every atom but `keep`. A contradiction is
/// `Err` with the trials it rests on; otherwise the integer range the
/// inequalities leave `keep` (`ceil` of its least rational value and `floor`
/// of its greatest), or two `None` where there is no `keep`. Inequalities
/// that share no atom, directly or through others, are contradictory
/// together only where one part is, and only the part that names `keep`
/// bounds it, so each part is eliminated by itself.
pub(super) fn eliminate(
    inequalities: Vec<(Lin, Tags)>,
    keep: Option<AtomId>,
) -> Result<(Option<Num>, Option<Num>), Tags> {
    eliminate_along(inequalities, keep, None)
}

/// [`eliminate`], writing down in `trail` each atom as it is taken out.
pub(super) fn eliminate_along(
    inequalities: Vec<(Lin, Tags)>,
    keep: Option<AtomId>,
    mut trail: Option<&mut Trail>,
) -> Result<(Option<Num>, Option<Num>), Tags> {
    let mut parts = Parts::of(inequalities.iter().map(|(inequality, _)| inequality));
    let mut by_part: BTreeMap<Option<AtomId>, Vec<(Lin, Tags)>> = BTreeMap::new();
    for (inequality, why) in inequalities {
        let part = inequality.atoms().next().map(|atom| parts.of_atom(atom));
        by_part.entry(part).or_default().push((inequality, why));
    }
    let kept = keep
        .filter(|keep| (*keep as usize) < parts.end())
        .map(|keep| parts.of_atom(keep));
    let mut range = (None, None);
    for (part, inequalities) in by_part {
        let found = eliminate_part(inequalities, keep, trail.as_deref_mut())?;
        if part.is_some() && part == kept {
            range = found;
        }
    }
    Ok(range)
}

/// [`eliminate`] of inequalities that are one part.
fn eliminate_part(
    inequalities: Vec<(Lin, Tags)>,
    keep: Option<AtomId>,
    mut trail: Option<&mut Trail>,
) -> Result<(Option<Num>, Option<Num>), Tags> {
    let mut current = Inequalities::default();
    for (inequality, why) in inequalities {
        if inequality.is_constant() {
            if inequality.constant.is_positive() {
                return Err(why);
            }
            continue;
        }
        current.insert(inequality, why);
    }
    current.settle_alone(keep, trail.as_deref_mut())?;
    loop {
        // The atom with the fewest products, least identity first.
        let mut counts: BTreeMap<AtomId, (usize, usize)> = BTreeMap::new();
        for (inequality, _) in current.0.values() {
            for (atom, coefficient) in &inequality.terms {
                if Some(*atom) == keep {
                    continue;
                }
                let entry = counts.entry(*atom).or_default();
                if coefficient.is_positive() {
                    entry.0 += 1;
                } else {
                    entry.1 += 1;
                }
            }
        }
        let Some(atom) = counts
            .iter()
            .min_by_key(|(atom, (upper, lower))| (upper * lower, **atom))
            .map(|(atom, _)| *atom)
        else {
            break;
        };
        let mut upper = Vec::new();
        let mut lower = Vec::new();
        let mut next = Inequalities::default();
        for (inequality, why) in current.0.into_values() {
            let weight = inequality.coefficient(atom);
            if weight.is_positive() {
                upper.push((weight, inequality, why));
            } else if weight.is_negative() {
                lower.push((weight.neg(), inequality, why));
            } else {
                next.insert(inequality, why);
            }
        }
        for (up_weight, up, up_why) in &upper {
            for (low_weight, low, low_why) in &lower {
                let combined = reduced(up.scaled(low_weight).plus(&low.scaled(up_weight)));
                let mut why = up_why.clone();
                why.union(low_why);
                if combined.is_constant() {
                    if combined.constant.is_positive() {
                        return Err(why);
                    }
                    continue;
                }
                next.insert(combined, why);
            }
        }
        if let Some(trail) = &mut trail {
            trail.push((
                atom,
                upper
                    .into_iter()
                    .chain(lower)
                    .map(|(_, bound, _)| bound)
                    .collect(),
            ));
        }
        current = next;
    }
    // What is left names `keep` alone: a * t + b <= 0, a bound -b / a on t,
    // kept as a fraction with a positive denominator.
    let mut least: Option<(Num, Num, Tags)> = None;
    let mut greatest: Option<(Num, Num, Tags)> = None;
    for (inequality, why) in current.0.values() {
        let [(_, weight)] = inequality.terms.as_slice() else {
            continue;
        };
        if weight.is_positive() {
            // t <= -b / a.
            let bound = (inequality.constant.neg(), weight.clone());
            if greatest.as_ref().is_none_or(|(numerator, denominator, _)| {
                fraction_below(&bound, &(numerator.clone(), denominator.clone()))
            }) {
                greatest = Some((bound.0, bound.1, why.clone()));
            }
        } else {
            // t >= b / -a.
            let bound = (inequality.constant.clone(), weight.neg());
            if least.as_ref().is_none_or(|(numerator, denominator, _)| {
                fraction_below(&(numerator.clone(), denominator.clone()), &bound)
            }) {
                least = Some((bound.0, bound.1, why.clone()));
            }
        }
    }
    if let (Some((low, low_denominator, low_why)), Some((high, high_denominator, high_why))) =
        (&least, &greatest)
        && fraction_below(
            &(high.clone(), high_denominator.clone()),
            &(low.clone(), low_denominator.clone()),
        )
    {
        let mut why = low_why.clone();
        why.union(high_why);
        return Err(why);
    }
    Ok((
        least.and_then(|(numerator, denominator, _)| numerator.div_ceil(&denominator)),
        greatest.and_then(|(numerator, denominator, _)| numerator.div_floor(&denominator)),
    ))
}

/// Whether the fraction `left` is below `right`, both denominators positive.
fn fraction_below(left: &(Num, Num), right: &(Num, Num)) -> bool {
    left.0.times(&right.1) < right.0.times(&left.1)
}

/// The calls of the theory on this thread, whichever judgment made them.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    use super::TheoryWork;

    thread_local! {
        static WORK: Cell<TheoryWork> = const { Cell::new(TheoryWork { calls: 0, literals: 0 }) };
    }

    pub(super) fn add(literals: usize) {
        WORK.with(|work| {
            let TheoryWork {
                calls,
                literals: before,
            } = work.get();
            work.set(TheoryWork {
                calls: calls + 1,
                literals: before + literals,
            });
        });
    }

    /// The work since it was last taken.
    pub(crate) fn take() -> TheoryWork {
        WORK.with(Cell::take)
    }

    /// Makes the work since it was last taken `work`.
    pub(crate) fn put(work: TheoryWork) {
        WORK.with(|counted| counted.set(work));
    }
}
