//! DER-1 step 1, the instances of a problem's range facts, and DER-2's two
//! ceilings.
//!
//! A clause is a range fact over the problem's atoms, its bound variables
//! and reads of versions at affine subscripts. It is instantiated once at
//! each tuple whose every bound variable takes a value that a read already
//! in the problem selects through one of the clause's own reads whose
//! subscript is that bare bound variable, and then once more at each tuple
//! the reads of those instances select; an instance of the second round
//! forms no further instance. An instance asserts each conclusion where its
//! ranges and guards hold and every read that conclusion depends on is
//! defined, so each conclusion is one rule of the problem.
//!
//! An instance that asserts `P unchanged` [MSR-3] is formed besides at each
//! path below P that a read in the problem takes there in either version: it
//! asserts that the two versions' reads along that path are equal, and names
//! both. A clause that is owed forms none.
//!
//! A clause names each of its subscripted reads by a number, and [`Reads`]
//! says what the read is at an instance's subscripts: a clause over a version
//! a write or a join left keeps that version, and step 2 opens the value its
//! instance reads there as it opens any other. So one read of a version with
//! n writes behind it adds n definitions, however many of them its clause
//! would meet.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::super::number::Num;
use super::super::relation::{Relation, Shared};
use super::super::state::values::{Step, ValueId};
use super::super::state::{Evaluated, StateFailure};
#[cfg(test)]
use super::super::tallies::{self, Tally};
use super::literal::{AtomId, Lin, Literal, Rel};
use super::search::{Problem, Rule};

/// The most atoms a problem holds [DER-2].
pub(crate) const ATOMS: usize = 4096;
/// The most instances step 1 forms of one fact [DER-2].
pub(crate) const INSTANCES: usize = 256;

/// One of DER-2's ceilings; the atoms' is named where both are exceeded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Ceiling {
    Atoms,
    Instances,
}

/// A term of a clause.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Key {
    Atom(AtomId),
    /// A bound variable, by position.
    Bound(u32),
    /// The clause's read numbered `base` at the subscripts.
    Read {
        base: u32,
        subscripts: Vec<Shared<Template>>,
    },
    /// The clause's read numbered `applied` of a row's result, whose operands
    /// are these, one of them over a bound variable.
    Apply {
        applied: u32,
        operands: Vec<Shared<Template>>,
    },
}

/// An affine expression over a clause's terms.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Template {
    pub(crate) terms: Vec<(Key, Num)>,
    pub(crate) constant: Num,
}

impl Template {
    pub(crate) fn key(key: Key) -> Self {
        Self {
            terms: vec![(key, Num::ONE)],
            constant: Num::ZERO,
        }
    }

    pub(crate) fn constant(value: Num) -> Self {
        Self {
            terms: Vec::new(),
            constant: value,
        }
    }

    /// The bound variable this expression is, bare.
    fn bare(&self) -> Option<u32> {
        match self.terms.as_slice() {
            [(Key::Bound(bound), coefficient)]
                if *coefficient == Num::ONE && self.constant.is_zero() =>
            {
                Some(*bound)
            }
            _ => None,
        }
    }

    /// The reads this expression is over, a shared subscript's once however
    /// often `walked` has met it.
    fn reads<'a>(
        &'a self,
        out: &mut Vec<(u32, &'a [Shared<Template>])>,
        walked: &mut HashSet<usize>,
    ) {
        for (key, _) in &self.terms {
            #[cfg(test)]
            tallies::add(Tally::Walk);
            let below: &[_] = match key {
                Key::Atom(_) | Key::Bound(_) => &[],
                Key::Read { base, subscripts } => {
                    out.push((*base, subscripts));
                    subscripts
                }
                Key::Apply { operands, .. } => operands,
            };
            for template in below {
                if walked.insert(template.address()) {
                    template.reads(out, walked);
                }
            }
        }
    }

    /// Adds the bound variables this expression is over, a shared
    /// expression's once however often `walked` has met it.
    pub(crate) fn bounds(&self, out: &mut BTreeSet<u32>, walked: &mut HashSet<usize>) {
        for (key, _) in &self.terms {
            let below: &[_] = match key {
                Key::Atom(_) => &[],
                Key::Bound(bound) => {
                    out.insert(*bound);
                    &[]
                }
                Key::Read {
                    subscripts: below, ..
                }
                | Key::Apply {
                    operands: below, ..
                } => below,
            };
            for template in below {
                if walked.insert(template.address()) {
                    template.bounds(out, walked);
                }
            }
        }
    }
}

/// A comparison of a clause: `lin <= 0`, `lin == 0` or `lin != 0`; or, with
/// a `whole`, that the value `lin` and that other one are equal, `rel` being
/// `Eq`, or are not, it being `Ne`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct TemplateLiteral {
    pub(crate) lin: Template,
    pub(crate) rel: Rel,
    pub(crate) whole: Option<Box<Whole>>,
}

/// The other side of two values a clause compares whole [REL-1].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Whole {
    pub(crate) other: Template,
    /// Whether each instance of it puts the problem over the atoms' ceiling
    /// ([`Problem::unlisted`]).
    pub(crate) unlisted: bool,
}

impl TemplateLiteral {
    /// The reads of either side, as [`Template::reads`] gives them.
    fn reads<'a>(
        &'a self,
        out: &mut Vec<(u32, &'a [Shared<Template>])>,
        walked: &mut HashSet<usize>,
    ) {
        self.lin.reads(out, walked);
        if let Some(whole) = &self.whole {
            whole.other.reads(out, walked);
        }
    }
}

/// A guard or a conclusion of a clause: one comparison, or a relation that
/// its instances alone turn into literals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Stated {
    Literal(TemplateLiteral),
    Relation(Box<KeptRelation>),
}

/// A relation over the numbers of its reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct KeptRelation {
    pub(crate) relation: Relation<usize>,
    pub(crate) reads: Vec<Template>,
}

impl From<TemplateLiteral> for Stated {
    fn from(literal: TemplateLiteral) -> Self {
        Self::Literal(literal)
    }
}

impl Stated {
    /// The reads it is over, as [`Template::reads`] gives them.
    fn reads<'a>(
        &'a self,
        out: &mut Vec<(u32, &'a [Shared<Template>])>,
        walked: &mut HashSet<usize>,
    ) {
        match self {
            Self::Literal(literal) => literal.reads(out, walked),
            Self::Relation(kept) => {
                for read in &kept.reads {
                    read.reads(out, walked);
                }
            }
        }
    }
}

/// One conclusion of a clause, with the literals that state where the reads
/// it depends on are defined.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Conclusion {
    pub(crate) stated: Stated,
    pub(crate) defined: Vec<TemplateLiteral>,
    /// Whether it is an `unchanged` atom, the equality of two versions of
    /// one place read whole [MSR-3].
    pub(crate) unchanged: bool,
}

/// One range fact of the problem: `forall` bound variables in their ranges,
/// each `lower <= v < upper`, the conclusions where the guards hold.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Clause {
    /// What the joins the fact is under must have taken.
    pub(crate) condition: Vec<Literal>,
    pub(crate) under: Option<usize>,
    pub(crate) ranges: Vec<(Template, Template)>,
    pub(crate) guards: Vec<Stated>,
    /// Reads lost to cancellation still select tuples and count as reads
    /// when an instance is formed [DER-1, DER-2].
    pub(crate) cancelled: Vec<Template>,
    pub(crate) conclusions: Vec<Conclusion>,
}

impl Clause {
    /// For each bound variable, the (base, position) of each of the
    /// clause's own reads whose subscript there is that variable, bare.
    fn selectors(&self) -> BTreeMap<u32, Vec<(u32, usize)>> {
        let mut reads = Vec::new();
        let walked = &mut HashSet::new();
        for (lower, upper) in &self.ranges {
            lower.reads(&mut reads, walked);
            upper.reads(&mut reads, walked);
        }
        for read in &self.cancelled {
            read.reads(&mut reads, walked);
        }
        for guard in &self.guards {
            guard.reads(&mut reads, walked);
        }
        for conclusion in &self.conclusions {
            conclusion.stated.reads(&mut reads, walked);
            for defined in &conclusion.defined {
                defined.reads(&mut reads, walked);
            }
        }
        let mut selectors: BTreeMap<u32, Vec<(u32, usize)>> = BTreeMap::new();
        for (base, subscripts) in reads {
            for (position, subscript) in subscripts.iter().enumerate() {
                if let Some(bound) = subscript.bare() {
                    let entry = selectors.entry(bound).or_default();
                    if !entry.contains(&(base, position)) {
                        entry.push((base, position));
                    }
                }
            }
        }
        selectors
    }
}

/// For each read a clause's read comes down to: its base, and where its path
/// names the subscript asked for and by how much more.
pub(crate) type SelectionKey = Vec<(u32, usize, ValueId)>;

/// The rule of an instance that asserts an `unchanged` atom, and the paths
/// below the atom's place the instance is formed at.
type Asserted = (Rule, HashSet<PathBelow>);

/// A path below an `unchanged` atom's place, with the iteration each of the
/// two versions' reads along it is taken in [PAR-3]: 0 where the read is one
/// value in both.
pub(crate) type PathBelow = ([u8; 2], Vec<Step>);

/// What the shared expressions of a clause come to at one instance, so that
/// the instance walks each once however many of its literals are over it.
#[derive(Default)]
pub(crate) struct AtInstance {
    /// Each shared template's value over the atoms, by its address.
    lins: HashMap<usize, Lin>,
    /// The state's value of each application, by the iteration its values
    /// are named in.
    pub(crate) values: [Evaluated; 3],
}

/// A problem being formed with what its clauses' reads are in it. A clause's
/// read is named by the number its [`Key::Read`] gives it.
pub(crate) trait Reads {
    fn problem(&mut self) -> &mut Problem;

    /// The clause's read `read` at `subscripts`, which the problem names from
    /// now on.
    fn read(&mut self, read: u32, subscripts: &[Lin]) -> Result<Lin, StateFailure>;

    /// The clause's read `applied` of a row's result, at `values` of the
    /// bound variables.
    fn applied(
        &mut self,
        applied: u32,
        values: &[Lin],
        formed: &mut AtInstance,
    ) -> Result<Lin, StateFailure>;

    /// The literals whose conjunction is `relation`, whose terms are the
    /// numbers of `reads`.
    fn relation(
        &mut self,
        relation: &Relation<usize>,
        reads: &[Lin],
    ) -> Result<Vec<Literal>, StateFailure>;

    /// Each value the reads already in the problem select for the subscript
    /// at `position` of the clause's read `read` [DER-1].
    fn selected(&mut self, read: u32, position: usize) -> Result<Vec<Lin>, StateFailure>;

    /// What [`Self::selected`] reads of the clause's read `read` at
    /// `position`, where that alone decides its answer: two reads with the
    /// same key select the same values. `None` where more decides it.
    fn selection(&self, _read: u32, _position: usize) -> Option<SelectionKey> {
        None
    }

    /// Fixes the reads a round selects by: those the problem has now.
    fn survey(&mut self) -> Result<(), StateFailure> {
        Ok(())
    }

    /// What `literal`, the equality of two versions of one place read whole,
    /// gives below the place: for each path there that a read [`Self::survey`]
    /// fixed takes in either version and `formed` does not hold, the equality
    /// of the two versions' reads along it. Each path is added to `formed`,
    /// and the reads are the problem's from now on.
    fn below(
        &mut self,
        _literal: &Literal,
        _formed: &mut HashSet<PathBelow>,
    ) -> Result<Vec<Literal>, StateFailure> {
        Ok(Vec::new())
    }

    /// Select family instances after freezing the tuples and before
    /// publishing any clause selected in this round.
    fn families(
        &mut self,
        _rounds: &mut super::problem::FamilyRounds,
        _goal: &[Vec<Literal>],
    ) -> Result<(), StateFailure> {
        Ok(())
    }

    /// Step 2 for the values the instances formed so far name.
    fn define(&mut self) -> Result<(), StateFailure>;

    /// What `template` comes to at `values`, `formed` holding what the
    /// instance has formed there.
    fn instance_lin(
        &mut self,
        template: &Template,
        values: &[Lin],
        formed: &mut AtInstance,
    ) -> Result<Lin, StateFailure> {
        let mut out = Lin::constant(template.constant.clone());
        for (key, coefficient) in &template.terms {
            #[cfg(test)]
            tallies::add(Tally::Term);
            let term = match key {
                Key::Atom(atom) => Lin::atom(*atom),
                Key::Bound(bound) => values.get(*bound as usize).cloned().unwrap_or_default(),
                Key::Read { base, subscripts } => {
                    let mut at = Vec::with_capacity(subscripts.len());
                    for subscript in subscripts {
                        at.push(self.shared_lin(subscript, values, formed)?);
                    }
                    self.read(*base, &at)?
                }
                // The operands' reads are the problem's as well [DER-1].
                Key::Apply { applied, operands } => {
                    for operand in operands {
                        self.shared_lin(operand, values, formed)?;
                    }
                    self.applied(*applied, values, formed)?
                }
            };
            out = out.plus(&term.scaled(coefficient));
        }
        Ok(out)
    }

    /// [`Self::instance_lin`] of a shared expression, once in `formed`.
    fn shared_lin(
        &mut self,
        template: &Shared<Template>,
        values: &[Lin],
        formed: &mut AtInstance,
    ) -> Result<Lin, StateFailure> {
        if let Some(value) = formed.lins.get(&template.address()) {
            return Ok(value.clone());
        }
        let value = self.instance_lin(template, values, formed)?;
        formed.lins.insert(template.address(), value.clone());
        Ok(value)
    }

    fn instance_literal(
        &mut self,
        template: &TemplateLiteral,
        values: &[Lin],
        formed: &mut AtInstance,
    ) -> Result<Literal, StateFailure> {
        let lin = self.instance_lin(&template.lin, values, formed)?;
        if let Some(whole) = &template.whole {
            self.problem().unlisted |= whole.unlisted;
            let other = self.instance_lin(&whole.other, values, formed)?;
            return Ok(Literal::whole(lin, other, template.rel == Rel::Eq));
        }
        Ok(Literal {
            lin,
            rel: template.rel.clone(),
        })
    }

    /// The literals whose conjunction is `stated` at `values`.
    fn instance_stated(
        &mut self,
        stated: &Stated,
        values: &[Lin],
        formed: &mut AtInstance,
    ) -> Result<Vec<Literal>, StateFailure> {
        match stated {
            Stated::Literal(literal) => Ok(vec![self.instance_literal(literal, values, formed)?]),
            Stated::Relation(kept) => {
                let mut reads = Vec::with_capacity(kept.reads.len());
                for read in &kept.reads {
                    reads.push(self.instance_lin(read, values, formed)?);
                }
                self.relation(&kept.relation, &reads)
            }
        }
    }

    /// Step 1: the clauses' instances in two rounds, each a rule per
    /// literal of a conclusion. `Err` where one clause has more than its ceiling; the
    /// instances past it still add their reads, so that the atoms are
    /// counted over the whole problem [DER-2], until they pass their
    /// ceiling, and add no rule.
    fn instantiate(
        &mut self,
        clauses: &[Clause],
        most_atoms: usize,
        goal: &[Vec<Literal>],
    ) -> Result<Result<usize, Ceiling>, StateFailure> {
        let mut formed: Vec<BTreeSet<Vec<Lin>>> = vec![BTreeSet::new(); clauses.len()];
        // Each instance formed that asserts an `unchanged` atom, by clause,
        // with the paths below its place it is formed at.
        let mut whole: Vec<Vec<Asserted>> = vec![Vec::new(); clauses.len()];
        let mut most = 0;
        let mut over = false;
        let mut rounds = super::problem::FamilyRounds::default();
        for compared in [goal, &[][..]] {
            self.survey()?;
            let mut pending = Vec::new();
            for (index, clause) in clauses.iter().enumerate() {
                let selectors = clause.selectors();
                let bound_count = u32::try_from(clause.ranges.len()).unwrap_or(u32::MAX);
                let mut tuples: Vec<Vec<Lin>> = vec![Vec::new()];
                for bound in 0..bound_count {
                    let mut values = BTreeSet::new();
                    // A clause over an aggregate's parts reads each part at
                    // the bound variable, and all of them select alike.
                    let mut asked = BTreeSet::new();
                    for (read, position) in
                        selectors.get(&bound).map(Vec::as_slice).unwrap_or_default()
                    {
                        if self
                            .selection(*read, *position)
                            .is_some_and(|key| !asked.insert(key))
                        {
                            continue;
                        }
                        values.extend(self.selected(*read, *position)?);
                    }
                    tuples = tuples
                        .into_iter()
                        .flat_map(|tuple| {
                            values.iter().map(move |value| {
                                let mut tuple = tuple.clone();
                                tuple.push(value.clone());
                                tuple
                            })
                        })
                        .collect();
                }
                for tuple in tuples {
                    if formed[index].insert(tuple.clone()) {
                        pending.push((index, tuple));
                    }
                }
                most = most.max(formed[index].len());
                over |= formed[index].len() > INSTANCES;
            }
            self.families(&mut rounds, compared)?;
            for (index, tuple) in pending {
                if over && self.problem().atoms.len() > most_atoms {
                    return Ok(Err(Ceiling::Instances));
                }
                let rules = self.instance(&clauses[index], &tuple)?;
                for (conclusion, rule) in &rules {
                    if clauses[index].conclusions[*conclusion].unchanged {
                        whole[index].push((rule.clone(), HashSet::new()));
                    }
                }
                if !over {
                    self.problem()
                        .rules
                        .extend(rules.into_iter().map(|(_, rule)| rule));
                }
            }
            for (index, asserted) in whole.iter_mut().enumerate() {
                let mut count = formed[index].len();
                for (rule, paths) in asserted {
                    if over && self.problem().atoms.len() > most_atoms {
                        return Ok(Err(Ceiling::Instances));
                    }
                    let mut equalities = Vec::new();
                    for conclusion in &rule.conclusions {
                        equalities.extend(self.below(conclusion, paths)?);
                    }
                    count += paths.len();
                    over |= count > INSTANCES;
                    if !over {
                        self.problem()
                            .rules
                            .extend(equalities.into_iter().map(|equality| Rule {
                                condition: rule.condition.clone(),
                                under: rule.under,
                                guards: rule.guards.clone(),
                                conclusions: vec![equality],
                            }));
                    }
                }
                most = most.max(count);
            }
            self.define()?;
        }
        Ok(if over {
            Err(Ceiling::Instances)
        } else {
            Ok(most)
        })
    }

    /// The instance of `clause` at `tuple`, one value for each bound
    /// variable: a rule per literal of a conclusion, with the conclusion's
    /// number, asserting it where the ranges and the guards hold at the tuple
    /// and the reads the conclusion depends on are defined. Its reads are the
    /// problem's from now on.
    fn instance(
        &mut self,
        clause: &Clause,
        tuple: &[Lin],
    ) -> Result<Vec<(usize, Rule)>, StateFailure> {
        let formed = &mut AtInstance::default();
        for read in &clause.cancelled {
            self.instance_lin(read, tuple, formed)?;
        }
        let mut premises = Vec::new();
        for (bound, (lower, upper)) in clause.ranges.iter().enumerate() {
            let value = tuple.get(bound).cloned().unwrap_or_default();
            let lower = self.instance_lin(lower, tuple, formed)?;
            let upper = self.instance_lin(upper, tuple, formed)?;
            premises.push(Literal::at_most(&lower, &value));
            premises.push(Literal::below(&value, &upper));
        }
        for guard in &clause.guards {
            premises.extend(self.instance_stated(guard, tuple, formed)?);
        }
        let mut rules = Vec::with_capacity(clause.conclusions.len());
        for (number, conclusion) in clause.conclusions.iter().enumerate() {
            let mut guards = premises.clone();
            for defined in &conclusion.defined {
                guards.push(self.instance_literal(defined, tuple, formed)?);
            }
            for literal in self.instance_stated(&conclusion.stated, tuple, formed)? {
                let rule = Rule {
                    condition: clause.condition.clone(),
                    under: clause.under,
                    guards: guards.clone(),
                    conclusions: vec![literal],
                };
                rules.push((number, rule));
            }
        }
        Ok(rules)
    }

    /// The alternatives where the instance of `clause` at `tuple` fails: some
    /// conclusion's premises hold and the conclusion does not.
    fn instance_fails(
        &mut self,
        clause: &Clause,
        tuple: &[Lin],
    ) -> Result<Vec<Vec<Literal>>, StateFailure> {
        let mut alternatives = Vec::new();
        for (_, rule) in self.instance(clause, tuple)? {
            for conclusion in &rule.conclusions {
                for negated in conclusion.negation() {
                    let mut alternative = rule.guards.clone();
                    alternative.push(negated);
                    alternatives.push(alternative);
                }
            }
        }
        Ok(alternatives)
    }

    /// Step 1 over the clauses, then the ceiling the problem exceeds, if
    /// any: the atoms' where both are [DER-2]. `most_atoms` is the state's
    /// ceiling on the atoms, [`ATOMS`] but where a test lowers it.
    fn ceiling(
        &mut self,
        clauses: &[Clause],
        most_atoms: usize,
        goal: &[Vec<Literal>],
    ) -> Result<Option<Ceiling>, StateFailure> {
        let instances = self.instantiate(clauses, most_atoms, goal)?;
        if self.problem().size() > most_atoms {
            return Ok(Some(Ceiling::Atoms));
        }
        Ok(instances.err())
    }
}

impl Problem {
    /// The problem's size against DER-2: its atoms, each distinct exclusion
    /// counting its expression atom and one atom for each distinct member of
    /// its set. A join's
    /// inclusion of its selector in some inputs' numbers is no exclusion,
    /// and its members are integers. An equality whose parts are not listed
    /// is more than any number of atoms.
    pub(crate) fn size(&self) -> usize {
        let exclusions: BTreeSet<(&Lin, &[Num])> = self
            .given
            .iter()
            .map(|given| &given.literal)
            .chain(
                self.choices
                    .iter()
                    .flat_map(|choice| choice.alternatives.iter().flatten()),
            )
            .chain(
                self.rules
                    .iter()
                    .flat_map(|rule| rule.guards.iter().chain(&rule.conclusions)),
            )
            .filter_map(|literal| match &literal.rel {
                Rel::Excluded(set) => Some((&literal.lin, &set[..])),
                _ => None,
            })
            .collect();
        if self.unlisted {
            return usize::MAX;
        }
        self.atoms.len()
            + exclusions
                .iter()
                .map(|(_, set)| set.len() + 1)
                .sum::<usize>()
    }
}
