//! DER-1 step 1's clauses: each range clause of the state [REL-1], and each
//! instance a certificate's step states at written values [PRF-2], over the
//! problem's atoms.
//!
//! A clause's subscripted read keeps the version it is read at, whatever left
//! that version: an instance reads it at its own subscripts, and step 2 opens
//! the value there [DER-1, STATE-3]. A read of the problem selects the
//! clause's read where it is that read at some subscripts. Which subscripts
//! those can be shows in the reads the clause's read comes down to, once its
//! definitions by cases are opened: one names the subscript in its own path,
//! at the place itself or, below a slice or a row that moves elements, a
//! fixed distance from it. A read with no subscript is the atom of the value
//! it names at the clause's point. Each conclusion holds where its own reads
//! and the reads of the ranges and guards are defined [REL-4]: each subscript
//! within its length, the constant the length's cell fixes where it fixes one
//! [MSR-1], and each payload read where its variant is held.
//!
//! An `unchanged` conclusion reads two versions of one place whole. A read of
//! the problem below the place, in either version, selects the clause's
//! tuples as a read of the place itself does, and the instance gives the
//! equality of the two versions' reads along that read's path [DER-1].
//!
//! A clause one of whose reads the state names no value for, or whose
//! relation is no conjunction of comparisons, stops the judgment as
//! unsupported. Leaving a clause out would also leave its instances out of
//! the structural ceilings.

use std::collections::{BTreeSet, HashSet};

use super::super::super::number::Num;
use super::super::super::relation::{
    Atom, Bound, CompareOp, Linear, RangeClause, RangePart, Read, ReadCheck, ReadCondition,
    Relation, Root, Shared, Step as ReadStep, WholeAtom,
};
use super::super::super::state::conditions::ConditionId;
use super::super::super::state::facts::{ClauseRoots, Instance};
use super::super::super::state::fixed_measure;
use super::super::super::state::values::{Node, Step, ValueId};
use super::super::super::state::{Point, StateFailure};
#[cfg(test)]
use super::super::super::tallies::{self, Tally};
use super::super::instances::{
    Clause, Conclusion, Key, PathBelow, Reads, SelectionKey, Template, TemplateLiteral, Whole,
};
use super::super::literal::{AtomId, Lin, Literal, Rel};
use super::super::search::Problem;
use super::super::theory::AtomKind;
use super::{AtomKey, Base, Former};
use crate::semantic::model::{CheckedMeasure, MeasureCell};

/// The clauses step 1 instantiates, and the instances the facts state at
/// written values, each with its values' expressions.
pub(crate) type RangeClauses = (Vec<Clause>, Vec<(Clause, Vec<Lin>)>);

/// The first of the arbitrary integers that stand for a clause's subscripts
/// while its read is formed; those before it are a posed clause's bound
/// variables.
const PLACES: u32 = 2;

/// A subscripted read of a clause and how a read of the problem selects it.
#[derive(Clone, Debug)]
pub(super) struct ClauseRead {
    read: Read,
    at: Point,
    roots: ClauseRoots,
    /// The read at arbitrary subscripts.
    value: ValueId,
    /// The iteration it is read in; 0 where it is one read in both.
    copy: u8,
    /// Whether the read is one of its version's own reads, with no definition
    /// by cases: a read of its version along its path then is one of its
    /// reads.
    direct: bool,
    /// Whether an `unchanged` conclusion reads it whole, so that a read of
    /// the problem below it selects its subscripts too.
    whole: bool,
    forms: Vec<ReadForm>,
}

/// A read of a version among the problem's atoms.
#[derive(Clone, Debug)]
pub(super) struct VersionRead {
    atom: AtomId,
    copy: u8,
    path: Vec<Step>,
}

/// One read a clause's read comes down to, and, for each subscript of the
/// clause's read, where that read's path names it and by how much more.
#[derive(Clone, Debug)]
struct ReadForm {
    base: u32,
    own: Vec<Option<(usize, ValueId)>>,
}

impl Former<'_, '_> {
    /// [PRF-1] the first repetition among named range steps. Compare the
    /// substituted rules, so different declarations and different binders
    /// can still state one instance. All steps share the same atom table.
    pub(crate) fn repeated_instance(
        mut self,
        steps: &[(usize, &Instance)],
    ) -> Result<Option<(usize, usize)>, StateFailure> {
        let mut formed = Vec::new();
        for &(index, instance) in steps {
            if let Some(clause) = self.translate_clause(&instance.clause, instance.at, &instance.roots, true)? {
                formed.push((index, clause, self.values(&instance.values)?));
            }
        }
        let mut seen = std::collections::BTreeMap::new();
        for (index, clause, tuple) in formed {
            let mut rules = self
                .instance(&clause, &tuple)?
                .into_iter()
                .map(|mut rule| {
                    for literal in rule.guards.iter_mut().chain(&mut rule.conclusions) {
                        literal.orient();
                    }
                    rule.guards.sort_unstable();
                    rule.guards.dedup();
                    (rule.guards, rule.conclusions)
                })
                .collect::<Vec<_>>();
            rules.sort_unstable();
            rules.dedup();
            if let Some(first) = seen.insert(rules, index) {
                return Ok(Some((first, index)));
            }
        }
        Ok(None)
    }

    /// The state's range clauses and the instances the facts state, over
    /// the problem's atoms, each under the conditions of the joins that guard
    /// it.
    pub(crate) fn range_clauses(&mut self) -> Result<Option<RangeClauses>, StateFailure> {
        let mut clauses = Vec::new();
        for fact in std::mem::take(&mut self.range_facts) {
            self.set_copy(fact.copy);
            let Some(mut clause) = self.guarded_clause(fact.under, &fact.clause, fact.at, &fact.roots)? else {
                return Ok(None);
            };
            if let Some(route) = fact.route {
                let Some((selection, _)) = self.stated(&route)? else {
                    return Err(StateFailure("a routed range clause needs a result selection".to_owned()));
                };
                clause.guards.extend(selection.iter().map(literal_template));
            }
            clauses.push(clause);
        }
        let mut instances = Vec::new();
        for (copy, under, instance) in std::mem::take(&mut self.instances) {
            self.set_copy(copy);
            let Some(clause) = self.guarded_clause(under, &instance.clause, instance.at, &instance.roots)? else {
                return Ok(None);
            };
            instances.push((clause, self.values(&instance.values)?));
        }
        self.set_copy(0);
        Ok(Some((clauses, instances)))
    }

    /// The instance `instance` states, as a goal: its clause over the
    /// problem's atoms and its values' expressions; `None` where the clause
    /// forms over none.
    pub(crate) fn instance_goal(&mut self, instance: &Instance) -> Result<Option<(Clause, Vec<Lin>)>, StateFailure> {
        let Some(clause) = self.clause(&instance.clause, instance.at, &instance.roots)? else {
            return Ok(None);
        };
        Ok(Some((clause, self.values(&instance.values)?)))
    }

    fn values(&mut self, values: &[ValueId]) -> Result<Vec<Lin>, StateFailure> {
        values.iter().map(|value| self.lin(AtomKey::Value(*value))).collect()
    }

    /// `clause` under `under`.
    fn guarded_clause(
        &mut self,
        under: Option<ConditionId>,
        clause: &RangeClause<Read>,
        at: Point,
        roots: &ClauseRoots,
    ) -> Result<Option<Clause>, StateFailure> {
        let Some(mut formed) = self.clause(clause, at, roots)? else {
            return Ok(None);
        };
        formed.under = self.under(under)?;
        Ok(Some(formed))
    }

    /// A lifted clause and its endpoint obligations apply only along
    /// the carrying path [INV-2]. Only earlier ranges constrain a binder
    /// endpoint, even when the binder's own range is empty [REL-3].
    fn prefix(
        &mut self,
        clause: &RangeClause<Read>,
        at: Point,
        roots: &ClauseRoots,
        scope: usize,
    ) -> Result<Option<Clause>, StateFailure> {
        let mut ranges = Vec::with_capacity(scope);
        for (lower, upper) in &clause.binders[..scope] {
            let (Some(lower), Some(upper)) = (self.linear(at, roots, lower)?, self.linear(at, roots, upper)?) else {
                return Ok(None);
            };
            ranges.push((lower, upper));
        }
        let Some(guards) = self.defined(at, roots, &clause.path_reads)? else {
            return Ok(None);
        };
        Ok(Some(Clause { ranges, guards, ..Clause::default() }))
    }

    /// An endpoint owes its read under earlier binders. A named argument
    /// owes its read directly in the entering state [REL-4, REL-6].
    pub(crate) fn read_goal(
        &mut self,
        prefix: Option<(&RangeClause<Read>, usize)>,
        at: Point,
        roots: &ClauseRoots,
        check: &ReadCheck<Read>,
    ) -> Result<Option<Clause>, StateFailure> {
        self.clause_offsets.clear();
        let mut goal = match prefix {
            Some((clause, scope)) => {
                let Some(goal) = self.prefix(clause, at, roots, scope)? else { return Ok(None) };
                goal
            }
            None => Clause::default(),
        };
        let position = check.selection.steps.len() - 1;
        let Some(literal) = self.read_condition(at, roots, &check.selection, position, check.condition)? else {
            return Ok(None);
        };
        goal.conclusions.push(Conclusion { literal, defined: Vec::new(), unchanged: false });
        Ok(Some(goal))
    }

    /// `clause`, read at `at` with `roots`, over the problem's atoms.
    pub(crate) fn clause(&mut self, clause: &RangeClause<Read>, at: Point, roots: &ClauseRoots) -> Result<Option<Clause>, StateFailure> {
        self.translate_clause(clause, at, roots, false)
    }

    /// Only repetition uses the comparison before tightening. Both
    /// translations use the same ranges, read identities and domains.
    fn translate_clause(
        &mut self,
        clause: &RangeClause<Read>,
        at: Point,
        roots: &ClauseRoots,
        for_repetition: bool,
    ) -> Result<Option<Clause>, StateFailure> {
        self.clause_offsets.clear();
        let Some(mut formed) = self.prefix(clause, at, roots, clause.binders.len())? else {
            return Ok(None);
        };
        let written = |part| if for_repetition { clause.written.get(&part) } else { None };
        for (index, guard) in clause.guards.iter().enumerate() {
            let Some(literals) = self.part(at, roots, guard, written(RangePart::Guard(index)))? else {
                return Ok(None);
            };
            formed.guards.extend(literals);
        }
        // The reads of the ranges and the guards are owed by every
        // conclusion.
        let mut shared = Vec::new();
        for (lower, upper) in &clause.binders {
            linear_reads(lower, &mut shared);
            linear_reads(upper, &mut shared);
        }
        for endpoint in &clause.endpoints {
            if !self.keep_reads(at, roots, &endpoint.reads, &mut shared, &mut formed.cancelled)? {
                return Ok(None);
            }
        }
        for guard in &clause.guards {
            owed_reads(guard, &clause.guard_reads, &mut shared);
        }
        if !self.keep_reads(at, roots, &clause.guard_reads, &mut shared, &mut formed.cancelled)? {
            return Ok(None);
        }
        for (index, conclusion) in clause.conclusions.iter().enumerate() {
            let Some(literals) = self.part(at, roots, conclusion, written(RangePart::Conclusion(index)))? else {
                return Ok(None);
            };
            let mut reads = shared.clone();
            owed_reads(conclusion, &clause.conclusion_reads[index], &mut reads);
            if !self.keep_reads(at, roots, &clause.conclusion_reads[index], &mut reads, &mut formed.cancelled)? {
                return Ok(None);
            }
            let Some(defined) = self.defined(at, roots, &reads)? else {
                return Ok(None);
            };
            for literal in literals {
                formed.conclusions.push(Conclusion {
                    literal,
                    defined: defined.clone(),
                    unchanged: states_unchanged(conclusion),
                });
            }
        }
        Ok(Some(formed))
    }

    /// Keep the exact DER-1 coefficients through substitution. A strict
    /// inequality already includes the unit offset in its written bound.
    fn part(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        relation: &Relation<Read>,
        written: Option<&Bound<Read>>,
    ) -> Result<Option<Vec<TemplateLiteral>>, StateFailure> {
        let Some(bound) = written else {
            return self.clause_literals(at, roots, relation, true);
        };
        let (terms, constant) = bound.sum.parts();
        let mut lin = Template::constant(constant.clone());
        for (read, coefficient) in terms {
            let Some(term) = self.read(at, roots, read)? else { return Ok(None) };
            add_scaled(&mut lin, &term, coefficient);
        }
        let rel = match bound.op {
            CompareOp::Le => Rel::Le,
            CompareOp::Eq => Rel::Eq,
            CompareOp::Ne => Rel::Ne,
        };
        Ok(Some(vec![TemplateLiteral { lin, rel, whole: None }]))
    }

    /// Restore reads absent from the normalized comparison. A tag,
    /// projection or whole selection already includes its prefix.
    fn keep_reads(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        written: &[Read],
        reads: &mut Vec<Read>,
        cancelled: &mut Vec<Template>,
    ) -> Result<bool, StateFailure> {
        for read in written {
            if reads.iter().any(|other| {
                other.root == read.root && other.version == read.version && other.steps.starts_with(&read.steps)
            }) {
                continue;
            }
            let Some(term) = self.read(at, roots, read)? else {
                return Ok(false);
            };
            cancelled.push(term);
            read_reads(read, reads);
        }
        Ok(true)
    }

    /// The literals whose conjunction is `relation`, or its negation where
    /// not `positive`, a disjunction being one truth value [DER-1]; `None`
    /// for a relation that names what the clause's problem has no atom for.
    fn clause_literals(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        relation: &Relation<Read>,
        positive: bool,
    ) -> Result<Option<Vec<TemplateLiteral>>, StateFailure> {
        Ok(match relation {
            Relation::True if positive => Some(Vec::new()),
            Relation::False if !positive => Some(Vec::new()),
            Relation::True | Relation::False => Some(vec![TemplateLiteral {
                lin: Template::constant(Num::ONE),
                rel: Rel::Le,
                whole: None,
            }]),
            Relation::Not(inner) => self.clause_literals(at, roots, inner, !positive)?,
            Relation::And(parts) | Relation::Or(parts) if matches!(relation, Relation::And(_)) == positive => {
                let mut all = Vec::new();
                for part in parts {
                    let Some(literals) = self.clause_literals(at, roots, part, positive)? else {
                        return Ok(None);
                    };
                    all.extend(literals);
                }
                Some(all)
            }
            Relation::Atom(Atom::Compare(atom)) => {
                let mut lin = Template::constant(atom.constant().clone());
                for (read, coefficient) in atom.terms() {
                    let Some(term) = self.read(at, roots, read)? else {
                        return Ok(None);
                    };
                    add_scaled(&mut lin, &term, coefficient);
                }
                // Over the integers, `e > 0` is `1 - e <= 0`.
                let (lin, rel) = match (atom.op(), positive) {
                    (CompareOp::Le, true) => (lin, Rel::Le),
                    (CompareOp::Le, false) => {
                        let mut negated = Template::constant(Num::ONE);
                        add_scaled(&mut negated, &lin, &Num::from(-1));
                        (negated, Rel::Le)
                    }
                    (CompareOp::Eq, true) | (CompareOp::Ne, false) => (lin, Rel::Eq),
                    (CompareOp::Ne, true) | (CompareOp::Eq, false) => (lin, Rel::Ne),
                };
                Some(vec![TemplateLiteral { lin, rel, whole: None }])
            }
            Relation::And(_) | Relation::Or(_) => {
                let mut members = Vec::new();
                self.clause_members(at, roots, relation, positive, &mut members)?
                    .then(|| vec![TemplateLiteral::any(members, true)])
            }
            Relation::Xor(sides) => {
                let mut ways = Vec::with_capacity(2);
                for holding in [0, 1] {
                    let way = [(&sides[holding], true), (&sides[1 - holding], false)];
                    let mut literals = Vec::new();
                    for (side, holds) in way {
                        let Some(side) = self.clause_literals(at, roots, side, holds)? else {
                            return Ok(None);
                        };
                        literals.extend(side);
                    }
                    ways.push(all_of(literals));
                }
                Some(vec![TemplateLiteral::any(ways, positive)])
            }
            Relation::Atom(Atom::Whole(atom)) => self.clause_whole(at, roots, atom, positive)?,
            Relation::Atom(Atom::Domain(_)) => None,
        })
    }

    /// The one literal of an equality of two values compared whole, or of its
    /// negation where not `positive`.
    fn clause_whole(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        atom: &WholeAtom<Read>,
        positive: bool,
    ) -> Result<Option<Vec<TemplateLiteral>>, StateFailure> {
        let [left, right] = atom.operands();
        let (Some(lin), Some(other)) = (self.linear(at, roots, left)?, self.linear(at, roots, right)?) else {
            return Ok(None);
        };
        Ok(Some(vec![TemplateLiteral {
            lin,
            rel: if atom.equal() == positive { Rel::Eq } else { Rel::Ne },
            whole: Some(Box::new(Whole { other, unlisted: atom.unlisted() })),
        }]))
    }

    /// Adds the literal of each member of the disjunction that `relation`, or
    /// its negation where not `positive`, is, the members of one nested in it
    /// in its place; `false` where [`Self::clause_literals`] gives none.
    fn clause_members(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        relation: &Relation<Read>,
        positive: bool,
        members: &mut Vec<TemplateLiteral>,
    ) -> Result<bool, StateFailure> {
        match relation {
            Relation::Not(inner) => return self.clause_members(at, roots, inner, !positive, members),
            Relation::And(parts) | Relation::Or(parts) if matches!(relation, Relation::Or(_)) == positive => {
                for part in parts {
                    if !self.clause_members(at, roots, part, positive, members)? {
                        return Ok(false);
                    }
                }
            }
            _ => {
                let Some(literals) = self.clause_literals(at, roots, relation, positive)? else {
                    return Ok(false);
                };
                members.push(all_of(literals));
            }
        }
        Ok(true)
    }

    /// Where every read of `reads` is defined [REL-4]: each subscript at
    /// least zero and below the length of what it subscripts, and each
    /// payload read where its value holds the read's variant. `None` where
    /// what a read subscripts has no length.
    fn defined(&mut self, at: Point, roots: &ClauseRoots, reads: &[Read]) -> Result<Option<Vec<TemplateLiteral>>, StateFailure> {
        let mut defined: Vec<TemplateLiteral> = Vec::new();
        for read in reads {
            for (position, step) in read.steps.iter().enumerate() {
                for &condition in step.conditions() {
                    let Some(literal) = self.read_condition(at, roots, read, position, condition)? else {
                        return Ok(None);
                    };
                    if !defined.contains(&literal) {
                        defined.push(literal);
                    }
                }
            }
        }
        Ok(Some(defined))
    }

    /// The same [REL-4] atom, whether owed before a range goal or
    /// guarding a conclusion in an instance.
    fn read_condition(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        read: &Read,
        position: usize,
        condition: ReadCondition,
    ) -> Result<Option<TemplateLiteral>, StateFailure> {
        let prefix = || Read {
            steps: read.steps[..position].to_vec(),
            ..read.clone()
        };
        let literal = match (&read.steps[position], condition) {
            (ReadStep::Index(offset), ReadCondition::Nonnegative) => {
                let Some(subscript) = self.subscript(at, roots, offset)? else {
                    return Ok(None);
                };
                let mut lin = Template::constant(Num::ZERO);
                add_scaled(&mut lin, &subscript, &Num::from(-1));
                TemplateLiteral { lin, rel: Rel::Le, whole: None }
            }
            (ReadStep::Index(offset), ReadCondition::BelowLength) => {
                let Some(length) = self.length(at, roots, prefix())? else {
                    return Ok(None);
                };
                let Some(subscript) = self.subscript(at, roots, offset)? else {
                    return Ok(None);
                };
                let mut lin = Template::clone(&subscript);
                add_scaled(&mut lin, &length, &Num::from(-1));
                lin.constant = lin.constant.plus(&Num::ONE);
                TemplateLiteral { lin, rel: Rel::Le, whole: None }
            }
            (ReadStep::Payload { variant, .. }, ReadCondition::HasVariant) => {
                let mut tagged = prefix();
                tagged.steps.push(ReadStep::Tag);
                let Some(mut lin) = self.read(at, roots, &tagged)? else { return Ok(None) };
                lin.constant = lin.constant.minus(&Num::from(i128::from(*variant)));
                TemplateLiteral { lin, rel: Rel::Eq, whole: None }
            }
            _ => return Err(StateFailure("a definedness condition does not match its selection".to_owned())),
        };
        Ok(Some(literal))
    }

    /// [MSR-1, REL-4] A fixed length is its constant. Otherwise read the
    /// length of the storage or run that the subscript selects from.
    fn length(&mut self, at: Point, roots: &ClauseRoots, mut read: Read) -> Result<Option<Template>, StateFailure> {
        let Some(value) = self.unbound_read(at, roots, &read)? else {
            return Ok(None);
        };
        if let Some(ty) = self.state.type_of(value) {
            let Some(measured) = ty.measured() else { return Ok(None) };
            if CheckedMeasure::Length.cell(measured) == MeasureCell::Absent {
                return Ok(None);
            }
            if let Some(constant) = fixed_measure(ty, CheckedMeasure::Length) {
                return Ok(Some(Template::constant(Num::from(i128::from(constant)))));
            }
        } else if !self.state.is_run(value) {
            return Ok(None);
        }
        read.steps.push(ReadStep::Measure(CheckedMeasure::Length));
        self.read(at, roots, &read)
    }

    /// The value `read` names at `at` with every subscript of unknown value.
    fn unbound_read(&mut self, at: Point, roots: &ClauseRoots, read: &Read) -> Result<Option<ValueId>, StateFailure> {
        let indexes = read
            .steps
            .iter()
            .filter(|step| matches!(step, ReadStep::Index(_)))
            .count();
        let unspecified = self.state.unspecified();
        self.state.clause_read(at, roots, read, &vec![unspecified; indexes])
    }

    /// An affine sum of a clause's reads over the problem's atoms.
    fn linear(&mut self, at: Point, roots: &ClauseRoots, linear: &Linear<Read>) -> Result<Option<Template>, StateFailure> {
        let mut template = Template::constant(linear.constant.clone());
        for (read, coefficient) in &linear.terms {
            #[cfg(test)]
            tallies::add(Tally::Term);
            let Some(term) = self.read(at, roots, read)? else {
                return Ok(None);
            };
            add_scaled(&mut template, &term, coefficient);
        }
        Ok(Some(template))
    }

    /// [`Self::linear`] of a subscript, formed once in the clause however
    /// many reads hold it.
    fn subscript(
        &mut self,
        at: Point,
        roots: &ClauseRoots,
        offset: &Shared<Linear<Read>>,
    ) -> Result<Option<Shared<Template>>, StateFailure> {
        if let Some(formed) = self.clause_offsets.get(&offset.address()) {
            return Ok(formed.clone());
        }
        let formed = self.linear(at, roots, offset)?.map(Shared::new);
        self.clause_offsets.insert(offset.address(), formed.clone());
        Ok(formed)
    }

    /// One read of a clause over the problem's atoms: a bound variable, a
    /// subscripted read at its subscripts, or the atom of the value any other
    /// read names at `at`.
    fn read(&mut self, at: Point, roots: &ClauseRoots, read: &Read) -> Result<Option<Template>, StateFailure> {
        if let Root::Bound(bound) = read.root {
            return Ok(read.steps.is_empty().then(|| Template::key(Key::Bound(bound))));
        }
        if let Root::Apply(application) = &read.root
            && application.operands.iter().any(names_bound)
        {
            if application.row.is_product()
                && let [left, right] = application.operands.as_slice()
            {
                let (left, right) = (self.linear(at, roots, left)?, self.linear(at, roots, right)?);
                return Ok(left.zip(right).map(|(left, right)| Template::key(Key::Product([Shared::new(left), Shared::new(right)]))));
            }
            return Ok(None);
        }
        // A whole selection is the value it selects [MSR-3], whatever its
        // type.
        let whole = read.steps.last() == Some(&ReadStep::WholeSelection);
        let mut selection;
        let read = if whole {
            selection = read.clone();
            selection.steps.pop();
            &selection
        } else {
            read
        };
        let mut subscripts = Vec::new();
        for step in &read.steps {
            if let ReadStep::Index(offset) = step {
                let Some(subscript) = self.subscript(at, roots, offset)? else {
                    return Ok(None);
                };
                subscripts.push(subscript);
            }
        }
        if subscripts.is_empty() {
            let value = self.state.clause_read(at, roots, read, &[])?;
            return Ok(match value {
                Some(value) => Some(lin_template(&self.lin(AtomKey::Value(value))?)),
                None => None,
            });
        }
        let places = self.clause_read_places.get(&(at, read.clone())).cloned().unwrap_or_default();
        let known = places.into_iter().find(|place| {
            let (value, copy) = (self.clause_reads[*place].value, self.clause_reads[*place].copy);
            copy == self.copy_of(self.copy, AtomKey::Value(value)) && self.clause_reads[*place].roots == *roots
        });
        let base = match known {
            Some(known) => known,
            None => match self.clause_place(at, roots, read, subscripts.len())? {
                Placed::Unnamed => return Ok(None),
                // A fixed measure below a subscript is one value [MSR-1]. Its
                // selection still owes the subscript's bounds.
                Placed::Fixed(value) => return Ok(Some(lin_template(&self.lin(AtomKey::Value(value))?))),
                Placed::Read(place) => {
                    let known = self.clause_reads.len();
                    self.clause_reads.push(place);
                    self.clause_read_places.entry((at, read.clone())).or_default().push(known);
                    known
                }
            },
        };
        self.clause_reads[base].whole |= whole;
        let base = u32::try_from(base).map_err(|_| StateFailure("too many clause reads".to_owned()))?;
        Ok(Some(Template::key(Key::Read { base, subscripts })))
    }

    /// What `read` comes down to at `count` arbitrary subscripts.
    fn clause_place(&mut self, at: Point, roots: &ClauseRoots, read: &Read, count: usize) -> Result<Placed, StateFailure> {
        let mut places = Vec::with_capacity(count);
        for position in 0..count {
            let position = u32::try_from(position).map_err(|_| StateFailure("too many subscripts".to_owned()))?;
            places.push(self.state.binder(PLACES + position)?);
        }
        let Some(value) = self.state.clause_read(at, roots, read, &places)? else {
            return Ok(Placed::Unnamed);
        };
        let mut forms = Vec::new();
        let mut varies = false;
        let mut seen = BTreeSet::new();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            match self.state.node(value).clone() {
                Node::Cond { conditions, then, otherwise } => {
                    for operand in conditions.iter().flat_map(super::Condition::operands) {
                        varies |= self.place_in(operand, &places)?.is_some();
                    }
                    pending.extend([otherwise, then]);
                    continue;
                }
                Node::Select { arms, .. } => {
                    pending.extend(arms.into_iter().rev());
                    continue;
                }
                Node::ReadBack { read, written } => {
                    varies |= self.places_in(&read.path, &places)?;
                    pending.push(written);
                    continue;
                }
                // It names no read, and a problem that opens it is over the
                // atoms' ceiling [DER-2]. It varies where what it is formed
                // of does.
                Node::OverCeiling(unread) => {
                    for path in unread.paths() {
                        varies |= self.places_in(path, &places)?;
                    }
                    pending.extend_from_slice(unread.values());
                    continue;
                }
                _ => {}
            }
            let Some((base, indexes)) = self.read_base(self.copy, value)? else {
                continue;
            };
            let mut own = vec![None; count];
            for (position, index) in indexes.into_iter().enumerate() {
                if let Some((place, beyond)) = self.place_in(index, &places)? {
                    varies = true;
                    own[place].get_or_insert((position, beyond));
                }
            }
            if own.iter().any(Option::is_some) {
                let base = self.base_id(base);
                forms.push(ReadForm { base, own });
            }
        }
        if !varies {
            return Ok(Placed::Fixed(value));
        }
        let direct = !matches!(
            self.state.node(value),
            Node::Cond { .. } | Node::Select { .. } | Node::ReadBack { .. } | Node::OverCeiling(_)
        );
        Ok(Placed::Read(ClauseRead {
            read: read.clone(),
            at,
            roots: roots.clone(),
            value,
            copy: self.copy_of(self.copy, AtomKey::Value(value)),
            direct,
            whole: false,
            forms,
        }))
    }

    /// The numbers of the bases whose reads lie below those of the base
    /// `form`, with how many steps the latter takes.
    fn bases_below(&self, form: u32) -> (HashSet<u32>, usize) {
        let Some((above, _)) = self.bases.iter().find(|(_, id)| **id == form) else {
            return (HashSet::new(), 0);
        };
        let below = |base: &Base| {
            base.copy == above.copy
                && base.version == above.version
                && base.path.len() > above.path.len()
                && base.path.starts_with(&above.path)
        };
        let below = self.bases.iter().filter(|(base, _)| below(base)).map(|(_, id)| *id).collect();
        (below, above.path.len())
    }

    /// The values `value` may be by its definition by cases, `value` itself
    /// where it has none.
    fn cases_of(&self, value: ValueId) -> Vec<ValueId> {
        let mut cases = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if !seen.insert(value) {
                continue;
            }
            match self.state.node(value) {
                Node::Cond { then, otherwise, .. } => pending.extend([*otherwise, *then]),
                Node::Select { arms, .. } => pending.extend(arms.iter().rev()),
                Node::ReadBack { written, .. } => pending.push(*written),
                _ => cases.push(value),
            }
        }
        cases
    }

    /// The paths below the whole value of `atom` that the surveyed reads
    /// take, each with the iteration it is taken in. A value defined by
    /// cases is read along the paths its cases are, where the problem names
    /// its own read there.
    fn paths_below(&mut self, atom: AtomId) -> Result<Vec<(u8, Vec<Step>)>, StateFailure> {
        let Some((copy, AtomKey::Value(value))) = self.atom_keys.get(atom as usize).copied() else {
            return Ok(Vec::new());
        };
        let mut paths = Vec::new();
        for case in self.cases_of(value) {
            let Some((version, above)) = self.version_path(case)? else {
                continue;
            };
            let mut subscripts = Vec::new();
            for step in &above {
                if let Step::Index(index) = step {
                    subscripts.push(self.lin_at(copy, AtomKey::Value(*index))?);
                }
            }
            let Some(reads) = self.version_reads.get(&version) else {
                continue;
            };
            let mut found = Vec::new();
            for read in reads {
                if (copy == 0 || read.copy == 0 || copy == read.copy)
                    && read.path.len() > above.len()
                    && begins_with(&read.path, self.problem.atoms.get(read.atom as usize), &above, &subscripts)
                {
                    found.push((copy.max(read.copy), read.path[above.len()..].to_vec()));
                }
            }
            for (within, path) in found {
                if case != value {
                    let key = AtomKey::Value(self.state.sub(value, path.clone())?);
                    let named = (self.copy_of(within, key), key);
                    if !self.keys.get(&named).is_some_and(|atom| (*atom as usize) < self.surveyed) {
                        continue;
                    }
                }
                if !paths.contains(&(within, path.clone())) {
                    paths.push((within, path));
                }
            }
        }
        Ok(paths)
    }

    /// Whether a subscript of `path` is one of `places`, or a fixed distance
    /// from one.
    fn places_in(&mut self, path: &[Step], places: &[ValueId]) -> Result<bool, StateFailure> {
        for value in path.iter().flat_map(Step::values) {
            if self.place_in(value, places)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Which of `places` `index` is, and what it adds to it.
    fn place_in(&mut self, index: ValueId, places: &[ValueId]) -> Result<Option<(usize, ValueId)>, StateFailure> {
        if let Some(place) = places.iter().position(|place| *place == index) {
            return Ok(Some((place, self.state.sum(&[], &Num::ZERO)?)));
        }
        let Node::Sum { terms, constant } = self.state.node(index).clone() else {
            return Ok(None);
        };
        let found = terms.iter().find_map(|(value, coefficient)| {
            let place = places.iter().position(|place| place == value)?;
            (*coefficient == Num::ONE).then_some((place, *value))
        });
        let Some((place, value)) = found else {
            return Ok(None);
        };
        let beyond = terms.into_iter().filter(|(term, _)| *term != value).collect::<Vec<_>>();
        Ok(Some((place, self.state.sum(&beyond, &constant)?)))
    }
}

/// What a clause's subscripted read is.
enum Placed {
    /// The state names no value for it.
    Unnamed,
    /// One value whatever its subscripts.
    Fixed(ValueId),
    Read(ClauseRead),
}

impl Reads for Former<'_, '_> {
    fn problem(&mut self) -> &mut Problem {
        &mut self.problem
    }

    fn read(&mut self, read: u32, subscripts: &[Lin]) -> Result<Lin, StateFailure> {
        let place = self.clause_reads[read as usize].clone();
        let mut values = Vec::with_capacity(subscripts.len());
        for subscript in subscripts {
            values.push(self.value_of(subscript, place.copy)?);
        }
        let value = self
            .state
            .clause_read(place.at, &place.roots, &place.read, &values)?
            .ok_or_else(|| StateFailure(format!("a range clause's read {:?} names no value at an instance", place.read)))?;
        self.lin_at(place.copy, AtomKey::Value(value))
    }

    /// Its values name their iterations, so the product is one of both.
    fn product(&mut self, left: &Lin, right: &Lin) -> Result<Lin, StateFailure> {
        let (left, right) = (self.value_of(left, 0)?, self.value_of(right, 0)?);
        let product = self.state.product(left, right)?;
        self.lin_at(0, AtomKey::Value(product))
    }

    fn any(&mut self, members: Vec<Literal>) -> Result<AtomId, StateFailure> {
        let mut members = members.into_iter().map(|member| self.of_truth(member)).collect::<Vec<_>>();
        members.sort_unstable();
        members.dedup();
        Former::any(self, members)
    }

    /// A read of the problem that a clause's read comes down to gives the
    /// clause's subscripts. Where the clause's version is defined by cases,
    /// they select an instance only where the problem names the clause's read
    /// at them, whichever values were formed before. A clause of one iteration
    /// is read at the other's subscripts as that iteration's values.
    fn selected(&mut self, read: u32, position: usize) -> Result<Vec<Lin>, StateFailure> {
        let place = self.clause_reads[read as usize].clone();
        let mut out = Vec::new();
        for form in &place.forms {
            if form.own[position].is_none() {
                continue;
            }
            let (below, above) = if place.whole { self.bases_below(form.base) } else { (HashSet::new(), 0) };
            for index in 0..self.named_reads.len() {
                let (base, (copy, key)) = self.named_reads[index];
                let AtomKey::Value(value) = key else { continue };
                if base != form.base && !below.contains(&base) {
                    continue;
                }
                let Some((_, indexes)) = self.read_base(copy, value)? else {
                    continue;
                };
                let across = place.copy != 0 && place.copy != copy;
                let read_in = if across { place.copy } else { copy };
                let mut own = Vec::with_capacity(form.own.len());
                for found in &form.own {
                    own.push(match found {
                        Some((at, beyond)) => {
                            let index = if across { self.state.in_iteration(copy, indexes[*at])? } else { indexes[*at] };
                            Some(self.state.sum(&[(index, Num::ONE), (*beyond, Num::from(-1))], &Num::ZERO)?)
                        }
                        None => None,
                    });
                }
                let Some(selected) = own[position] else { continue };
                if !place.direct {
                    let Some(own) = own.into_iter().collect::<Option<Vec<_>>>() else {
                        continue;
                    };
                    let Some(mut whole) = self.state.clause_read(place.at, &place.roots, &place.read, &own)? else {
                        continue;
                    };
                    if base != form.base
                        && let Some((_, path)) = self.version_path(value)?
                    {
                        whole = self.state.sub(whole, path[above..].to_vec())?;
                    }
                    let key = AtomKey::Value(whole);
                    let named = (self.copy_of(read_in, key), key);
                    if !self.keys.contains_key(&named) {
                        continue;
                    }
                }
                out.push(self.lin_at(read_in, AtomKey::Value(selected))?);
            }
        }
        Ok(out)
    }

    /// A read with no definition by cases selects by its forms alone.
    fn selection(&self, read: u32, position: usize) -> Option<SelectionKey> {
        let place = &self.clause_reads[read as usize];
        place.direct.then(|| {
            place
                .forms
                .iter()
                .filter_map(|form| form.own[position].map(|(at, beyond)| (form.base, at, beyond)))
                .collect()
        })
    }

    fn survey(&mut self) -> Result<(), StateFailure> {
        while self.surveyed < self.atom_keys.len() {
            let atom = AtomId::try_from(self.surveyed).unwrap_or(AtomId::MAX);
            let (copy, key) = self.atom_keys[self.surveyed];
            self.surveyed += 1;
            if let AtomKey::Value(value) = key
                && let Some((version, path)) = self.version_path(value)?
            {
                self.version_reads.entry(version).or_default().push(VersionRead { atom, copy, path });
            }
        }
        Ok(())
    }

    fn below(&mut self, literal: &Literal, formed: &mut HashSet<PathBelow>) -> Result<Vec<Literal>, StateFailure> {
        // The two versions are one value where the literal names no two.
        let [(left, _), (right, _)] = literal.lin.terms.as_slice() else {
            return Ok(Vec::new());
        };
        let (Some((first, AtomKey::Value(one))), Some((second, AtomKey::Value(other)))) =
            (self.atom_keys.get(*left as usize).copied(), self.atom_keys.get(*right as usize).copied())
        else {
            return Ok(Vec::new());
        };
        let mut paths = self.paths_below(*left)?;
        paths.extend(self.paths_below(*right)?);
        let mut equalities = Vec::new();
        for (within, path) in paths {
            // The instance is of one iteration's values, so it says nothing
            // of a read in the other.
            if within != 0 && [first, second].iter().any(|own| *own != 0 && *own != within) {
                continue;
            }
            let one = AtomKey::Value(self.state.sub(one, path.clone())?);
            let other = AtomKey::Value(self.state.sub(other, path.clone())?);
            let copies = [self.copy_of(first.max(within), one), self.copy_of(second.max(within), other)];
            if !formed.insert((copies, path)) {
                continue;
            }
            let (one, other) = (self.lin_at(copies[0], one)?, self.lin_at(copies[1], other)?);
            equalities.push(Literal::equal(&one, &other));
        }
        Ok(equalities)
    }

    fn define(&mut self) -> Result<(), StateFailure> {
        self.open_values()
    }
}

/// Whether `relation` is an `unchanged` atom, the equality of two reads of
/// whole selections [MSR-3].
fn states_unchanged(relation: &Relation<Read>) -> bool {
    let Relation::Atom(Atom::Compare(atom)) = relation else {
        return false;
    };
    atom.op() == CompareOp::Eq && atom.terms().iter().any(|(read, _)| read.steps.last() == Some(&ReadStep::WholeSelection))
}

/// Whether `path`, the path of the read `kind`, begins with `above`, whose
/// subscripts over the problem's atoms are `subscripts`.
fn begins_with(path: &[Step], kind: Option<&AtomKind>, above: &[Step], subscripts: &[Lin]) -> bool {
    let own = match kind {
        Some(AtomKind::Read { subscripts, .. }) => subscripts.as_slice(),
        _ => &[],
    };
    let mut position = 0;
    path.iter().zip(above).all(|(step, above)| match (step, above) {
        (Step::Index(_), Step::Index(_)) => {
            let equal = own.get(position).is_some_and(|own| subscripts.get(position) == Some(own));
            position += 1;
            equal
        }
        _ => step == above,
    })
}

/// `template += factor * other`.
fn add_scaled(template: &mut Template, other: &Template, factor: &Num) {
    for (key, coefficient) in &other.terms {
        template.terms.push((key.clone(), coefficient.times(factor)));
    }
    template.constant = template.constant.plus(&other.constant.times(factor));
}

/// An expression over atoms as a clause's.
fn lin_template(lin: &Lin) -> Template {
    Template {
        terms: lin.terms.iter().map(|(atom, coefficient)| (Key::Atom(*atom), coefficient.clone())).collect(),
        constant: lin.constant.clone(),
    }
}

/// The one literal that every one of `literals` holds, several as the
/// negation of the disjunction of their negations [DER-1].
fn all_of(mut literals: Vec<TemplateLiteral>) -> TemplateLiteral {
    if literals.len() == 1 {
        return literals.remove(0);
    }
    TemplateLiteral::any(literals.into_iter().map(denied).collect(), false)
}

/// What holds where `literal`, a comparison, does not.
fn denied(literal: TemplateLiteral) -> TemplateLiteral {
    let (lin, rel) = match literal.rel {
        Rel::Eq => (literal.lin, Rel::Ne),
        Rel::Ne => (literal.lin, Rel::Eq),
        // Over the integers, `e > 0` is `1 - e <= 0`.
        rel => {
            let mut negated = Template::constant(Num::ONE);
            add_scaled(&mut negated, &literal.lin, &Num::from(-1));
            (negated, rel)
        }
    };
    TemplateLiteral { lin, rel, ..literal }
}

/// Adds the reads that `relation`, a guard or a conclusion, depends on
/// [REL-4], `written` being those it writes with a subscript or a payload
/// step. A disequality of two values, and an equality as a guard, is one
/// combination of its parts: a part's payload read says nothing where the
/// value holds another variant, so the relation depends on the two values it
/// compares and not on what is below them.
fn owed_reads(relation: &Relation<Read>, written: &[Read], reads: &mut Vec<Read>) {
    if matches!(relation, Relation::Atom(_)) {
        return relation_reads(relation, reads);
    }
    let mut own = Vec::new();
    relation_reads(relation, &mut own);
    for read in own {
        let above = written
            .iter()
            .filter(|above| {
                above.root == read.root && above.version == read.version && read.steps.starts_with(&above.steps)
            })
            .max_by_key(|above| above.steps.len());
        if let Some(owed) = above.filter(|owed| !reads.contains(owed)) {
            reads.push(owed.clone());
        }
    }
}

/// A literal over atoms as a clause's.
fn literal_template(literal: &Literal) -> TemplateLiteral {
    TemplateLiteral {
        lin: lin_template(&literal.lin),
        rel: literal.rel.clone(),
        whole: None,
    }
}

/// Whether `linear` reads a bound variable, in a term or below one.
fn names_bound(linear: &Linear<Read>) -> bool {
    linear_names_bound(linear, &mut HashSet::new())
}

/// [`names_bound`], where `walked` holds the shared values already found to
/// read none.
fn linear_names_bound(linear: &Linear<Read>, walked: &mut HashSet<usize>) -> bool {
    linear
        .terms
        .iter()
        .any(|(read, _)| read_names_bound(read, walked))
}

fn read_names_bound(read: &Read, walked: &mut HashSet<usize>) -> bool {
    if matches!(read.root, Root::Bound(_)) {
        return true;
    }
    if let Root::Apply(application) = &read.root
        && walked.insert(application.address())
        && application
            .operands
            .iter()
            .any(|operand| linear_names_bound(operand, walked))
    {
        return true;
    }
    read.steps.iter().any(|step| {
        matches!(step, ReadStep::Index(offset) if walked.insert(offset.address()) && linear_names_bound(offset, walked))
    })
}

/// Each read `linear` names, the reads of their subscripts after them.
fn linear_reads(linear: &Linear<Read>, reads: &mut Vec<Read>) {
    linear_reads_in(linear, reads, &mut HashSet::new());
}

/// Each read `relation` names, the reads of their subscripts after them.
fn relation_reads(relation: &Relation<Read>, reads: &mut Vec<Read>) {
    match relation {
        Relation::True | Relation::False => {}
        Relation::Not(inner) => relation_reads(inner, reads),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                relation_reads(part, reads);
            }
        }
        Relation::Xor(sides) => {
            for side in sides.iter() {
                relation_reads(side, reads);
            }
        }
        Relation::Atom(Atom::Compare(atom)) => {
            for (read, _) in atom.terms() {
                read_reads(read, reads);
            }
        }
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                linear_reads(operand, reads);
            }
        }
        Relation::Atom(Atom::Whole(atom)) => {
            for operand in atom.operands() {
                linear_reads(operand, reads);
            }
        }
    }
}

/// `read`, then each read one of its subscripts or its root's operands
/// names, those below a shared value the first time it is met.
fn read_reads(read: &Read, reads: &mut Vec<Read>) {
    read_reads_in(read, reads, &mut HashSet::new());
}

fn linear_reads_in(linear: &Linear<Read>, reads: &mut Vec<Read>, walked: &mut HashSet<usize>) {
    for (read, _) in &linear.terms {
        #[cfg(test)]
        tallies::add(Tally::Walk);
        read_reads_in(read, reads, walked);
    }
}

fn read_reads_in(read: &Read, reads: &mut Vec<Read>, walked: &mut HashSet<usize>) {
    if !reads.contains(read) {
        reads.push(read.clone());
    }
    if let Root::Apply(application) = &read.root
        && walked.insert(application.address())
    {
        for operand in &application.operands {
            linear_reads_in(operand, reads, walked);
        }
    }
    for step in &read.steps {
        if let ReadStep::Index(offset) = step
            && walked.insert(offset.address())
        {
            linear_reads_in(offset, reads, walked);
        }
    }
}
