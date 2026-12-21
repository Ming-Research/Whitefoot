//! DER-1 step 1's clauses: each range clause of the state [REL-1], and each
//! instance a certificate's step states at written values [PRF-2], over the
//! problem's atoms.
//!
//! A clause's read whose path has subscripts is a read of a version along
//! that path, its subscripts left out, at the subscripts the clause writes:
//! the version and path are those the state gives the read at the clause's
//! point with every subscript of unknown value, so a read of the problem of
//! the same version along the same path is one the clause's reads select
//! [DER-1]. Every other read is the atom of the value it names at the
//! clause's point. Each conclusion holds where its own reads and the reads of
//! the ranges and guards are defined [REL-4]: each subscript within its
//! length, the constant the length's cell fixes where it fixes one [MSR-1],
//! and each payload read where its variant is held.
//!
//! A clause whose read names a value the state gives no such read for, such
//! as an element of storage some subscripts of which a write has replaced
//! since that version, or whose relation is no conjunction of comparisons,
//! stops the judgment as unsupported. Leaving a clause out would also
//! leave its instances out of the structural ceilings.

use super::super::super::relation::{
    Atom, Bound, CompareOp, Linear, RangeClause, RangePart, Read, ReadCheck, ReadCondition, Relation, Root, Step as ReadStep,
};
use super::super::super::state::facts::{ClauseRoots, Instance};
use super::super::super::state::values::ValueId;
use super::super::super::state::{Point, StateFailure};
use super::super::instances::{Clause, Conclusion, Key, Template, TemplateLiteral};
use super::super::literal::{Lin, Literal, Rel};
use super::super::number::Num;
use super::{AtomKey, Former, Guards};
use super::super::super::state::fixed_measure;
use crate::semantic::model::{CheckedMeasure, CheckedType, MeasureCell};

/// The clauses step 1 instantiates, and the instances the facts state at
/// written values, each with its values' expressions.
pub(crate) type RangeClauses = (Vec<Clause>, Vec<(Clause, Vec<Lin>)>);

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
                .problem
                .instance(&clause, &tuple)
                .into_iter()
                .map(|mut rule| {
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
            let Some(mut clause) = self.guarded_clause(&fact.guards, &fact.clause, fact.at, &fact.roots)? else {
                return Ok(None);
            };
            if let Some(route) = fact.route {
                let Some((alternatives, _)) = self.plain(&route)? else {
                    return Err(StateFailure("a routed range clause needs a result selection".to_owned()));
                };
                let [selection] = alternatives.as_slice() else {
                    return Err(StateFailure("a result selection must name one variant".to_owned()));
                };
                clause.guards.extend(selection.iter().map(literal_template));
            }
            clauses.push(clause);
        }
        let mut instances = Vec::new();
        for (guards, instance) in std::mem::take(&mut self.instances) {
            let Some(clause) = self.guarded_clause(&guards, &instance.clause, instance.at, &instance.roots)? else {
                return Ok(None);
            };
            instances.push((clause, self.values(&instance.values)?));
        }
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

    /// `clause` with the conditions of the joins in `guards` among its
    /// guards.
    fn guarded_clause(
        &mut self,
        guards: &Guards,
        clause: &RangeClause<Read>,
        at: Point,
        roots: &ClauseRoots,
    ) -> Result<Option<Clause>, StateFailure> {
        let Some(mut formed) = self.clause(clause, at, roots)? else {
            return Ok(None);
        };
        for premise in self.join_premises(guards)? {
            formed.guards.push(literal_template(&premise));
        }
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
        goal.conclusions.push(Conclusion { literal, defined: Vec::new() });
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
            relation_reads(guard, &mut shared);
        }
        if !self.keep_reads(at, roots, &clause.guard_reads, &mut shared, &mut formed.cancelled)? {
            return Ok(None);
        }
        for (index, conclusion) in clause.conclusions.iter().enumerate() {
            let Some(literals) = self.part(at, roots, conclusion, written(RangePart::Conclusion(index)))? else {
                return Ok(None);
            };
            let mut reads = shared.clone();
            relation_reads(conclusion, &mut reads);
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
            return self.literals(at, roots, relation, true);
        };
        let (terms, constant) = bound.sum.parts();
        let mut lin = Template::constant(Num::from(constant.clone()));
        for (read, coefficient) in terms {
            let Some(term) = self.read(at, roots, read)? else { return Ok(None) };
            add_scaled(&mut lin, &term, &Num::from(coefficient.clone()));
        }
        let rel = match bound.op {
            CompareOp::Le => Rel::Le,
            CompareOp::Eq => Rel::Eq,
            CompareOp::Ne => Rel::Ne,
        };
        Ok(Some(vec![TemplateLiteral { lin, rel }]))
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
    /// not `positive`; `None` for a relation that is no such conjunction.
    fn literals(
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
            }]),
            Relation::Not(inner) => self.literals(at, roots, inner, !positive)?,
            Relation::And(parts) if positive => {
                let mut all = Vec::new();
                for part in parts {
                    let Some(literals) = self.literals(at, roots, part, true)? else {
                        return Ok(None);
                    };
                    all.extend(literals);
                }
                Some(all)
            }
            Relation::Atom(Atom::Compare(atom)) => {
                let mut lin = Template::constant(Num::from(atom.constant()));
                for (read, coefficient) in atom.terms() {
                    let Some(term) = self.read(at, roots, read)? else {
                        return Ok(None);
                    };
                    add_scaled(&mut lin, &term, &Num::from(*coefficient));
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
                Some(vec![TemplateLiteral { lin, rel }])
            }
            _ => None,
        })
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
        let prefix = || Read { steps: read.steps[..position].to_vec(), ..read.clone() };
        let literal = match (&read.steps[position], condition) {
            (ReadStep::Index(offset), ReadCondition::Nonnegative) => {
                let Some(subscript) = self.linear(at, roots, offset)? else { return Ok(None) };
                let mut lin = Template::constant(Num::ZERO);
                add_scaled(&mut lin, &subscript, &Num::from(-1));
                TemplateLiteral { lin, rel: Rel::Le }
            }
            (ReadStep::Index(offset), ReadCondition::BelowLength) => {
                let Some(length) = self.length(at, roots, prefix())? else { return Ok(None) };
                let Some(mut lin) = self.linear(at, roots, offset)? else { return Ok(None) };
                add_scaled(&mut lin, &length, &Num::from(-1));
                lin.constant = lin.constant.plus(&Num::ONE);
                TemplateLiteral { lin, rel: Rel::Le }
            }
            (ReadStep::Payload { variant, .. }, ReadCondition::HasVariant) => {
                let mut tagged = prefix();
                tagged.steps.push(ReadStep::Tag);
                let Some(mut lin) = self.read(at, roots, &tagged)? else { return Ok(None) };
                lin.constant = lin.constant.minus(&Num::from(i128::from(*variant)));
                TemplateLiteral { lin, rel: Rel::Eq }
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
        let mut template = Template::constant(Num::from(linear.constant));
        for (read, coefficient) in &linear.terms {
            let Some(term) = self.read(at, roots, read)? else {
                return Ok(None);
            };
            add_scaled(&mut template, &term, &Num::from(*coefficient));
        }
        Ok(Some(template))
    }

    /// One read of a clause over the problem's atoms: a bound variable, a
    /// read along a subscripted path at its subscripts, or the atom of the
    /// value any other read names at `at`.
    fn read(&mut self, at: Point, roots: &ClauseRoots, read: &Read) -> Result<Option<Template>, StateFailure> {
        if let Root::Bound(bound) = read.root {
            return Ok(read.steps.is_empty().then(|| Template::key(Key::Bound(bound))));
        }
        if let Root::Apply(application) = &read.root
            && application.operands.iter().any(names_bound)
        {
            return Ok(None);
        }
        // A payload's definedness and a selection of its variant must
        // compare the very same tag, including below a bound subscript.
        let mut untagged;
        let tag = read.steps.last() == Some(&ReadStep::Tag);
        let whole = read.steps.last() == Some(&ReadStep::WholeSelection);
        let read = if tag || whole {
            untagged = read.clone();
            untagged.steps.pop();
            &untagged
        } else {
            read
        };
        let indexes = read
            .steps
            .iter()
            .filter_map(|step| match step {
                ReadStep::Index(offset) => Some(offset),
                _ => None,
            })
            .collect::<Vec<_>>();
        let Some(value) = self.unbound_read(at, roots, read)? else {
            return Ok(None);
        };
        // An integer selection is its own whole read [MSR-3]. A frame
        // over an aggregate needs projected reads of the two versions.
        if whole && !matches!(self.state.type_of(value), Some(CheckedType::Integer(_))) {
            return Ok(None);
        }
        let key = if tag { AtomKey::Tag(value) } else { AtomKey::Value(value) };
        // A fixed measure below a subscript can already be a constant
        // [MSR-1]. Its selection still owes the subscript's bounds.
        if indexes.is_empty() || self.constant_of(key).is_some() {
            return Ok(Some(lin_template(&self.lin(key)?)));
        }
        let Some((base, path)) = self.read_base(0, tag, value) else {
            return Ok(None);
        };
        // The read's own subscripts are the last of its path's; those before
        // them come from where its root's reference points.
        let unspecified = self.state.unspecified();
        let Some(own) = path.len().checked_sub(indexes.len()) else {
            return Ok(None);
        };
        if path[..own].contains(&unspecified) || path[own..].iter().any(|index| *index != unspecified) {
            return Ok(None);
        }
        let mut subscripts = Vec::with_capacity(path.len());
        for index in &path[..own] {
            subscripts.push(lin_template(&self.lin(AtomKey::Value(*index))?));
        }
        for offset in indexes {
            let Some(subscript) = self.linear(at, roots, offset)? else {
                return Ok(None);
            };
            subscripts.push(subscript);
        }
        let base = self.base_id(base);
        self.read_keys.insert(base, key);
        Ok(Some(Template::key(Key::Read { base, subscripts })))
    }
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

/// A literal over atoms as a clause's.
fn literal_template(literal: &Literal) -> TemplateLiteral {
    TemplateLiteral {
        lin: lin_template(&literal.lin),
        rel: literal.rel.clone(),
    }
}

/// Whether `linear` reads a bound variable, in a term or below one.
fn names_bound(linear: &Linear<Read>) -> bool {
    linear.terms.iter().any(|(read, _)| read_names_bound(read))
}

fn read_names_bound(read: &Read) -> bool {
    matches!(read.root, Root::Bound(_))
        || matches!(&read.root, Root::Apply(application) if application.operands.iter().any(names_bound))
        || read
            .steps
            .iter()
            .any(|step| matches!(step, ReadStep::Index(offset) if names_bound(offset)))
}

/// Each read `linear` names, the reads of their subscripts after them.
fn linear_reads(linear: &Linear<Read>, reads: &mut Vec<Read>) {
    for (read, _) in &linear.terms {
        read_reads(read, reads);
    }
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
    }
}

fn read_reads(read: &Read, reads: &mut Vec<Read>) {
    if !reads.contains(read) {
        reads.push(read.clone());
    }
    if let Root::Apply(application) = &read.root {
        for operand in &application.operands {
            linear_reads(operand, reads);
        }
    }
    for step in &read.steps {
        if let ReadStep::Index(offset) = step {
            linear_reads(offset, reads);
        }
    }
}
