//! Forming the problem of an obligation from the state at its point
//! [DER-1]: every fact of the state there under its condition, the range of
//! each value's type, and step 2's definitions of every value the problem
//! reaches.
//!
//! An atom is a value, a variant's number among them, or a join's selector,
//! the number of the input the join took. A fact guarded at a join holds
//! where the join's selector is one of the arms that have it; a joined value
//! is the join's choice, one case per arm and one where the join was
//! bypassed; a value defined by cases over where its read meets a write is
//! a choice split by cases. A read of a version along a path with integer
//! subscripts is a read atom, so reads whose subscripts the equalities make
//! equal are one value.

use std::collections::{BTreeMap, HashMap, HashSet};

use super::super::number::Num;
use super::super::relation::{
    Atom, CompareOp, DomainAtom, Linear, RangeClause, Read, Relation, SelectedRow, Shared,
};
use super::super::state::facts::{ClauseRoots, Fact, FamilySum, Instance, Selected};
use super::super::state::loops::CountedLoop;
use super::super::state::values::{Condition, Node, Step, ValueId};
use super::super::state::{Point, State, StateFailure, truth_tag};
use super::super::truth::{self, Stated};
use super::instances::INSTANCES;
use super::literal::{AtomId, Lin, Literal, Rel};
use super::search::{Choice, Given, JoinChoice, Problem, Rule};
use super::theory::AtomKind;
use crate::ir::{IrBlockId, IrBooleanOperation, IrValueId};
use crate::semantic::model::{CheckedMeasure, CheckedType, ConstOperation, DerivedConstId, IntegerType};

mod clauses;

/// What one atom of a formed problem stands for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum AtomKey {
    Value(ValueId),
    /// The integer a place that a storage row leaves this sum in holds: the
    /// sum where its type has it, and any other of the type elsewhere
    /// ([`Former::defining`]).
    Stored(ValueId),
    /// The number of the arm the join at a block took; one past its last
    /// arm where it was bypassed.
    Selector(IrBlockId),
}

/// An atom's key with the iteration it belongs to [PAR-2]: 1 or 2 for a
/// value that differs between two iterations of the loop a problem judges,
/// and 0 for every other.
type Key = (u8, AtomKey);

/// A read's version and path, its subscripts left out, and the iteration of
/// a version or step value that differs between iterations.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Base {
    copy: u8,
    version: Version,
    path: Vec<Step>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Version {
    Content(u8, crate::ir::IrValueId),
    Entry(crate::ir::IrRootId),
    Below(ValueId),
}

/// A subscript left out of a [`Base`]'s path.
const HOLE: ValueId = ValueId(u32::MAX);

/// The integer range of an integer type [TYPE-12].
pub(crate) fn integer_range(ty: IntegerType) -> (Num, Num) {
    let (least, greatest) = super::super::state::integer_range(ty);
    (Num::from(least), Num::from(greatest))
}

/// The range of what `value` is read as, by [`State::range_of`].
pub(crate) fn range_of(state: &State<'_>, value: ValueId) -> Option<(Num, Num)> {
    let (least, greatest) = state.range_of(value)?;
    Some((Num::from(least), Num::from(greatest)))
}

/// The ways both hold, one of `left` and one of `right` holding each.
fn product_of(left: &[Vec<Literal>], right: &[Vec<Literal>]) -> Vec<Vec<Literal>> {
    left.iter()
        .flat_map(|left| right.iter().map(move |right| [left.as_slice(), right.as_slice()].concat()))
        .collect()
}

/// Adds alternatives that hold to a problem: one alternative as literals
/// given, none as a contradiction, and several as a choice split by cases.
pub(crate) fn hold(problem: &mut Problem, alternatives: Vec<Vec<Literal>>, reaches: bool) {
    match alternatives.len() {
        0 => problem.given.push(Given {
            literal: Literal::at_most(&Lin::constant(Num::ONE), &Lin::default()),
            reaches,
        }),
        1 => {
            for literal in alternatives.into_iter().flatten() {
                problem.given.push(Given { literal, reaches });
            }
        }
        _ => problem.choices.push(Choice { alternatives, join: None }),
    }
}

/// The joins whose conditions guard a fact, each with the arms it excludes,
/// innermost last.
type Guards = Vec<(IrBlockId, Vec<usize>)>;

/// The conditions on a range fact are deferred with the clause. Neither
/// its joins nor the tag of a routed result enter the basis [DER-3].
#[derive(Clone)]
struct RangeFact {
    copy: u8,
    guards: Guards,
    route: Option<Fact>,
    clause: RangeClause<Read>,
    at: Point,
    roots: ClauseRoots,
}

/// A fact with no condition of its own, as the alternatives that hold, and
/// whether they make the values they name reached.
type Plain = (Vec<Vec<Literal>>, bool);

/// What a join's choice gathers: each joined value with the value each
/// input passes, and each guarded fact with the inputs it excludes.
#[derive(Clone, Default)]
struct JoinCases {
    values: Vec<(Lin, Vec<Lin>)>,
    facts: Vec<(Vec<usize>, Vec<Literal>)>,
}

/// Which definitions a walk over the atoms opens.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Opening {
    All,
    Ranges,
    /// The type ranges and the definitions that are equalities.
    RangesAndEqualities,
}

/// A problem being formed at one point of one state.
pub(crate) struct Former<'s, 'f> {
    pub(crate) state: &'s mut State<'f>,
    point: Point,
    pub(crate) problem: Problem,
    keys: HashMap<Key, AtomId>,
    atom_keys: Vec<Key>,
    bases: HashMap<Base, u32>,
    /// The atom of each read by its base and subscripts: two values that
    /// read one version along one path at one subscript are one atom.
    read_atoms: HashMap<(u32, Vec<Lin>), AtomId>,
    /// Each read the problem names, in the order it came to name them, with
    /// its base.
    named_reads: Vec<(u32, Key)>,
    /// The reads of the versions among the problem's first `surveyed` atoms:
    /// by version, each read's path, its iteration and its value
    /// ([`super::instances::Reads::survey`]).
    version_reads: HashMap<Version, Vec<clauses::VersionRead>>,
    surveyed: usize,
    /// The subscripted reads of the clauses, by the number a clause's
    /// [`super::instances::Key::Read`] gives one.
    clause_reads: Vec<clauses::ClauseRead>,
    /// The numbers of the clause reads written as one read at one point.
    clause_read_places: HashMap<(Point, Read), Vec<usize>>,
    /// What each subscript of the clause being formed is over the problem's
    /// atoms, by its address in that clause.
    clause_offsets: HashMap<usize, Option<Shared<super::instances::Template>>>,
    domains: HashMap<(SelectedRow, Vec<Lin>), u32>,
    /// The atoms each join's guarded facts name, and the atom of each value
    /// it defines, by iteration.
    join_names: HashMap<(u8, IrBlockId), Vec<AtomId>>,
    /// The cases of each join's choice, by iteration, gathered as its values
    /// are defined and its guarded facts are read.
    joins: BTreeMap<(u8, u32), JoinCases>,
    /// Each family of the state's facts [OP-17], with the joins whose
    /// conditions guard it, for step 1 to instantiate.
    families: Vec<(u8, Guards, FamilySum, FamilySum)>,
    /// Whether step 1 formed more than [`INSTANCES`] instances of one
    /// family [DER-2].
    pub(crate) over_instances: bool,
    /// Whether step 2 opened a value whose own definition names more values
    /// than a problem holds atoms [DER-2].
    pub(crate) over_atoms: bool,
    /// Each range clause of the state's facts, with the joins whose
    /// conditions guard it, for step 1 to instantiate once the problem's
    /// reads are known ([`Self::range_clauses`]).
    range_facts: Vec<RangeFact>,
    /// Each instance a fact states at written values [PRF-2], with the joins
    /// whose conditions guard it.
    instances: Vec<(u8, Guards, Instance)>,
    opened: usize,
    /// The counted loop two of whose iterations the problem judges.
    iterations: Option<CountedLoop>,
    /// The block of each iteration's own access, whose facts the problem
    /// holds [PAR-1].
    accesses: [Option<IrBlockId>; 2],
    /// The iteration the values a caller names belong to.
    copy: u8,
    /// Whether each value differs between two iterations.
    varies: HashMap<ValueId, bool>,
    /// Whether step 2 opens the definitions of computed truth values.
    truths: bool,
    /// The relations given with no condition, outside a problem over two
    /// iterations: what a definition states of them is decided already.
    held: HashSet<Relation<ValueId>>,
}

impl<'s, 'f> Former<'s, 'f> {
    pub(crate) fn new(state: &'s mut State<'f>, point: Point) -> Self {
        Self {
            truths: state.reads_truths(),
            held: HashSet::new(),
            state,
            point,
            problem: Problem::default(),
            keys: HashMap::new(),
            atom_keys: Vec::new(),
            bases: HashMap::new(),
            read_atoms: HashMap::new(),
            named_reads: Vec::new(),
            version_reads: HashMap::new(),
            surveyed: 0,
            clause_reads: Vec::new(),
            clause_read_places: HashMap::new(),
            clause_offsets: HashMap::new(),
            domains: HashMap::new(),
            join_names: HashMap::new(),
            joins: BTreeMap::new(),
            families: Vec::new(),
            over_instances: false,
            over_atoms: false,
            range_facts: Vec::new(),
            instances: Vec::new(),
            opened: 0,
            iterations: None,
            accesses: [None; 2],
            copy: 0,
            varies: HashMap::new(),
        }
    }

    /// Another problem that starts as this one: the one with a goal's
    /// negation and the one with the goal name different values, so each
    /// opens its own.
    pub(crate) fn fork(&mut self) -> Former<'_, 'f> {
        Former {
            state: &mut *self.state,
            point: self.point,
            problem: self.problem.clone(),
            keys: self.keys.clone(),
            atom_keys: self.atom_keys.clone(),
            bases: self.bases.clone(),
            read_atoms: self.read_atoms.clone(),
            named_reads: self.named_reads.clone(),
            version_reads: self.version_reads.clone(),
            surveyed: self.surveyed,
            clause_reads: self.clause_reads.clone(),
            clause_read_places: self.clause_read_places.clone(),
            clause_offsets: HashMap::new(),
            domains: self.domains.clone(),
            join_names: self.join_names.clone(),
            joins: self.joins.clone(),
            families: self.families.clone(),
            over_instances: self.over_instances,
            over_atoms: self.over_atoms,
            range_facts: self.range_facts.clone(),
            instances: self.instances.clone(),
            opened: self.opened,
            iterations: self.iterations.clone(),
            accesses: self.accesses,
            copy: self.copy,
            varies: self.varies.clone(),
            truths: self.truths,
            held: self.held.clone(),
        }
    }

    /// This problem with the definitions of computed truth values left out,
    /// for a question read with no case [OP-18]: a definition no fact
    /// decides is a choice, which such a question never splits.
    pub(crate) fn with_no_truths(mut self) -> Self {
        self.truths = false;
        self
    }

    /// A problem over two iterations of `iterations` [PAR-2], formed at the
    /// point after its endpoints: the values its blocks define, its joins'
    /// selectors and the reads of its versions are one atom per iteration,
    /// the binder's header value is each iteration's own binder, and every
    /// other header value is the value its root entered the loop with.
    pub(crate) fn over_iterations(state: &'s mut State<'f>, iterations: CountedLoop) -> Self {
        let point = iterations.entry;
        let mut former = Self::new(state, point);
        former.iterations = Some(iterations);
        former
    }

    /// The iteration the values named from now on belong to: 1 or 2, or 0
    /// outside a problem over two iterations.
    pub(crate) fn set_copy(&mut self, copy: u8) {
        self.copy = if self.iterations.is_some() { copy } else { 0 };
    }

    /// The access of the iteration values are named in lies in `block`.
    pub(crate) fn reach(&mut self, block: IrBlockId) {
        if let Some(access) = usize::from(self.copy).checked_sub(1).and_then(|iteration| self.accesses.get_mut(iteration)) {
            *access = Some(block);
        }
    }

    /// Whether `block` lies in the judged loop.
    fn in_loop(&self, block: IrBlockId) -> bool {
        self.iterations
            .as_ref()
            .is_some_and(|iterations| self.state.in_counted(iterations, block))
    }

    fn defined_in_loop(&self, value: IrValueId) -> bool {
        self.state.definition_block(value).is_some_and(|block| self.in_loop(block))
    }

    /// Whether `value` may differ between the two iterations.
    fn varies(&mut self, value: ValueId) -> bool {
        match &self.iterations {
            Some(iterations) => self.state.varies(iterations, value, &mut self.varies),
            None => false,
        }
    }

    fn path_varies(&mut self, path: &[Step]) -> bool {
        match &self.iterations {
            Some(iterations) => self.state.path_varies(iterations, path, &mut self.varies),
            None => false,
        }
    }

    /// The iteration `key` belongs to when named in iteration `copy`.
    fn copy_of(&mut self, copy: u8, key: AtomKey) -> u8 {
        if copy == 0 {
            return 0;
        }
        let varies = match key {
            AtomKey::Value(value) | AtomKey::Stored(value) => self.varies(value),
            AtomKey::Selector(join) => self.in_loop(join),
        };
        if varies { copy } else { 0 }
    }

    /// The binder and the iteration a value names where it is one of the two
    /// names of a separation certificate's iterations [PAR-3].
    fn named_iteration(&self, key: AtomKey) -> Option<(u8, AtomKey)> {
        let iterations = self.iterations.as_ref()?;
        let AtomKey::Value(value) = key else {
            return None;
        };
        let position = iterations.names.iter().position(|name| *name == value)?;
        Some((u8::try_from(position + 1).ok()?, AtomKey::Value(iterations.counter)))
    }

    /// The atom of `key` in iteration `copy`, added where the problem has
    /// none.
    fn atom_at(&mut self, copy: u8, key: AtomKey) -> Result<AtomId, StateFailure> {
        if let Some((named, binder)) = self.named_iteration(key) {
            return self.atom_at(named, binder);
        }
        let keyed = (self.copy_of(copy, key), key);
        if let Some(atom) = self.keys.get(&keyed) {
            return Ok(*atom);
        }
        let kind = self.kind(keyed)?;
        let read = match &kind {
            AtomKind::Read { base, subscripts } => Some((*base, subscripts.clone())),
            _ => None,
        };
        if let Some(read) = &read {
            self.named_reads.push((read.0, keyed));
            if let Some(atom) = self.read_atoms.get(read) {
                self.keys.insert(keyed, *atom);
                return Ok(*atom);
            }
        }
        let atom = AtomId::try_from(self.problem.atoms.len()).map_err(|_| StateFailure("too many atoms".to_owned()))?;
        self.problem.atoms.push(kind);
        self.atom_keys.push(keyed);
        self.keys.insert(keyed, atom);
        if let Some(read) = read {
            self.read_atoms.insert(read, atom);
        }
        Ok(atom)
    }

    fn kind(&mut self, (copy, key): Key) -> Result<AtomKind, StateFailure> {
        let AtomKey::Value(value) = key else {
            return Ok(AtomKind::Plain);
        };
        let Some((base, indexes)) = self.read_base(copy, value)? else {
            return Ok(AtomKind::Plain);
        };
        let mut subscripts = Vec::with_capacity(indexes.len());
        for index in indexes {
            subscripts.push(self.lin_at(copy, AtomKey::Value(index))?);
        }
        Ok(AtomKind::Read {
            base: self.base_id(base),
            subscripts,
        })
    }

    /// The number of a read's base, given where the problem has none.
    fn base_id(&mut self, base: Base) -> u32 {
        let next = u32::try_from(self.bases.len()).unwrap_or(u32::MAX);
        *self.bases.entry(base).or_insert(next)
    }

    /// The version `value` is a read of and the path it is read along;
    /// `None` for any other value.
    fn version_path(&mut self, value: ValueId) -> Result<Option<(Version, Vec<Step>)>, StateFailure> {
        let (version, path) = match self.state.node(value).clone() {
            Node::Leaf { content, path } => (Version::Content(0, content), path),
            Node::Header { content, path } => (Version::Content(1, content), path),
            Node::Fresh { content, path } => (Version::Content(2, content), path),
            Node::Entry { root, path } => (Version::Entry(root), path),
            Node::Sub { value, path } => (Version::Below(value), path),
            _ => return Ok(None),
        };
        // An aggregate keeps the slice it was read through, whose element is
        // the base's [REF-4].
        Ok(Some((version, self.state.element_path(&path)?)))
    }

    /// Where `value` is a read of a version along a path with integer
    /// subscripts, its base, the subscripts left out, and the value of each
    /// subscript in path order; `None` for any other value.
    fn read_base(&mut self, copy: u8, value: ValueId) -> Result<Option<(Base, Vec<ValueId>)>, StateFailure> {
        let Some((version, path)) = self.version_path(value)? else {
            return Ok(None);
        };
        if !path.iter().any(|step| matches!(step, Step::Index(_))) {
            return Ok(None);
        }
        let mut subscripts = Vec::new();
        let mut holed = Vec::with_capacity(path.len());
        for step in &path {
            if let Step::Index(index) = step {
                subscripts.push(*index);
                holed.push(Step::Index(HOLE));
            } else {
                holed.push(*step);
            }
        }
        // The subscripts are atoms of their own, so only the other steps'
        // values decide whether the base differs between iterations.
        let unsubscripted = path
            .iter()
            .filter(|step| !matches!(step, Step::Index(_)))
            .copied()
            .collect::<Vec<_>>();
        let varies = copy != 0
            && (match version {
                Version::Content(_, content) => self.defined_in_loop(content),
                Version::Entry(_) => false,
                Version::Below(value) => self.varies(value),
            } || self.path_varies(&unsubscripted));
        Ok(Some((
            Base {
                copy: if varies { copy } else { 0 },
                version,
                path: holed,
            },
            subscripts,
        )))
    }

    /// The integer a constant key stands for: an integer literal's value at
    /// its type, a storage row's constant, or a variant's number.
    fn constant_of(&self, key: AtomKey) -> Option<Num> {
        constant_of(&*self.state, key)
    }

    /// What a key stands for in a literal: a constant's integer, since a
    /// literal is its mathematical value [REL-2], and otherwise its atom.
    pub(crate) fn lin(&mut self, key: AtomKey) -> Result<Lin, StateFailure> {
        self.lin_at(self.copy, key)
    }

    /// A sum is its terms', and what a value is in one iteration is that
    /// iteration's, so neither is an atom of its own.
    fn lin_at(&mut self, copy: u8, key: AtomKey) -> Result<Lin, StateFailure> {
        if let Some(constant) = self.constant_of(key) {
            return Ok(Lin::constant(constant));
        }
        if let AtomKey::Value(value) = key {
            match self.state.node(value).clone() {
                Node::Sum { terms, constant } => {
                    let mut lin = Lin::constant(constant);
                    for (value, coefficient) in terms {
                        lin = lin.plus(&self.lin_at(copy, AtomKey::Value(value))?.scaled(&coefficient));
                    }
                    return Ok(lin);
                }
                Node::InIteration { copy, value } => return self.lin_at(copy, AtomKey::Value(value)),
                _ => {}
            }
        }
        Ok(Lin::atom(self.atom_at(copy, key)?))
    }

    /// The state's value of a sum over the problem's atoms, as iteration
    /// `within` names it: a value of the other iteration keeps its own.
    fn value_of(&mut self, lin: &Lin, within: u8) -> Result<ValueId, StateFailure> {
        let mut terms = Vec::with_capacity(lin.terms.len());
        for (atom, coefficient) in &lin.terms {
            let Some((copy, AtomKey::Value(value))) = self.atom_keys.get(*atom as usize).copied() else {
                return Err(StateFailure("a subscript names an atom that is no value".to_owned()));
            };
            let value = if copy == within { value } else { self.state.in_iteration(copy, value)? };
            terms.push((value, coefficient.clone()));
        }
        self.state.sum(&terms, &lin.constant)
    }

    /// `constant + sum coefficient * value`, constants folded.
    fn sum(&mut self, terms: &[(ValueId, Num)], constant: &Num) -> Result<Lin, StateFailure> {
        let mut lin = Lin::constant(constant.clone());
        for (value, coefficient) in terms {
            lin = lin.plus(&self.lin(AtomKey::Value(*value))?.scaled(coefficient));
        }
        Ok(lin)
    }

    fn lin_of(&mut self, linear: &Linear<ValueId>) -> Result<Lin, StateFailure> {
        self.sum(&linear.terms, &linear.constant)
    }

    fn domain(&mut self, atom: &DomainAtom<ValueId>, positive: bool) -> Result<Literal, StateFailure> {
        let mut operands = Vec::with_capacity(atom.operands.len());
        for operand in &atom.operands {
            operands.push(self.lin_of(operand)?);
        }
        let next = u32::try_from(self.domains.len()).unwrap_or(u32::MAX);
        let key = *self.domains.entry((atom.row.clone(), operands)).or_insert(next);
        Ok(Literal::domain(key, atom.positive == positive))
    }

    /// A relation's disjunctive normal form, or its negation's: the
    /// alternatives, one of which holds, each a conjunction. An equality that
    /// `relation` states not to hold is one disequality [DER-1]; one that the
    /// negation of `relation` denies is either strict side, a case each.
    pub(crate) fn alternatives(&mut self, relation: &Relation<ValueId>, positive: bool) -> Result<Vec<Vec<Literal>>, StateFailure> {
        let out = self.alternatives_of(relation, positive, positive)?;
        #[cfg(test)]
        super::census::expansion(relation, out.len(), out.iter().map(Vec::len).sum());
        Ok(out)
    }

    /// The literals an atom states, or a relation that always or never holds:
    /// the basis [DER-3] asks for nothing that holds in several ways.
    pub(crate) fn stated_by(&mut self, atom: &Relation<ValueId>) -> Result<Vec<Literal>, StateFailure> {
        let mut alternatives = self.alternatives_of(atom, true, true)?;
        Ok(match alternatives.len() {
            0 => vec![Literal::at_most(&Lin::constant(Num::ONE), &Lin::default())],
            1 => alternatives.remove(0),
            _ => Vec::new(),
        })
    }

    fn alternatives_of(
        &mut self,
        relation: &Relation<ValueId>,
        positive: bool,
        stated: bool,
    ) -> Result<Vec<Vec<Literal>>, StateFailure> {
        Ok(match relation {
            Relation::True => {
                if positive {
                    vec![Vec::new()]
                } else {
                    Vec::new()
                }
            }
            Relation::False => {
                if positive {
                    Vec::new()
                } else {
                    vec![Vec::new()]
                }
            }
            Relation::Not(inner) => self.alternatives_of(inner, !positive, stated)?,
            Relation::Atom(Atom::Domain(atom)) => vec![vec![self.domain(atom, positive)?]],
            Relation::Atom(Atom::Compare(atom)) => {
                let lin = self.sum(atom.terms(), atom.constant())?;
                let literal = match atom.op() {
                    CompareOp::Le => Literal::at_most(&lin, &Lin::default()),
                    CompareOp::Eq => Literal::equal(&lin, &Lin::default()),
                    CompareOp::Ne => Literal::unequal(&lin, &Lin::default()),
                };
                if positive {
                    vec![vec![literal]]
                } else if stated && atom.op() == CompareOp::Eq {
                    vec![vec![Literal::unequal(&lin, &Lin::default())]]
                } else {
                    literal.negation().into_iter().map(|negated| vec![negated]).collect()
                }
            }
            Relation::And(parts) | Relation::Or(parts) => {
                // A conjunction (or a negated disjunction) multiplies its
                // parts' alternatives; a disjunction (or a negated
                // conjunction) unites them.
                let product = matches!(relation, Relation::And(_)) == positive;
                let mut out = if product { vec![Vec::new()] } else { Vec::new() };
                for part in parts {
                    let part = self.alternatives_of(part, positive, stated)?;
                    if product {
                        out = product_of(&out, &part);
                    } else {
                        out.extend(part);
                    }
                }
                out
            }
            Relation::Differ(both) => {
                let [left, right] = both.as_ref();
                let mut out = Vec::new();
                for holds in [true, false] {
                    let left = self.alternatives_of(left, holds, stated)?;
                    let right = self.alternatives_of(right, holds != positive, stated)?;
                    out.extend(product_of(&left, &right));
                }
                out
            }
        })
    }

    /// Adds alternatives that hold, as [`hold`] does.
    pub(crate) fn hold(&mut self, alternatives: Vec<Vec<Literal>>, reaches: bool) {
        hold(&mut self.problem, alternatives, reaches);
    }

    fn selector_is(&mut self, join: IrBlockId, arms: impl IntoIterator<Item = usize>) -> Result<Literal, StateFailure> {
        self.selector_at(self.copy, join, arms)
    }

    fn selector_at(
        &mut self,
        copy: u8,
        join: IrBlockId,
        arms: impl IntoIterator<Item = usize>,
    ) -> Result<Literal, StateFailure> {
        let selector = self.atom_at(copy, AtomKey::Selector(join))?;
        Ok(Literal::included(
            Lin::atom(selector),
            arms.into_iter().map(|arm| Num::from(arm as i128)),
        ))
    }

    /// Adds one fact of the state at the point under its condition.
    pub(crate) fn fact(&mut self, fact: &Fact) -> Result<(), StateFailure> {
        let mut guards = Vec::new();
        let mut inner = fact;
        while let Fact::Guarded { join, excluded, fact } = inner {
            guards.push((*join, excluded.clone()));
            inner = fact.as_ref();
        }
        let (body, route) = match inner {
            Fact::When { guard, fact } => (fact.as_ref(), Some(guard.as_ref())),
            _ => (inner, None),
        };
        if let Fact::Clause { clause, at, roots, .. } = body {
            self.range_facts.push(RangeFact {
                copy: self.copy,
                guards,
                route: route.cloned(),
                clause: clause.clone(),
                at: *at,
                roots: roots.clone(),
            });
            return Ok(());
        }
        let (alternatives, reaches) = match inner {
            Fact::When { guard, fact } => return self.when(&guards, guard, fact),
            Fact::Family { when, then } => {
                self.families.push((self.copy, guards, when.clone(), then.clone()));
                return Ok(());
            }
            Fact::Instance(instance) => {
                self.instances.push((self.copy, guards, instance.clone()));
                return Ok(());
            }
            Fact::Guarded { .. } => return Ok(()),
            plain => match self.plain(plain)? {
                Some(plain) => plain,
                None => return Ok(()),
            },
        };
        if guards.is_empty() {
            if let Fact::Relation(relation) = inner
                && self.truths
                && self.iterations.is_none()
            {
                self.held.insert(relation.clone());
            }
            self.hold(alternatives, reaches);
            return Ok(());
        }
        let premises = self.join_premises(&guards)?;
        let named = alternatives.iter().flatten().flat_map(Literal::atoms).collect::<Vec<_>>();
        self.name_at_joins(&guards, &named);
        // A fact under one join's condition is a case of that join's choice
        // [DER-1]; under several, or with several alternatives, it is
        // asserted where its conditions are entailed.
        if let ([(join, excluded)], [conclusions]) = (guards.as_slice(), alternatives.as_slice()) {
            let copy = self.copy_of(self.copy, AtomKey::Selector(*join));
            self.joins
                .entry((copy, join.0))
                .or_default()
                .facts
                .push((excluded.clone(), conclusions.clone()));
            return Ok(());
        }
        if let [conclusions] = alternatives.as_slice() {
            self.problem.rules.push(Rule {
                guards: premises,
                conclusions: conclusions.clone(),
                reaches: false,
            });
        } else {
            // A guarded disjunction: some guard fails, or some alternative
            // holds.
            let mut cases = premises
                .iter()
                .flat_map(Literal::negation)
                .map(|negated| vec![negated])
                .collect::<Vec<_>>();
            cases.extend(alternatives);
            self.problem.choices.push(Choice {
                alternatives: cases,
                join: None,
            });
        }
        Ok(())
    }

    /// A fact with no condition of its own as the alternatives that hold and
    /// whether they make the values they name reached; `None` for one with a
    /// condition of its own.
    fn plain(&mut self, fact: &Fact) -> Result<Option<Plain>, StateFailure> {
        Ok(Some(match fact {
            Fact::Selection { value, selected } => {
                let literal = match selected {
                    Selected::Tag(tag) => {
                        let held = self.state.tag(*value)?;
                        Literal::equal(
                            &self.lin(AtomKey::Value(held))?,
                            &Lin::constant(Num::from(i128::from(*tag))),
                        )
                    }
                    Selected::Integer(integer) => Literal::equal(
                        &self.lin(AtomKey::Value(*value))?,
                        &Lin::constant(Num::from(*integer)),
                    ),
                    Selected::Other(set) => Literal::excluded(
                        self.lin(AtomKey::Value(*value))?,
                        set.iter().map(|member| Num::from(*member)),
                    ),
                };
                (vec![vec![literal]], true)
            }
            Fact::Relation(relation) => (self.alternatives(relation, true)?, true),
            Fact::Bound { relation, .. } => (self.alternatives(relation, true)?, false),
            Fact::Guarded { .. }
            | Fact::When { .. }
            | Fact::Family { .. }
            | Fact::Clause { .. }
            | Fact::Instance(_) => return Ok(None),
        }))
    }

    /// The selector literals that hold where each join in `guards` was
    /// reached by none of the arms it excludes.
    fn join_premises(&mut self, guards: &[(IrBlockId, Vec<usize>)]) -> Result<Vec<Literal>, StateFailure> {
        let mut premises = Vec::with_capacity(guards.len());
        for (join, excluded) in guards {
            let arms = self.state.arm_sources(*join).len();
            premises.push(self.selector_is(*join, (0..arms).filter(|arm| !excluded.contains(arm)))?);
        }
        Ok(premises)
    }

    /// Notes that the facts under the joins of `guards` name `named`, for the
    /// nearness of each join's choice [DER-1].
    fn name_at_joins(&mut self, guards: &[(IrBlockId, Vec<usize>)], named: &[AtomId]) {
        for (join, _) in guards {
            let copy = self.copy_of(self.copy, AtomKey::Selector(*join));
            self.join_names.entry((copy, *join)).or_default().extend(named.iter().copied());
        }
    }

    /// Step 1's instance of a clause "when G:" [DER-1]: `fact` asserted where
    /// `guard` and the conditions of the joins in `guards` are entailed, one
    /// instance for each alternative of `guard`. A conclusion of one
    /// alternative is a rule, as step 4 fires an instance whose premises the
    /// literals entail; any other is a guarded disjunction, as
    /// [`Former::fact`] adds one: some premise fails, or some alternative of
    /// the conclusion holds.
    fn when(&mut self, guards: &[(IrBlockId, Vec<usize>)], guard: &Fact, fact: &Fact) -> Result<(), StateFailure> {
        let (Some((premises, _)), Some((conclusions, reaching))) = (self.plain(guard)?, self.plain(fact)?) else {
            return Ok(());
        };
        let joined = self.join_premises(guards)?;
        let named = premises
            .iter()
            .chain(&conclusions)
            .flatten()
            .flat_map(Literal::atoms)
            .collect::<Vec<_>>();
        self.name_at_joins(guards, &named);
        for premise in premises {
            let mut all = joined.clone();
            all.extend(premise);
            if let [conclusion] = conclusions.as_slice() {
                self.problem.rules.push(Rule {
                    guards: all,
                    conclusions: conclusion.clone(),
                    reaches: guards.is_empty() && reaching,
                });
            } else {
                let mut cases = all
                    .iter()
                    .flat_map(Literal::negation)
                    .map(|negated| vec![negated])
                    .collect::<Vec<_>>();
                cases.extend(conclusions.iter().cloned());
                self.hold(cases, guards.is_empty() && reaching);
            }
        }
        Ok(())
    }

    /// `sum (c0 + c1 * j) * value + k0 + k1 * j` at `j`.
    fn family_lin(&mut self, side: &FamilySum, j: &Num) -> Result<Lin, StateFailure> {
        let mut lin = Lin::constant(Num::from(side.constant.0).plus(&Num::from(side.constant.1).times(j)));
        for (value, c0, c1) in &side.terms {
            let coefficient = Num::from(*c0).plus(&Num::from(*c1).times(j));
            lin = lin.plus(&self.lin(AtomKey::Value(*value))?.scaled(&coefficient));
        }
        Ok(lin)
    }

    /// Step 1 for the families [DER-1]: each family "for each integer
    /// j >= 0, then <= 0 where when <= 0" instantiated at each j that a
    /// literal of the problem, or of `goal`, compares the fact's value with:
    /// the j at which the instance's conclusion is that literal, or its
    /// negation, over the value. The fact's value is the part of `then`
    /// whose coefficients do not vary with j; a family whose value part
    /// varies with j, or names no atom, forms no instance. More than
    /// [`INSTANCES`] instances of one family put the problem over that
    /// ceiling [DER-2].
    fn instantiate_families(&mut self, goal: &[Vec<Literal>]) -> Result<(), StateFailure> {
        let families = std::mem::take(&mut self.families);
        if families.is_empty() {
            return Ok(());
        }
        let literals = self
            .problem
            .given
            .iter()
            .map(|given| &given.literal)
            .chain(self.problem.choices.iter().flat_map(|choice| choice.alternatives.iter().flatten()))
            .chain(self.problem.rules.iter().flat_map(|rule| rule.guards.iter().chain(&rule.conclusions)))
            .chain(goal.iter().flatten())
            .cloned()
            .collect::<Vec<_>>();
        for (copy, guards, when, then) in families {
            self.set_copy(copy);
            if then.terms.iter().any(|(_, _, c1)| *c1 != 0) || then.constant.1 == 0 {
                continue;
            }
            let value = self.family_lin(&then, &Num::ZERO)?;
            if value.is_constant() {
                continue;
            }
            // `then` at j is `value + k1 * j`.
            let step = Num::from(then.constant.1);
            let mut compared = std::collections::BTreeSet::new();
            for literal in &literals {
                for bound in compared_bounds(&value, literal) {
                    // The instance's conclusion is `value - value.constant <=
                    // -(value.constant + k1 * j)`: the bound at j.
                    let offset = bound.neg().minus(&value.constant);
                    if let Some(j) = offset.div_exact(&step)
                        && !j.is_negative()
                    {
                        compared.insert(j);
                    }
                }
            }
            if compared.len() > INSTANCES {
                self.over_instances = true;
            }
            let joined = self.join_premises(&guards)?;
            for j in compared {
                let premise = Literal::at_most(&self.family_lin(&when, &j)?, &Lin::default());
                let conclusion = Literal::at_most(&self.family_lin(&then, &j)?, &Lin::default());
                let named = premise.atoms().chain(conclusion.atoms()).collect::<Vec<_>>();
                self.name_at_joins(&guards, &named);
                let mut all = joined.clone();
                all.push(premise);
                self.problem.rules.push(Rule {
                    guards: all,
                    conclusions: vec![conclusion],
                    reaches: guards.is_empty(),
                });
            }
        }
        self.set_copy(0);
        Ok(())
    }

    /// Step 2, with each value's type range, for a problem with no range
    /// clause: opens the definition of every atom, until none is left.
    pub(crate) fn open(&mut self) -> Result<(), StateFailure> {
        self.open_with(&[])
    }

    /// Step 2, then step 1's families over the problem's literals and
    /// `goal`'s, after every definition is added [DER-1], then step 2 for the
    /// values the instances name, and the joins' choices.
    pub(crate) fn open_with(&mut self, goal: &[Vec<Literal>]) -> Result<(), StateFailure> {
        self.open_families(goal)?;
        self.bypasses()
    }

    /// [`Self::open_with`] up to the joins' choices, to which a range
    /// clause's instances can still add cases.
    pub(crate) fn open_families(&mut self, goal: &[Vec<Literal>]) -> Result<(), StateFailure> {
        self.open_values()?;
        self.instantiate_families(goal)?;
        self.open_values()
    }

    /// Step 2 for the values the problem names and has not opened yet
    /// [DER-1].
    pub(crate) fn open_values(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::All)
    }

    /// The type range of every atom, with no definition opened [DER-3].
    pub(crate) fn ranges(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::Ranges)
    }

    /// The type range of every atom and the definitions that are
    /// equalities, a constant's, with no case [STATE-4].
    pub(crate) fn ranges_and_equalities(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::RangesAndEqualities)
    }

    fn walk(&mut self, opening: Opening) -> Result<(), StateFailure> {
        while self.opened < self.atom_keys.len() {
            let atom = AtomId::try_from(self.opened).unwrap_or(AtomId::MAX);
            let key = self.atom_keys[self.opened];
            self.opened += 1;
            self.range(atom, key)?;
            self.measured(atom, key, opening == Opening::All)?;
            if opening != Opening::Ranges {
                self.define(atom, key, opening == Opening::All)?;
            }
        }
        Ok(())
    }

    fn give(&mut self, literal: Literal, reaches: bool) {
        self.problem.given.push(Given { literal, reaches });
    }

    fn range(&mut self, atom: AtomId, (copy, key): Key) -> Result<(), StateFailure> {
        let (low, high) = match key {
            // An arbitrary integer, which only its clause's ranges bound.
            AtomKey::Value(value) if matches!(self.state.node(value), Node::Binder(_)) => return Ok(()),
            // [`Self::defining`] gives it with the atom.
            AtomKey::Stored(_) => return Ok(()),
            AtomKey::Value(value) => match range_of(self.state, value) {
                Some(range) => range,
                None => return Ok(()),
            },
            AtomKey::Selector(join) => {
                let arms = self.state.arm_sources(join).len() as i128;
                // A join that dominates the point, or its own iteration's
                // access, was reached on the way.
                let access = usize::from(copy)
                    .checked_sub(1)
                    .and_then(|iteration| self.accesses.get(iteration).copied().flatten());
                let bypassed = ![Some(self.point.block), access]
                    .into_iter()
                    .flatten()
                    .any(|block| self.state.dominates(join, block));
                (Num::ZERO, Num::from(if bypassed { arms } else { arms - 1 }))
            }
        };
        let atom = Lin::atom(atom);
        self.give(Literal::at_most(&Lin::constant(low), &atom), false);
        self.give(Literal::at_most(&atom, &Lin::constant(high)), false);
        // [STATE-2] a read of a named constant has its declaration's bounds
        // wherever it is read: a program's read, a requirement's or an exit's.
        if let AtomKey::Value(value) = key
            && let Some((least, greatest)) = self.state.declared_bounds(value)
        {
            let (least, greatest) = (Lin::constant(Num::from(least)), Lin::constant(Num::from(greatest)));
            if least == greatest {
                self.give(Literal::equal(&atom, &least), false);
            } else {
                self.give(Literal::at_most(&least, &atom), false);
                self.give(Literal::at_most(&atom, &greatest), false);
            }
        }
        Ok(())
    }

    /// [STATE-2, TYPE-12] what a measure's cell states of it in every state,
    /// against the measure beside it at the same version, wherever it is read:
    /// a program's read, a requirement's, a call's or an exit's. A window's
    /// length and head are at most its capacity. A page count is at most the
    /// length, and with `cases` it is zero where the length is zero and above
    /// zero where the length is, which no judgment without cases reads. The
    /// measure beside it may be a sum a storage row leaves, which is one only
    /// where the call ran ([`Self::defining`]).
    fn measured(&mut self, atom: AtomId, (copy, key): Key, cases: bool) -> Result<(), StateFailure> {
        let AtomKey::Value(value) = key else {
            return Ok(());
        };
        let Some((measure, beside)) = self.state.bound_beside(value)? else {
            return Ok(());
        };
        let (read, beside) = (Lin::atom(atom), self.defining(copy, value, beside)?);
        self.give(Literal::at_most(&read, &beside), false);
        if cases && measure == CheckedMeasure::Pages {
            let (none, one) = (Lin::default(), Lin::constant(Num::ONE));
            self.problem.choices.push(Choice {
                alternatives: vec![
                    vec![Literal::equal(&beside, &none), Literal::equal(&read, &none)],
                    vec![Literal::at_most(&one, &beside), Literal::at_most(&one, &read)],
                ],
                join: None,
            });
        }
        Ok(())
    }

    /// A condition's alternatives where it holds, or where it fails: its
    /// first operand group named in iteration `first` and the other in
    /// `second`, the groups [`Condition::operands`] orders.
    pub(crate) fn condition(
        &mut self,
        (first, second): (u8, u8),
        condition: &Condition,
        holds: bool,
    ) -> Result<Vec<Vec<Literal>>, StateFailure> {
        let one = |former: &mut Self, value: ValueId| former.lin_at(first, AtomKey::Value(value));
        let other = |former: &mut Self, value: ValueId| former.lin_at(second, AtomKey::Value(value));
        Ok(match *condition {
            Condition::Equal(left, right) => {
                let (left, right) = (one(self, left)?, other(self, right)?);
                if holds {
                    vec![vec![Literal::equal(&left, &right)]]
                } else {
                    vec![vec![Literal::unequal(&left, &right)]]
                }
            }
            Condition::Less(left, right) => {
                let (left, right) = (one(self, left)?, other(self, right)?);
                if holds {
                    vec![vec![Literal::below(&left, &right)]]
                } else {
                    vec![vec![Literal::at_most(&right, &left)]]
                }
            }
            Condition::Within { index, start, end } => {
                let (index, start, end) = (one(self, index)?, other(self, start)?, other(self, end)?);
                if holds {
                    vec![vec![Literal::at_most(&start, &index), Literal::below(&index, &end)]]
                } else {
                    vec![vec![Literal::below(&index, &start)], vec![Literal::at_most(&end, &index)]]
                }
            }
            Condition::RangesMeet { left, right } => {
                let (a, b) = (one(self, left.0)?, one(self, left.1)?);
                let (c, d) = (other(self, right.0)?, other(self, right.1)?);
                if holds {
                    vec![vec![
                        Literal::below(&a, &d),
                        Literal::below(&c, &b),
                        Literal::below(&a, &b),
                        Literal::below(&c, &d),
                    ]]
                } else {
                    vec![
                        vec![Literal::at_most(&d, &a)],
                        vec![Literal::at_most(&b, &c)],
                        vec![Literal::at_most(&b, &a)],
                        vec![Literal::at_most(&d, &c)],
                    ]
                }
            }
            Condition::AtOrPast { index, length } => {
                let (index, length) = (one(self, index)?, other(self, length)?);
                if holds {
                    vec![vec![Literal::at_most(&length, &index)]]
                } else {
                    vec![vec![Literal::below(&index, &length)]]
                }
            }
            Condition::Taken { join, arm } => {
                let selector = Lin::atom(self.atom_at(first, AtomKey::Selector(join))?);
                let selected = self.copy_of(first, AtomKey::Selector(join));
                self.joins.entry((selected, join.0)).or_default();
                let arm = Lin::constant(Num::from(arm as i128));
                if holds {
                    vec![vec![Literal::equal(&selector, &arm)]]
                } else {
                    vec![vec![Literal::unequal(&selector, &arm)]]
                }
            }
            Condition::RangePast { start, end, length } => {
                let (start, end, length) = (one(self, start)?, one(self, end)?, other(self, length)?);
                if holds {
                    vec![vec![Literal::below(&length, &end), Literal::below(&start, &end)]]
                } else {
                    vec![vec![Literal::at_most(&end, &length)], vec![Literal::at_most(&end, &start)]]
                }
            }
        })
    }

    /// What the definition of `of` equates it with where it is `value`, or, for
    /// a measure `of`, what the measure `value` beside it bounds it by. A sum
    /// a storage row leaves lies in its type only where the call ran, and
    /// `of` has the type's range on every path, so the two are one only where
    /// the sum is within that range: elsewhere nothing would follow of the
    /// call but that the range holds of the sum [STATE-2, STATE-4]. The facts
    /// the call gives say that it is.
    fn defining(&mut self, copy: u8, of: ValueId, value: ValueId) -> Result<Lin, StateFailure> {
        let lin = self.lin_at(copy, AtomKey::Value(value))?;
        if !matches!(self.state.node(value), Node::Sum { .. }) || lin.is_constant() {
            return Ok(lin);
        }
        let Some((low, high)) = range_of(self.state, of) else {
            return Ok(lin);
        };
        let key = AtomKey::Stored(value);
        let keyed = (self.copy_of(copy, key), key);
        let known = self.keys.contains_key(&keyed);
        let stored = Lin::atom(self.atom_at(copy, key)?);
        if !known {
            let (low, high) = (Lin::constant(low), Lin::constant(high));
            self.give(Literal::at_most(&low, &stored), false);
            self.give(Literal::at_most(&stored, &high), false);
            self.problem.rules.push(Rule {
                guards: vec![Literal::at_most(&low, &lin), Literal::at_most(&lin, &high)],
                conclusions: vec![Literal::equal(&stored, &lin)],
                reaches: false,
            });
        }
        Ok(stored)
    }

    /// Step 2 for one atom: the definition of the value it stands for; a
    /// definition by cases only where `cases`.
    fn define(&mut self, atom: AtomId, (copy, key): Key, cases: bool) -> Result<(), StateFailure> {
        let AtomKey::Value(value) = key else {
            return Ok(());
        };
        let this = Lin::atom(atom);
        match self.state.node(value).clone() {
            Node::Cond {
                conditions,
                then,
                otherwise,
            } if cases => {
                let then = self.defining(copy, value, then)?;
                let otherwise = self.defining(copy, value, otherwise)?;
                let mut held = vec![vec![Literal::equal(&this, &then)]];
                let mut alternatives = Vec::new();
                for condition in &conditions {
                    if let Condition::Taken { join, .. } = condition {
                        let selected = self.copy_of(copy, AtomKey::Selector(*join));
                        self.join_names.entry((selected, *join)).or_default().push(atom);
                    }
                    let holds = self.condition((copy, copy), condition, true)?;
                    held = held
                        .iter()
                        .flat_map(|left| {
                            holds.iter().map(move |right| {
                                let mut both = left.clone();
                                both.extend(right.iter().cloned());
                                both
                            })
                        })
                        .collect();
                    for mut failed in self.condition((copy, copy), condition, false)? {
                        failed.push(Literal::equal(&this, &otherwise));
                        alternatives.push(failed);
                    }
                }
                held.extend(alternatives);
                self.problem.choices.push(Choice {
                    alternatives: held,
                    join: None,
                });
            }
            Node::Select { join, arms } if cases => {
                self.atom_at(copy, AtomKey::Selector(join))?;
                let mut inputs = Vec::with_capacity(arms.len());
                for input in &arms {
                    inputs.push(self.defining(copy, value, *input)?);
                }
                let selected = self.copy_of(copy, AtomKey::Selector(join));
                self.join_names.entry((selected, join)).or_default().push(atom);
                self.joins.entry((selected, join.0)).or_default().values.push((this, inputs));
            }
            // One case, which holds: a definition the full derivation has at
            // once and a judgment that opens none leaves out.
            Node::ReadBack { written, .. } if cases => {
                let written = self.defining(copy, value, written)?;
                self.problem.choices.push(Choice {
                    alternatives: vec![vec![Literal::equal(&this, &written)]],
                    join: None,
                });
            }
            Node::OverCeiling(_) if cases => self.over_atoms = true,
            // In a problem over two iterations, every header value but the
            // binder's is the value its root entered the loop with [PAR-2].
            Node::Header { content, path } if copy != 0 => {
                let entered = self
                    .iterations
                    .as_ref()
                    .and_then(|iterations| iterations.entered.get(&content).copied());
                if let Some(entered) = entered {
                    let before = self.state.leaf(entered, path)?;
                    let before = self.lin_at(copy, AtomKey::Value(before))?;
                    self.give(Literal::equal(&this, &before), true);
                }
            }
            Node::Sub { value: whole, path } if cases && self.truths && path.as_slice() == [Step::Tag] => {
                let named = std::mem::replace(&mut self.copy, copy);
                self.define_truth(&this, whole)?;
                self.copy = named;
            }
            Node::Constant(constant) => {
                self.give(Literal::equal(&this, &Lin::constant(Num::from(constant))), true);
            }
            Node::DerivedConst(id) => {
                if let Some(computed) = self.derived_const(copy, value, id)? {
                    self.give(Literal::equal(&this, &computed), true);
                }
            }
            Node::Operation { .. } => {
                if let Some(constant) = self.constant_of(key) {
                    self.give(Literal::equal(&this, &Lin::constant(constant)), true);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The definition of `this`, the number of the variant the truth value
    /// `whole` holds [DER-1]: `True`'s where what `whole` states holds, and
    /// `False`'s where it does not. A value equality adds one choice for
    /// each of its parts and one for its complement, so its choices grow
    /// with its parts, and a truth row reads its operands' own variants,
    /// whose definitions are theirs to open.
    fn define_truth(&mut self, this: &Lin, whole: ValueId) -> Result<(), StateFailure> {
        let is = |tag: &Lin, truth: bool| Literal::equal(tag, &Lin::constant(Num::from(i128::from(truth_tag(truth)))));
        let stated = truth::stated(self.state, whole)?;
        match stated.as_ref() {
            Stated::Unlisted | Stated::Nothing => {}
            Stated::Row { operation, operands } => {
                let mut tags = Vec::with_capacity(operands.len());
                for operand in operands {
                    let tag = self.state.tag(*operand)?;
                    tags.push(self.lin(AtomKey::Value(tag))?);
                }
                let alternatives = match (operation, tags.as_slice()) {
                    (IrBooleanOperation::Not, [inner]) => vec![
                        vec![is(this, true), is(inner, false)],
                        vec![is(this, false), is(inner, true)],
                    ],
                    (IrBooleanOperation::And, [left, right]) => vec![
                        vec![is(this, true), is(left, true), is(right, true)],
                        vec![is(this, false), is(left, false)],
                        vec![is(this, false), is(right, false)],
                    ],
                    (IrBooleanOperation::Or, [left, right]) => vec![
                        vec![is(this, true), is(left, true)],
                        vec![is(this, true), is(right, true)],
                        vec![is(this, false), is(left, false), is(right, false)],
                    ],
                    (IrBooleanOperation::ExclusiveOr, [left, right]) => [(true, false), (false, true), (true, true), (false, false)]
                        .map(|(a, b)| vec![is(this, a != b), is(left, a), is(right, b)])
                        .to_vec(),
                    _ => return Err(StateFailure(format!("the truth row {operation:?} has {} operands", tags.len()))),
                };
                self.hold(alternatives, true);
            }
            Stated::Parts { parts, agrees } => {
                let (agree, differ) = (is(this, *agrees), is(this, !*agrees));
                if parts.iter().all(|part| part.guards.is_empty() && self.held.contains(&part.relation)) {
                    self.give(agree, true);
                    return Ok(());
                }
                if let [part] = parts.as_slice()
                    && part.guards.is_empty()
                {
                    if self.held.contains(&part.negation) {
                        self.give(differ, true);
                        return Ok(());
                    }
                    let mut alternatives = Vec::new();
                    for (literal, relation) in [(agree, &part.relation), (differ, &part.negation)] {
                        for mut case in self.alternatives(relation, true)? {
                            case.push(literal.clone());
                            alternatives.push(case);
                        }
                    }
                    self.hold(alternatives, true);
                    return Ok(());
                }
                let mut complement = vec![vec![agree]];
                for part in parts {
                    let mut holds = vec![vec![differ.clone()]];
                    let mut apart = vec![Vec::new()];
                    for guard in &part.guards {
                        holds.extend(self.alternatives(&guard.denied(), true)?);
                        apart = both(&apart, &self.alternatives(guard, true)?);
                    }
                    holds.extend(self.alternatives(&part.relation, true)?);
                    complement.extend(both(&apart, &self.alternatives(&part.negation, true)?));
                    // A part that holds of any two values states nothing.
                    if !holds.iter().any(Vec::is_empty) {
                        self.hold(holds, true);
                    }
                }
                self.hold(complement, true);
            }
        }
        Ok(())
    }

    /// What a const expression over const generics computes, exactly in every
    /// instance [CONST-1]: `+`, `-`, and `*` by a constant. A quotient, a
    /// remainder and a product of two const generics are no affine sum, so
    /// such an expression is one value of which nothing else is known.
    fn derived_const(&mut self, copy: u8, value: ValueId, id: DerivedConstId) -> Result<Option<Lin>, StateFailure> {
        let derived = self
            .state
            .types()
            .derived_consts
            .get(id.0 as usize)
            .copied()
            .ok_or_else(|| StateFailure(format!("no const expression {id:?}")))?;
        // Every term of a const expression has the type the expression has.
        let Some(CheckedType::Integer(ty)) = self.state.type_of(value) else {
            return Err(StateFailure(format!("the const expression {id:?} has no integer type")));
        };
        let left = self.state.const_argument(derived.left, ty)?;
        let left = self.lin_at(copy, AtomKey::Value(left))?;
        let right = self.state.const_argument(derived.right, ty)?;
        let right = self.lin_at(copy, AtomKey::Value(right))?;
        Ok(match derived.operation {
            ConstOperation::Add => Some(left.plus(&right)),
            ConstOperation::Subtract => Some(left.minus(&right)),
            ConstOperation::Multiply if left.terms.is_empty() => Some(right.scaled(&left.constant)),
            ConstOperation::Multiply if right.terms.is_empty() => Some(left.scaled(&right.constant)),
            ConstOperation::Multiply | ConstOperation::Divide | ConstOperation::Remainder => None,
        })
    }

    /// Each join's one choice [DER-1]: for each input the join does not leave
    /// out [STATE-4], the selector at that
    /// input, each joined value the one that input passes, and the facts that
    /// input's conditions give; or the join bypassed. It names the values it
    /// defines and those its inputs' facts name. A join some of whose inputs
    /// did not pass an earlier join, taking one of those inputs or itself
    /// bypassed, bypassed that earlier join; taking another input, it did
    /// not.
    pub(crate) fn bypasses(&mut self) -> Result<(), StateFailure> {
        for ((copy, join), cases) in std::mem::take(&mut self.joins) {
            let join = IrBlockId(join);
            let arms = self.state.arm_sources(join).len();
            let selector = Lin::atom(self.atom_at(copy, AtomKey::Selector(join))?);
            let mut alternatives = Vec::with_capacity(arms + 1);
            let left_out = self.state.left_out(join).to_vec();
            for arm in (0..=arms).filter(|arm| !left_out.contains(arm)) {
                let mut case = vec![Literal::equal(&selector, &Lin::constant(Num::from(arm as i128)))];
                if arm < arms {
                    for (value, inputs) in &cases.values {
                        if let Some(input) = inputs.get(arm) {
                            case.push(Literal::equal(value, input));
                        }
                    }
                    for (excluded, conclusions) in &cases.facts {
                        if !excluded.contains(&arm) {
                            case.extend(conclusions.iter().cloned());
                        }
                    }
                }
                alternatives.push(case);
            }
            self.problem.choices.push(Choice {
                alternatives,
                join: Some(JoinChoice {
                    join: join.0,
                    order: self.state.rank(join),
                    names: self.join_names.get(&(copy, join)).cloned().unwrap_or_default(),
                }),
            });
        }
        let selectors = self
            .atom_keys
            .iter()
            .filter_map(|key| match key {
                (copy, AtomKey::Selector(join)) => Some((*copy, *join)),
                _ => None,
            })
            .collect::<Vec<_>>();
        for (later_copy, later) in &selectors {
            let sources = self.state.arm_sources(*later);
            for (earlier_copy, earlier) in &selectors {
                // One iteration's join bypasses an earlier join of its own
                // iteration or one before the loop.
                if (earlier_copy, earlier) == (later_copy, later) || (earlier_copy != later_copy && *earlier_copy != 0) {
                    continue;
                }
                let passed = sources
                    .iter()
                    .map(|source| self.state.dominates(*earlier, *source))
                    .collect::<Vec<_>>();
                if !passed.contains(&true) || !passed.contains(&false) {
                    continue;
                }
                let mut bypassing = passed
                    .iter()
                    .enumerate()
                    .filter(|(_, passed)| !**passed)
                    .map(|(arm, _)| arm)
                    .collect::<Vec<_>>();
                bypassing.push(sources.len());
                let guard = self.selector_at(*later_copy, *later, bypassing)?;
                let earlier_arms = self.state.arm_sources(*earlier).len();
                let conclusion = self.selector_at(*earlier_copy, *earlier, [earlier_arms])?;
                self.problem.rules.push(Rule {
                    guards: vec![guard],
                    conclusions: vec![conclusion],
                    reaches: false,
                });
                let passing = passed
                    .iter()
                    .enumerate()
                    .filter(|(_, passed)| **passed)
                    .map(|(arm, _)| arm)
                    .collect::<Vec<_>>();
                let guard = self.selector_at(*later_copy, *later, passing)?;
                let selector = Lin::atom(self.atom_at(*earlier_copy, AtomKey::Selector(*earlier))?);
                self.problem.rules.push(Rule {
                    guards: vec![guard],
                    conclusions: vec![Literal::below(&selector, &Lin::constant(Num::from(earlier_arms as i128)))],
                    reaches: false,
                });
            }
        }
        Ok(())
    }
}

/// Each alternative of `left` with each of `right`: the alternatives of
/// their conjunction.
fn both(left: &[Vec<Literal>], right: &[Vec<Literal>]) -> Vec<Vec<Literal>> {
    left.iter()
        .flat_map(|left| right.iter().map(move |right| [left.as_slice(), right.as_slice()].concat()))
        .collect()
}

/// The integer a constant key stands for in `state`: an integer literal's
/// value at its type, a storage row's constant, or a variant's number.
pub(crate) fn constant_of(state: &State<'_>, key: AtomKey) -> Option<Num> {
    match key {
        AtomKey::Value(value) => state.integer(value),
        AtomKey::Stored(_) | AtomKey::Selector(_) => None,
    }
}

/// The bounds `B` at which `x <= B`, `x` being `value` without its constant,
/// is `literal` or its negation, where `literal` compares that expression
/// with a constant: a bound gives the one of its side, an equality or a
/// disequality with `c` gives `c` and `c - 1`.
fn compared_bounds(value: &Lin, literal: &Literal) -> Vec<Num> {
    let (Some((first, along)), Some((literal_first, against))) = (value.terms.first(), literal.lin.terms.first())
    else {
        return Vec::new();
    };
    if *first != *literal_first || value.terms.len() != literal.lin.terms.len() {
        return Vec::new();
    }
    // `literal.lin` is `(p / q) * x + k` where every term is proportional.
    let (p, q) = (against, along);
    if !value
        .terms
        .iter()
        .zip(&literal.lin.terms)
        .all(|((atom, a), (other, b))| atom == other && b.times(q) == a.times(p))
    {
        return Vec::new();
    }
    // Times q * q > 0: `alpha * x + beta`.
    let alpha = p.times(q);
    let beta = literal.lin.constant.times(q).times(q);
    match &literal.rel {
        Rel::Le if alpha.is_positive() => beta.neg().div_floor(&alpha).into_iter().collect(),
        Rel::Le => beta
            .div_ceil(&alpha.neg())
            .map(|least| least.minus(&Num::ONE))
            .into_iter()
            .collect(),
        Rel::Eq | Rel::Ne => beta
            .neg()
            .div_exact(&alpha)
            .map(|c| vec![c.clone(), c.minus(&Num::ONE)])
            .unwrap_or_default(),
        _ => Vec::new(),
    }
}
