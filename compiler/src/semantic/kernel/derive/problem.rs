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
//! a choice whose cases are tried. A read of a version along a path with integer
//! subscripts is a read atom, so reads whose subscripts the equalities make
//! equal are one value.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use super::super::number::Num;
use super::super::relation::{
    DomainAtom, Linear, RangeClause, Read, Relation, SelectedRow, Shared, WholeAtom,
};
use super::super::sources::operations::{constant_domain_value, constant_operand};
use super::super::state::conditions::ConditionId;
use super::super::state::facts::{ClauseRoots, Fact, FamilySum, Instance, Selected};
use super::super::state::loops::CountedLoop;
use super::super::state::values::{Condition, Node, Step, ValueId};
use super::super::state::{Evaluated, Point, State, StateFailure};
use super::super::truth::{self, Stated};
use super::FactChain;
use super::instances::INSTANCES;
use super::literal::{AtomId, Lin, Literal, Rel};
use super::search::{Choice, Given, JoinChoice, Problem, Rule};
use super::theory::AtomKind;
use crate::ir::{IrBlockId, IrBooleanOperation, IrValueId};
use crate::semantic::model::{CheckedMeasure, IntegerType};

mod clauses;
mod combine;

pub(super) use combine::ways_of;
use combine::{alike, is, odd_cases};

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
    /// The truth value of a combination nested in another, by number.
    Combination(u32),
    /// Half of what an exclusive or's parity leaves, by number.
    Parity(u32),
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
    if let Node::Product(factors) = state.node(value) {
        return state.product_range(factors);
    }
    let (least, greatest) = state.range_of(value)?;
    Some((Num::from(least), Num::from(greatest)))
}

/// Adds alternatives that hold to a problem: one alternative as literals
/// given, none as a contradiction, and several as a choice whose cases are tried.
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
        _ => problem.choices.push(Choice {
            alternatives,
            join: None,
        }),
    }
}

/// The conditions on a range fact are deferred with the clause. Neither
/// its joins nor the tag of a routed result enter the basis [DER-3].
#[derive(Clone)]
struct RangeFact {
    copy: u8,
    under: Option<ConditionId>,
    route: Option<Fact>,
    clause: RangeClause<Read>,
    at: Point,
    roots: ClauseRoots,
}

/// What a join's choice gathers: each joined value with the value each
/// input passes, and each fact under the join alone with the inputs it holds
/// on.
#[derive(Clone, Default)]
struct JoinCases {
    values: Vec<(Lin, Vec<Lin>)>,
    facts: Vec<(Vec<usize>, Vec<Literal>)>,
}

impl JoinCases {
    fn selectors(
        &self,
        start: (usize, usize),
        arms: usize,
        omitted: &[usize],
        out: &mut Vec<Literal>,
    ) {
        for arm in 0..arms {
            if !omitted.contains(&arm) {
                self.visit(arm, start, |literal| out.push(literal.clone()));
            }
        }
    }

    /// The input literals are selectors even before bypasses assembles the
    /// final choice. Visiting one never asserts that its arm was taken.
    fn visit(&self, arm: usize, (values, facts): (usize, usize), mut take: impl FnMut(&Literal)) {
        for (value, inputs) in &self.values[values..] {
            if let Some(input) = inputs.get(arm) {
                take(&Literal::equal(value, input));
            }
        }
        for (holding, conclusions) in &self.facts[facts..] {
            if holding.contains(&arm) {
                conclusions.iter().for_each(&mut take);
            }
        }
    }
}

/// Prefixes already inspected and distinct indices per original family.
/// Each polarity starts with an empty survey [DER-1, DER-2].
#[derive(Default)]
pub(crate) struct FamilyRounds {
    given: usize,
    choices: usize,
    rules: usize,
    joins: BTreeMap<(u8, u32), (usize, usize)>,
    formed: Vec<BTreeSet<Num>>,
}

/// Which alternatives of a condition are taken.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Taken {
    All,
    /// Those under a condition of an earlier join too: a fact under one join
    /// alone is a case of that join's choice.
    Further,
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
pub(crate) type Former<'s, 'f> = Forming<&'s mut State<'f>>;

/// The complete input at one access, kept apart from the literals being
/// formed. A goal or a trial can never supply a bound to its own query.
#[derive(Clone)]
struct DomainState {
    point: Point,
    facts: FactChain,
    values: HashMap<DomainAtom<ValueId>, Option<bool>>,
}

/// What is formed of a problem so far, kept apart from its state where `S`
/// is `()`: a problem that others start as.
#[derive(Clone)]
pub(crate) struct Forming<S> {
    pub(crate) state: S,
    point: Point,
    pub(crate) problem: Problem,
    keys: HashMap<Key, AtomId>,
    atom_keys: Vec<Key>,
    bases: HashMap<Base, u32>,
    /// The atom of each read by its base and subscripts: two values that
    /// read one version along one path at one subscript are one atom.
    read_atoms: HashMap<(u32, Vec<Lin>), AtomId>,
    /// Each read the problem names, in the order it came to name them, with
    /// its base: a read an applied row's operands come down to is one, though
    /// it is no atom.
    named_reads: Vec<(u32, Key)>,
    /// The operands of the rows the problem's atoms are values of, those of
    /// their operands included.
    row_operands: HashSet<Key>,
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
    /// The same of the operands of each application it is over.
    clause_operands: HashMap<usize, Option<Vec<Shared<super::instances::Template>>>>,
    /// The value of each application of the clause being formed at arbitrary
    /// bound variables.
    clause_applications: Evaluated,
    /// The clauses' reads of a row's result over a bound variable, by the
    /// number a clause's [`super::instances::Key::Apply`] gives one.
    applied_reads: Vec<Arc<clauses::AppliedRead>>,
    /// The number of each row a domain atom names.
    domain_rows: HashMap<SelectedRow, u32>,
    /// Separate inputs for the entry and the two iteration copies [PAR-2].
    domains: HashMap<u8, DomainState>,
    /// The atoms each join's guarded facts name, and the atom of each value
    /// it defines, by iteration.
    join_names: HashMap<(u8, IrBlockId), Vec<AtomId>>,
    /// The cases of each join's choice, by iteration, gathered as its values
    /// are defined and its guarded facts are read.
    joins: BTreeMap<(u8, u32), JoinCases>,
    /// The problem's number of each condition of the state's facts, by the
    /// iteration it is read in, whole or without the alternatives that are a
    /// case of its join's choice.
    conditions: HashMap<(u8, ConditionId, Taken), usize>,
    /// Each family of the state's facts [OP-17], with the condition it is
    /// under, for step 1 to instantiate.
    families: Vec<(u8, Option<ConditionId>, FamilySum, FamilySum)>,
    /// Whether step 1 formed more than [`INSTANCES`] instances of one
    /// family [DER-2].
    pub(crate) over_instances: bool,
    /// Whether step 2 opened a value whose own definition names more values
    /// than a problem holds atoms [DER-2].
    pub(crate) over_atoms: bool,
    /// Each range clause of the state's facts, with the condition it
    /// is under, for step 1 to instantiate once the problem's
    /// reads are known ([`Self::range_clauses`]).
    range_facts: Vec<RangeFact>,
    /// Each instance a fact states at written values [PRF-2], with the
    /// condition it is under.
    instances: Vec<(u8, Option<ConditionId>, Instance)>,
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
    /// The truth value of each combination that has one.
    combinations: HashMap<combine::Combination, AtomId>,
    /// Whether the parity of an exclusive or is stated, as it is wherever
    /// its cases can be tried.
    states_parity: bool,
    /// The parity of each exclusive or, taken as the definitions are opened.
    parities: Vec<Option<Literal>>,
}

impl<S> Forming<S> {
    /// What is formed over another state, or over none, with the state it
    /// was formed over.
    pub(crate) fn over<T>(self, state: T) -> (S, Forming<T>) {
        let formed = Forming {
            state,
            point: self.point,
            problem: self.problem,
            keys: self.keys,
            atom_keys: self.atom_keys,
            bases: self.bases,
            read_atoms: self.read_atoms,
            named_reads: self.named_reads,
            row_operands: self.row_operands,
            version_reads: self.version_reads,
            surveyed: self.surveyed,
            clause_reads: self.clause_reads,
            clause_read_places: self.clause_read_places,
            clause_offsets: self.clause_offsets,
            clause_operands: self.clause_operands,
            clause_applications: self.clause_applications,
            applied_reads: self.applied_reads,
            domain_rows: self.domain_rows,
            domains: self.domains,
            join_names: self.join_names,
            joins: self.joins,
            conditions: self.conditions,
            families: self.families,
            over_instances: self.over_instances,
            over_atoms: self.over_atoms,
            range_facts: self.range_facts,
            instances: self.instances,
            opened: self.opened,
            iterations: self.iterations,
            accesses: self.accesses,
            copy: self.copy,
            varies: self.varies,
            truths: self.truths,
            states_parity: self.states_parity,
            held: self.held,
            combinations: self.combinations,
            parities: self.parities,
        };
        (self.state, formed)
    }
}

impl<'s, 'f> Former<'s, 'f> {
    pub(crate) fn new(state: &'s mut State<'f>, point: Point) -> Self {
        Self {
            truths: state.reads_truths(),
            states_parity: true,
            held: HashSet::new(),
            state,
            point,
            problem: Problem::default(),
            keys: HashMap::new(),
            atom_keys: Vec::new(),
            bases: HashMap::new(),
            read_atoms: HashMap::new(),
            named_reads: Vec::new(),
            row_operands: HashSet::new(),
            version_reads: HashMap::new(),
            surveyed: 0,
            clause_reads: Vec::new(),
            clause_read_places: HashMap::new(),
            clause_offsets: HashMap::new(),
            clause_operands: HashMap::new(),
            clause_applications: Evaluated::default(),
            applied_reads: Vec::new(),
            domain_rows: HashMap::new(),
            domains: HashMap::new(),
            join_names: HashMap::new(),
            joins: BTreeMap::new(),
            conditions: HashMap::new(),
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
            combinations: HashMap::new(),
            parities: Vec::new(),
        }
    }

    /// This problem with the definitions of computed truth values left out,
    /// for a question read with no case [OP-18]: a definition no fact
    /// decides is a choice, whose cases such a question never tries.
    pub(crate) fn with_no_truths(mut self) -> Self {
        self.truths = false;
        self.states_parity = false;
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
        if let Some(access) = usize::from(self.copy)
            .checked_sub(1)
            .and_then(|iteration| self.accesses.get_mut(iteration))
        {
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
        self.state
            .definition_block(value)
            .is_some_and(|block| self.in_loop(block))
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
            // The literals a combination is over name their iterations.
            AtomKey::Combination(_) | AtomKey::Parity(_) => false,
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
        Some((
            u8::try_from(position + 1).ok()?,
            AtomKey::Value(iterations.counter),
        ))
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
        let atom = AtomId::try_from(self.problem.atoms.len())
            .map_err(|_| StateFailure("too many atoms".to_owned()))?;
        self.problem.atoms.push(kind);
        self.atom_keys.push(keyed);
        self.keys.insert(keyed, atom);
        if let Some(read) = read {
            self.read_atoms.insert(read, atom);
        } else if let AtomKey::Value(value) = key {
            self.name_operands(copy, value)?;
        }
        Ok(atom)
    }

    /// Names the reads the operands of the row `value` is an application of,
    /// or a part of one, come down to: those the problem would name with each
    /// operand an atom and its definition open. A row's value is that row of
    /// its operands' values [STATE-3], so a clause about the row at a read is
    /// about this value whether or not a result fact names the read.
    fn name_operands(&mut self, copy: u8, value: ValueId) -> Result<(), StateFailure> {
        // A truth value's atom is the number of its variant.
        let row = match self.state.node(value) {
            Node::Sub { value: whole, .. } => *whole,
            _ => value,
        };
        let mut open = self
            .state
            .operands(row)
            .iter()
            .map(|operand| (copy, *operand))
            .collect::<Vec<_>>();
        while let Some((copy, operand)) = open.pop() {
            let key = AtomKey::Value(operand);
            let keyed = (self.copy_of(copy, key), key);
            if !self.row_operands.insert(keyed) {
                continue;
            }
            let parts = match self.state.node(operand).clone() {
                Node::InIteration { copy, value } => {
                    open.push((copy, value));
                    continue;
                }
                Node::Operation { operands, .. } | Node::Product(operands) => operands,
                Node::Sum { terms, .. } => terms.into_iter().map(|(term, _)| term).collect(),
                Node::Cond {
                    conditions,
                    then,
                    otherwise,
                } => conditions
                    .iter()
                    .flat_map(Condition::operands)
                    .chain([then, otherwise])
                    .collect(),
                Node::Select { arms, .. } => arms,
                Node::ReadBack { written, .. } => vec![written],
                node => {
                    let Some((base, mut parts)) = self.read_base(copy, operand)? else {
                        continue;
                    };
                    let base = self.base_id(base);
                    self.named_reads.push((base, keyed));
                    if let Node::Header { content, path } = node
                        && let Some(before) = self.entered(copy, content, path)?
                    {
                        parts.push(before);
                    }
                    parts
                }
            };
            open.extend(parts.into_iter().map(|part| (copy, part)));
        }
        Ok(())
    }

    /// In a problem over two iterations, what a header value but the
    /// binder's, the value of `content` along `path`, entered the loop with
    /// [PAR-2].
    fn entered(
        &mut self,
        copy: u8,
        content: IrValueId,
        path: Vec<Step>,
    ) -> Result<Option<ValueId>, StateFailure> {
        let entered = self
            .iterations
            .as_ref()
            .filter(|_| copy != 0)
            .and_then(|iterations| iterations.entered.get(&content).copied());
        entered
            .map(|entered| self.state.leaf(entered, path))
            .transpose()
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
    fn version_path(
        &mut self,
        value: ValueId,
    ) -> Result<Option<(Version, Vec<Step>)>, StateFailure> {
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
    fn read_base(
        &mut self,
        copy: u8,
        value: ValueId,
    ) -> Result<Option<(Base, Vec<ValueId>)>, StateFailure> {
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

    /// Whether the problem has an atom for `value` already.
    pub(crate) fn names(&self, value: ValueId) -> bool {
        self.keys.contains_key(&(0, AtomKey::Value(value)))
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
                        lin = lin.plus(
                            &self
                                .lin_at(copy, AtomKey::Value(value))?
                                .scaled(&coefficient),
                        );
                    }
                    return Ok(lin);
                }
                Node::InIteration { copy, value } => {
                    return self.lin_at(copy, AtomKey::Value(value));
                }
                // A product is one for its factors as each iteration names
                // them.
                Node::Product(factors) if self.iterations.is_some() => {
                    let mut named = Vec::with_capacity(factors.len());
                    for factor in factors {
                        let factor = self.lin_at(copy, AtomKey::Value(factor))?;
                        named.push(self.value_of(&factor, 0)?);
                    }
                    let product = self.state.product_of(named)?;
                    if product != value {
                        return self.lin_at(copy, AtomKey::Value(product));
                    }
                }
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
            let Some((copy, AtomKey::Value(value))) = self.atom_keys.get(*atom as usize).copied()
            else {
                return Err(StateFailure(
                    "a subscript names an atom that is no value".to_owned(),
                ));
            };
            let value = if copy == within {
                value
            } else {
                self.state.in_iteration(copy, value)?
            };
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

    /// Only a full problem supplies this input. The no-case calculation in
    /// constant_with forms facts without it, so a symbolic query stays symbolic
    /// there and never starts another interval calculation. DER-3 keeps its
    /// own support tags and exclusions.
    pub(super) fn domain_state(&mut self, point: Point, facts: &FactChain) {
        self.domains.insert(
            self.copy,
            DomainState {
                point,
                facts: facts.clone(),
                values: HashMap::new(),
            },
        );
    }

    /// OP-17 gives the same value in a fact, an instance or the goal.
    fn domain_value(&mut self, atom: &DomainAtom<ValueId>) -> Result<Option<bool>, StateFailure> {
        let mut values = Vec::with_capacity(atom.operands.len());
        for (position, operand) in atom.operands.iter().enumerate() {
            let lin = self.lin_of(operand)?;
            let value = match operand.terms.as_slice() {
                _ if lin.is_constant() => constant_operand(&atom.row, position, &lin.constant),
                [(value, Num::Small(1))] if operand.constant.is_zero() => {
                    self.state.constant_value(*value)
                }
                _ => None,
            };
            let Some(value) = value else {
                let Some(input) = self.domains.get_mut(&self.copy) else {
                    return Ok(None);
                };
                if let Some(answer) = input.values.get(atom) {
                    return Ok(*answer);
                }
                let facts = input.facts.iter().collect::<Vec<_>>();
                let answer = super::constant_atom(
                    self.state,
                    input.point,
                    &facts,
                    &super::Tags::default(),
                    atom,
                )?
                .map(|(holds, _)| holds == atom.positive);
                input.values.insert(atom.clone(), answer);
                return Ok(answer);
            };
            values.push(value);
        }
        Ok(constant_domain_value(&atom.row, &values).map(|holds| holds == atom.positive))
    }

    fn domain(
        &mut self,
        atom: &DomainAtom<ValueId>,
        positive: bool,
    ) -> Result<Literal, StateFailure> {
        let mut operands = Vec::with_capacity(atom.operands.len());
        for operand in &atom.operands {
            operands.push(self.lin_of(operand)?);
        }
        let next = u32::try_from(self.domain_rows.len()).unwrap_or(u32::MAX);
        let row = *self.domain_rows.entry(atom.row.clone()).or_insert(next);
        Ok(Literal::domain(row, operands, atom.positive == positive))
    }

    fn whole(
        &mut self,
        atom: &WholeAtom<ValueId>,
        positive: bool,
    ) -> Result<Literal, StateFailure> {
        self.problem.unlisted |= atom.unlisted();
        let [left, right] = atom.operands();
        Ok(Literal::whole(
            self.lin_of(left)?,
            self.lin_of(right)?,
            atom.equal() == positive,
        ))
    }

    /// Adds alternatives that hold, as [`hold`] does.
    pub(crate) fn hold(&mut self, alternatives: Vec<Vec<Literal>>, reaches: bool) {
        hold(&mut self.problem, alternatives, reaches);
    }

    fn selector_is(
        &mut self,
        join: IrBlockId,
        arms: impl IntoIterator<Item = usize>,
    ) -> Result<Literal, StateFailure> {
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
        let (under, inner) = match fact {
            Fact::Guarded { condition, fact } => (Some(*condition), fact.as_ref()),
            _ => (None, fact),
        };
        let (body, route) = match inner {
            Fact::When { guard, fact } => (fact.as_ref(), Some(guard.as_ref())),
            _ => (inner, None),
        };
        if let Fact::Clause {
            clause, at, roots, ..
        } = body
        {
            self.range_facts.push(RangeFact {
                copy: self.copy,
                under,
                route: route.cloned(),
                clause: clause.clone(),
                at: *at,
                roots: roots.clone(),
            });
            return Ok(());
        }
        match inner {
            Fact::When { guard, fact } => return self.when(under, guard, fact),
            Fact::Family { when, then } => {
                self.families
                    .push((self.copy, under, when.clone(), then.clone()));
                return Ok(());
            }
            Fact::Instance(instance) => {
                self.instances.push((self.copy, under, instance.clone()));
                return Ok(());
            }
            _ => {}
        }
        let Some(under) = under else {
            let Some((literals, reaches)) = self.stated(inner)? else {
                return Ok(());
            };
            if let Fact::Relation(relation) = inner
                && self.truths
                && self.iterations.is_none()
            {
                self.held.insert(relation.clone());
            }
            self.hold(vec![literals], reaches);
            return Ok(());
        };
        let Some((conclusions, _)) = self.stated(inner)? else {
            return Ok(());
        };
        // A fact under one join's condition is a case of that join's choice
        // [DER-1]; under several it is asserted where its conditions are
        // entailed.
        let condition = self.state.condition(under)?;
        let selector = AtomKey::Selector(condition.join);
        self.atom_at(self.copy, selector)?;
        let copy = self.copy_of(self.copy, selector);
        let named = conclusions.iter().flat_map(Literal::names);
        self.join_names
            .entry((copy, condition.join))
            .or_default()
            .extend(named);
        let alone = condition
            .alternatives
            .iter()
            .filter(|(_, further)| further.is_none());
        for (arms, _) in alone {
            let cases = self.joins.entry((copy, condition.join.0)).or_default();
            cases.facts.push((arms.clone(), conclusions.clone()));
        }
        if condition
            .alternatives
            .iter()
            .any(|(_, further)| further.is_some())
        {
            let under = Some(self.joins_condition(under, Taken::Further)?);
            self.problem.rules.push(Rule {
                condition: Vec::new(),
                under,
                guards: Vec::new(),
                conclusions,
            });
        }
        Ok(())
    }

    /// A fact with no condition of its own as literals that all hold, and
    /// whether they make the values they name reached; `None` for one with a
    /// condition of its own.
    fn stated(&mut self, fact: &Fact) -> Result<Option<(Vec<Literal>, bool)>, StateFailure> {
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
                (vec![literal], true)
            }
            Fact::Relation(relation) | Fact::Measured { relation } => {
                (self.literals(relation, true)?, true)
            }
            Fact::Bound { relation, .. } => (self.literals(relation, true)?, false),
            Fact::Guarded { .. }
            | Fact::When { .. }
            | Fact::Family { .. }
            | Fact::Clause { .. }
            | Fact::Instance(_) => return Ok(None),
        }))
    }

    /// The problem's condition that is the state's `condition`, or `taken` of
    /// its alternatives, formed once with those it names.
    fn joins_condition(
        &mut self,
        condition: ConditionId,
        taken: Taken,
    ) -> Result<usize, StateFailure> {
        if let Some(known) = self.conditions.get(&(self.copy, condition, taken)) {
            return Ok(*known);
        }
        let mut missing = BTreeSet::new();
        let mut pending = self.further(condition)?;
        while let Some(next) = pending.pop() {
            if !self.conditions.contains_key(&(self.copy, next, Taken::All)) && missing.insert(next)
            {
                pending.extend(self.further(next)?);
            }
        }
        // Each names only conditions numbered before it.
        for next in missing {
            self.form_condition(next, Taken::All)?;
        }
        self.form_condition(condition, taken)
    }

    /// The conditions the alternatives of `condition` name.
    fn further(&self, condition: ConditionId) -> Result<Vec<ConditionId>, StateFailure> {
        let condition = self.state.condition(condition)?;
        #[cfg(test)]
        super::super::state::conditions::counted::add(condition.alternatives.len());
        Ok(condition
            .alternatives
            .iter()
            .filter_map(|(_, further)| *further)
            .collect())
    }

    /// [`Self::joins_condition`] where those `condition` names are formed.
    fn form_condition(
        &mut self,
        condition: ConditionId,
        taken: Taken,
    ) -> Result<usize, StateFailure> {
        let formed = self.state.condition(condition)?;
        let mut alternatives = Vec::with_capacity(formed.alternatives.len());
        for (arms, further) in &formed.alternatives {
            let further = match further {
                Some(further) => Some(
                    *self
                        .conditions
                        .get(&(self.copy, *further, Taken::All))
                        .ok_or_else(|| {
                            StateFailure(format!(
                                "{condition:?} names {further:?}, which is not formed"
                            ))
                        })?,
                ),
                None if taken == Taken::Further => continue,
                None => None,
            };
            alternatives.push((
                self.selector_is(formed.join, arms.iter().copied())?,
                further,
            ));
        }
        let number = self.problem.conditions.len();
        self.problem.conditions.push(alternatives);
        self.conditions
            .insert((self.copy, condition, taken), number);
        Ok(number)
    }

    /// Notes that the instances under joins' conditions, a range fact's among
    /// them, name what their guards and conclusions do, for the nearness of
    /// each such join's choice [DER-1]. The instances under one condition are
    /// taken together, so each condition's joins are walked once.
    fn name_at_joins(&mut self) {
        let mut named = BTreeMap::<usize, BTreeSet<AtomId>>::new();
        for rule in &self.problem.rules {
            if let Some(under) = rule.under {
                let atoms = rule
                    .guards
                    .iter()
                    .chain(&rule.conclusions)
                    .flat_map(Literal::names);
                named.entry(under).or_default().extend(atoms);
            }
        }
        for (under, named) in named {
            let mut joins = BTreeSet::new();
            let mut seen = HashSet::from([under]);
            let mut pending = vec![under];
            while let Some(condition) = pending.pop() {
                for (selector, further) in &self.problem.conditions[condition] {
                    joins.extend(selector.atoms());
                    pending.extend(further.filter(|further| seen.insert(*further)));
                }
            }
            for selector in joins {
                if let (copy, AtomKey::Selector(join)) = self.atom_keys[selector as usize] {
                    self.join_names
                        .entry((copy, join))
                        .or_default()
                        .extend(named.iter().copied());
                }
            }
        }
    }

    /// The problem's condition of a fact under `under`.
    fn under(&mut self, under: Option<ConditionId>) -> Result<Option<usize>, StateFailure> {
        under
            .map(|under| self.joins_condition(under, Taken::All))
            .transpose()
    }

    /// Step 1's instance of a clause "when G:" [DER-1]: `fact` asserted where
    /// `guard` holds, under `under`.
    fn when(
        &mut self,
        under: Option<ConditionId>,
        guard: &Fact,
        fact: &Fact,
    ) -> Result<(), StateFailure> {
        let (Some((premises, _)), Some((conclusions, _))) =
            (self.stated(guard)?, self.stated(fact)?)
        else {
            return Ok(());
        };
        let under = self.under(under)?;
        self.problem.rules.push(Rule {
            condition: Vec::new(),
            under,
            guards: premises,
            conclusions,
        });
        Ok(())
    }

    /// `sum (c0 + c1 * j) * value + k0 + k1 * j` at `j`.
    fn family_lin(&mut self, side: &FamilySum, j: &Num) -> Result<Lin, StateFailure> {
        let mut lin =
            Lin::constant(Num::from(side.constant.0).plus(&Num::from(side.constant.1).times(j)));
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
    fn instantiate_families(
        &mut self,
        rounds: &mut FamilyRounds,
        goal: &[Vec<Literal>],
    ) -> Result<(), StateFailure> {
        if self.families.is_empty() {
            return Ok(());
        }
        // Freeze the round before emitting any rule, independent of family order.
        let given = self.problem.given.len();
        let choices = self.problem.choices.len();
        let rules = self.problem.rules.len();
        let mut inputs = Vec::new();
        for (&key, cases) in &self.joins {
            let start = rounds.joins.entry(key).or_default();
            let end = (cases.values.len(), cases.facts.len());
            if *start != end {
                let join = IrBlockId(key.1);
                cases.selectors(
                    *start,
                    self.state.arm_sources(join).len(),
                    self.state.left_out(join),
                    &mut inputs,
                );
                *start = end;
            }
        }
        let families = std::mem::take(&mut self.families);
        rounds.formed.resize_with(families.len(), BTreeSet::new);
        for ((copy, under, when, then), formed) in families.iter().zip(&mut rounds.formed) {
            let copy = *copy;
            self.set_copy(copy);
            if then.terms.iter().any(|(_, _, c1)| *c1 != 0) || then.constant.1 == 0 {
                continue;
            }
            let value = self.family_lin(then, &Num::ZERO)?;
            if value.is_constant() {
                continue;
            }
            // `then` at j is `value + k1 * j`.
            let step = Num::from(then.constant.1);
            let mut compared = BTreeSet::new();
            let literals = self.problem.given[rounds.given..given]
                .iter()
                .map(|g| &g.literal)
                .chain(
                    self.problem.choices[rounds.choices..choices]
                        .iter()
                        .flat_map(|c| c.alternatives.iter().flatten()),
                )
                .chain(
                    self.problem.rules[rounds.rules..rules]
                        .iter()
                        .flat_map(|r| r.guards.iter().chain(&r.conclusions)),
                )
                .chain(&inputs)
                .chain(goal.iter().flatten());
            for literal in literals {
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
            for j in compared {
                if !formed.insert(j.clone()) {
                    continue;
                }
                self.over_instances |= formed.len() > INSTANCES;
                let premise = Literal::at_most(&self.family_lin(when, &j)?, &Lin::default());
                let conclusion = Literal::at_most(&self.family_lin(then, &j)?, &Lin::default());
                let under = self.under(*under)?;
                self.problem.rules.push(Rule {
                    condition: Vec::new(),
                    under,
                    guards: vec![premise],
                    conclusions: vec![conclusion],
                });
            }
        }
        self.families = families;
        rounds.given = given;
        rounds.choices = choices;
        rounds.rules = rules;
        self.set_copy(0);
        Ok(())
    }

    /// Step 2, with each value's type range, for a problem with no range
    /// clause: opens the definition of every atom, until none is left.
    pub(crate) fn open(&mut self) -> Result<(), StateFailure> {
        self.open_with(&[])
    }

    /// The same two rounds as a ranged problem, with no clause selectors.
    pub(crate) fn open_with(&mut self, goal: &[Vec<Literal>]) -> Result<(), StateFailure> {
        self.open_values()?;
        if !self.families.is_empty() {
            let mut rounds = FamilyRounds::default();
            for compared in [goal, &[][..]] {
                self.instantiate_families(&mut rounds, compared)?;
                self.open_values()?;
            }
        }
        self.bypasses()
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
        if opening == Opening::All && self.states_parity {
            for position in 0..self.parities.len() {
                if let Some(parity) = self.parities[position].take() {
                    self.give(parity, true);
                }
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
            AtomKey::Value(value) if matches!(self.state.node(value), Node::Binder(_)) => {
                return Ok(());
            }
            // [`Self::defining`] gives it with the atom.
            AtomKey::Stored(_) => return Ok(()),
            AtomKey::Value(value) => match range_of(self.state, value) {
                Some(range) => range,
                None => return Ok(()),
            },
            AtomKey::Combination(_) => (Num::ZERO, Num::ONE),
            AtomKey::Parity(_) => return Ok(()),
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
            let (least, greatest) = (
                Lin::constant(Num::from(least)),
                Lin::constant(Num::from(greatest)),
            );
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
    /// a program's read, a requirement's, a call's or an exit's. A read's own
    /// fact (`Fact::Measured`) states the bound too; this gives it of the
    /// measures no read names, such as one a definition or an instance of a
    /// range fact brings in, and the cases of a page count. It is no
    /// join's bound and no type's range, so it connects the two. A window's
    /// length and head are at most its capacity. A page count is at most the
    /// length, and with `cases` it is zero where the length is zero and above
    /// zero where the length is, which no judgment without cases reads. The
    /// measure beside it may be a sum a storage row leaves, which is one only
    /// where the call ran ([`Self::defining`]).
    fn measured(
        &mut self,
        atom: AtomId,
        (copy, key): Key,
        cases: bool,
    ) -> Result<(), StateFailure> {
        let AtomKey::Value(value) = key else {
            return Ok(());
        };
        let Some((measure, beside)) = self.state.bound_beside(value)? else {
            return Ok(());
        };
        let (read, beside) = (Lin::atom(atom), self.defining(copy, value, beside)?);
        self.give(Literal::at_most(&read, &beside), true);
        if cases && measure == CheckedMeasure::Pages {
            let (none, one) = (Lin::default(), Lin::constant(Num::ONE));
            self.problem.choices.push(Choice {
                alternatives: vec![
                    vec![Literal::equal(&beside, &none), Literal::equal(&read, &none)],
                    vec![
                        Literal::at_most(&one, &beside),
                        Literal::at_most(&one, &read),
                    ],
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
        let other =
            |former: &mut Self, value: ValueId| former.lin_at(second, AtomKey::Value(value));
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
                let (index, start, end) =
                    (one(self, index)?, other(self, start)?, other(self, end)?);
                if holds {
                    vec![vec![
                        Literal::at_most(&start, &index),
                        Literal::below(&index, &end),
                    ]]
                } else {
                    vec![
                        vec![Literal::below(&index, &start)],
                        vec![Literal::at_most(&end, &index)],
                    ]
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
                let (start, end, length) =
                    (one(self, start)?, one(self, end)?, other(self, length)?);
                if holds {
                    vec![vec![
                        Literal::below(&length, &end),
                        Literal::below(&start, &end),
                    ]]
                } else {
                    vec![
                        vec![Literal::at_most(&end, &length)],
                        vec![Literal::at_most(&end, &start)],
                    ]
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
                condition: vec![Literal::at_most(&low, &lin), Literal::at_most(&lin, &high)],
                under: None,
                guards: Vec::new(),
                conclusions: vec![Literal::equal(&stored, &lin)],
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
                        self.join_names
                            .entry((selected, *join))
                            .or_default()
                            .push(atom);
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
                self.join_names
                    .entry((selected, join))
                    .or_default()
                    .push(atom);
                self.joins
                    .entry((selected, join.0))
                    .or_default()
                    .values
                    .push((this, inputs));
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
            Node::Header { content, path } => {
                if let Some(before) = self.entered(copy, content, path)? {
                    let before = self.lin_at(copy, AtomKey::Value(before))?;
                    self.give(Literal::equal(&this, &before), true);
                }
            }
            Node::Sub { value: whole, path }
                if cases && self.truths && path.as_slice() == [Step::Tag] =>
            {
                let named = std::mem::replace(&mut self.copy, copy);
                self.define_truth(&this, whole)?;
                self.copy = named;
            }
            Node::Constant(constant) => {
                self.give(
                    Literal::equal(&this, &Lin::constant(Num::from(constant))),
                    true,
                );
            }
            Node::Identity { one, .. } => {
                self.give(
                    Literal::equal(&this, &Lin::constant(Num::from(i128::from(one)))),
                    true,
                );
            }
            // A quotient or a remainder is no affine sum, so it is one value
            // of which nothing else is known [CONST-1].
            Node::DerivedConst(_) => {
                let computed = self.state.const_computed(value)?;
                if computed != value {
                    let computed = self.lin_at(copy, AtomKey::Value(computed))?;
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
    /// `False`'s where it does not. An exclusive or also states its parity,
    /// and what states only that another truth value holds a variant, as a
    /// negation or the equality of two `Bool`s does, is one equality with
    /// that value. Any other value equality adds one choice for
    /// each of its parts and one for its complement, so its choices grow
    /// with its parts, and a truth row reads its operands' own variants,
    /// whose definitions are theirs to open.
    fn define_truth(&mut self, this: &Lin, whole: ValueId) -> Result<(), StateFailure> {
        let stated = truth::stated(self.state, whole)?;
        let (holds, fails) = (is(this, true), is(this, false));
        match stated.as_ref() {
            Stated::Nothing => {}
            Stated::Row {
                operation,
                operands,
            } => {
                let mut tags = Vec::with_capacity(operands.len());
                for operand in operands {
                    let tag = self.state.tag(*operand)?;
                    tags.push(self.lin(AtomKey::Value(tag))?);
                }
                match (operation, tags.as_slice()) {
                    (IrBooleanOperation::Not, [inner]) => {
                        self.give(alike(this, inner, false), true);
                    }
                    (IrBooleanOperation::And, [left, right]) => {
                        self.define_any(&fails, &holds, &[is(left, false), is(right, false)]);
                    }
                    (IrBooleanOperation::Or, [left, right]) => {
                        self.define_any(&holds, &fails, &[is(left, true), is(right, true)]);
                    }
                    (IrBooleanOperation::ExclusiveOr, [left, right]) => {
                        let sides = [left.clone(), right.clone()];
                        self.hold(odd_cases(this, &sides), true);
                        let [left, right] = sides;
                        self.parity([this.clone(), left, right])?;
                    }
                    _ => {
                        return Err(StateFailure(format!(
                            "the truth row {operation:?} has {} operands",
                            tags.len()
                        )));
                    }
                }
            }
            Stated::Parts { parts, agrees } => {
                let (agree, differ) = if *agrees {
                    (holds, fails)
                } else {
                    (fails, holds)
                };
                if parts
                    .iter()
                    .all(|part| part.guards.is_empty() && self.held.contains(&part.relation))
                {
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
                    let mut holding = self.literals(&part.relation, true)?;
                    if let [only] = holding.as_slice()
                        && let Some((value, variant)) = self.truth_stated(only)?
                    {
                        self.give(alike(this, &Lin::atom(value), variant == *agrees), true);
                        return Ok(());
                    }
                    holding.insert(0, agree);
                    let mut failing = vec![differ];
                    failing.extend(self.literals(&part.negation, true)?);
                    self.hold(vec![holding, failing], true);
                    return Ok(());
                }
                // The parts' conjunction is the negation of the disjunction
                // of their negations, each part the disjunction of its
                // relation with its guards' negations.
                let mut failing = Vec::with_capacity(parts.len());
                for part in parts {
                    let mut members = Vec::new();
                    let mut open = true;
                    for guard in &part.guards {
                        open = open && self.members(guard, false, false, &mut members)?;
                    }
                    if !(open && self.members(&part.relation, true, false, &mut members)?) {
                        continue;
                    }
                    let holds = match members.as_slice() {
                        [only] => only.clone(),
                        _ => is(&Lin::atom(self.any(members)?), true),
                    };
                    failing.push(self.of_truth(holds.complement()));
                }
                self.define_any(&differ, &agree, &failing);
            }
        }
        Ok(())
    }

    /// Holds the two items of a truth value that `holds` where one of
    /// `members` does.
    fn define_any(&mut self, holds: &Literal, fails: &Literal, members: &[Literal]) {
        for cases in self.any_cases(holds, fails, members) {
            self.hold(cases, true);
        }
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
        self.name_at_joins();
        for ((copy, join), cases) in std::mem::take(&mut self.joins) {
            let join = IrBlockId(join);
            let arms = self.state.arm_sources(join).len();
            let selector = Lin::atom(self.atom_at(copy, AtomKey::Selector(join))?);
            let mut alternatives = Vec::with_capacity(arms + 1);
            let left_out = self.state.left_out(join).to_vec();
            for arm in (0..=arms).filter(|arm| !left_out.contains(arm)) {
                let mut case = vec![Literal::equal(
                    &selector,
                    &Lin::constant(Num::from(arm as i128)),
                )];
                if arm < arms {
                    cases.visit(arm, (0, 0), |literal| case.push(literal.clone()));
                }
                alternatives.push(case);
            }
            self.problem.choices.push(Choice {
                alternatives,
                join: Some(JoinChoice {
                    join: join.0,
                    order: self.state.rank(join),
                    names: self
                        .join_names
                        .get(&(copy, join))
                        .cloned()
                        .unwrap_or_default(),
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
                if (earlier_copy, earlier) == (later_copy, later)
                    || (earlier_copy != later_copy && *earlier_copy != 0)
                {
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
                    condition: vec![guard],
                    under: None,
                    guards: Vec::new(),
                    conclusions: vec![conclusion],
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
                    condition: vec![guard],
                    under: None,
                    guards: Vec::new(),
                    conclusions: vec![Literal::below(
                        &selector,
                        &Lin::constant(Num::from(earlier_arms as i128)),
                    )],
                });
            }
        }
        Ok(())
    }
}

/// The integer a constant key stands for in `state`: an integer literal's
/// value at its type, a storage row's constant, or a variant's number.
pub(crate) fn constant_of(state: &State<'_>, key: AtomKey) -> Option<Num> {
    match key {
        AtomKey::Value(value) => state.integer(value),
        AtomKey::Stored(_)
        | AtomKey::Selector(_)
        | AtomKey::Combination(_)
        | AtomKey::Parity(_) => None,
    }
}

/// The bounds `B` at which `x <= B`, `x` being `value` without its constant,
/// is `literal` or its negation, where `literal` compares that expression
/// with a constant: a bound gives the one of its side, an equality or a
/// disequality with `c` gives `c` and `c - 1`, including each member
/// of an inclusion or exclusion.
fn compared_bounds(value: &Lin, literal: &Literal) -> Vec<Num> {
    let (Some((first, along)), Some((literal_first, against))) =
        (value.terms.first(), literal.lin.terms.first())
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
    // For equality with a label m, x = (m - k) * q / p must be integral.
    let adjacent = |member: &Num| {
        member
            .minus(&literal.lin.constant)
            .times(q)
            .div_exact(p)
            .into_iter()
            .flat_map(|c| [c.clone(), c.minus(&Num::ONE)])
    };
    match &literal.rel {
        Rel::Le => {
            // Times q * q > 0: `alpha * x + beta`.
            let alpha = p.times(q);
            let beta = literal.lin.constant.times(q).times(q);
            let bound = if alpha.is_positive() {
                beta.neg().div_floor(&alpha)
            } else {
                beta.div_ceil(&alpha.neg())
                    .map(|least| least.minus(&Num::ONE))
            };
            bound.into_iter().collect()
        }
        Rel::Eq | Rel::Ne => adjacent(&Num::ZERO).collect(),
        Rel::Excluded(set) | Rel::Included(set) => set.iter().flat_map(adjacent).collect(),
        Rel::Domain { .. } => Vec::new(),
    }
}

/// [DER-1] Only retained join inputs select bounds. An equality opened
/// after round one selects both adjacent bounds, a varying offset neither.
#[test]
fn join_selectors_follow_the_round_and_the_retained_inputs() {
    let k = Lin::atom(0);
    let one = Lin::constant(Num::ONE);
    let offset = Lin::atom(1).plus_constant(&Num::from(16));
    let mut cases = JoinCases::default();
    cases.facts.push((vec![0], vec![Literal::below(&one, &k)]));
    let mut literals = Vec::new();
    cases.selectors((0, 0), 2, &[0], &mut literals);
    assert!(literals.is_empty());
    cases.values.push((k.clone(), vec![one, offset]));
    cases.selectors((0, 1), 2, &[], &mut literals);
    assert_eq!(literals.len(), 2);
    assert_eq!(compared_bounds(&k, &literals[0]), vec![Num::ONE, Num::ZERO]);
    assert!(compared_bounds(&k, &literals[1]).is_empty());
}

/// [DER-1] Both polarities compare 7 - 2*k with each label. Only 1 and
/// 5 have integer solutions, k = 3 and k = 1 respectively.
#[test]
fn set_comparisons_select_adjacent_integral_bounds() {
    let k = Lin::atom(0);
    let expression = k.scaled(&Num::from(-2)).plus_constant(&Num::from(7));
    let excluded = Literal::excluded(expression, [Num::ONE, Num::from(2), Num::from(5)]);
    for literal in [excluded.clone(), excluded.complement()] {
        assert_eq!(
            compared_bounds(&k, &literal),
            vec![Num::from(3), Num::from(2), Num::ONE, Num::ZERO]
        );
    }
}
