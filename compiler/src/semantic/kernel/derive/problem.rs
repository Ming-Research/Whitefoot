//! Forming the problem of an obligation from the state at its point
//! [DER-1]: every fact of the state there under its condition, the range of
//! each value's type, and step 2's definitions of every value the problem
//! reaches.
//!
//! An atom is a value, the variant tag of a value, or a join's selector,
//! the number of the input the join took. A fact guarded at a join holds
//! where the join's selector is one of the arms that have it; a joined value
//! is the join's choice, one case per arm and one where the join was
//! bypassed; a value defined by cases over where its read meets a write is
//! a choice split by cases. A read of a version along a path with integer
//! subscripts is a read atom, so reads whose subscripts the equalities make
//! equal are one value.

use std::collections::{BTreeMap, HashMap};

use super::super::relation::{Atom, CompareOp, DomainAtom, Linear, Relation, SelectedRow};
use super::super::state::facts::{Fact, Selected};
use super::super::state::loops::CountedLoop;
use super::super::state::values::{Condition, Node, Step, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::literal::{AtomId, Lin, Literal};
use super::number::Num;
use super::search::{Choice, Given, JoinChoice, Problem, Rule};
use super::theory::AtomKind;
use crate::IrOperation;
use crate::ir::{IrBlockId, IrConstant, IrValueId};
use crate::semantic::model::{CheckedType, IntegerType};

/// What one atom of a formed problem stands for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum AtomKey {
    Value(ValueId),
    /// The number of the variant a value holds [REL-1].
    Tag(ValueId),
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
    tag: bool,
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

/// The integer an integer constant's bits denote at its type: the low
/// `width` bits, read as two's complement where the type is signed.
fn constant_value(ty: IntegerType, bits: u64) -> Num {
    let width = u32::from(ty.width());
    let masked = if width >= 64 {
        i128::from(bits)
    } else {
        i128::from(bits & ((1_u64 << width) - 1))
    };
    Num::from(if ty.signed() && masked >> (width - 1) & 1 == 1 {
        masked - (1_i128 << width)
    } else {
        masked
    })
}

/// The integer a value is where it is an integer constant: an integer
/// literal's value at its type, or a storage row's constant.
pub(crate) fn integer_constant(state: &State<'_>, value: ValueId) -> Option<Num> {
    match state.node(value) {
        Node::Constant(constant) => Some(Num::from(*constant)),
        // The row's type is the checked type the value is read at.
        Node::Operation { row, operands } if operands.is_empty() => {
            match (state.operation_row(*row), state.type_of(value)) {
                (Some(IrOperation::Constant(IrConstant::Integer { bits, .. })), Some(CheckedType::Integer(ty))) => {
                    Some(constant_value(ty, *bits))
                }
                _ => None,
            }
        }
        _ => None,
    }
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

/// What a join's choice gathers: each joined value with the value each
/// input passes, and each guarded fact with the inputs it excludes.
#[derive(Default)]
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
    domains: HashMap<(SelectedRow, Vec<Lin>), u32>,
    /// The atoms each join's guarded facts name, and the atom of each value
    /// it defines, by iteration.
    join_names: HashMap<(u8, IrBlockId), Vec<AtomId>>,
    /// The cases of each join's choice, by iteration, gathered as its values
    /// are defined and its guarded facts are read.
    joins: BTreeMap<(u8, u32), JoinCases>,
    opened: usize,
    /// The counted loop two of whose iterations the problem judges.
    iterations: Option<CountedLoop>,
    /// The iteration the values a caller names belong to.
    copy: u8,
    /// Whether each value differs between two iterations.
    varies: HashMap<ValueId, bool>,
}

impl<'s, 'f> Former<'s, 'f> {
    pub(crate) fn new(state: &'s mut State<'f>, point: Point) -> Self {
        Self {
            state,
            point,
            problem: Problem::default(),
            keys: HashMap::new(),
            atom_keys: Vec::new(),
            bases: HashMap::new(),
            domains: HashMap::new(),
            join_names: HashMap::new(),
            joins: BTreeMap::new(),
            opened: 0,
            iterations: None,
            copy: 0,
            varies: HashMap::new(),
        }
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
            AtomKey::Value(value) | AtomKey::Tag(value) => self.varies(value),
            AtomKey::Selector(join) => self.in_loop(join),
        };
        if varies { copy } else { 0 }
    }

    /// The atom of `key` in the iteration the caller names values in, added
    /// where the problem has none.
    pub(crate) fn atom(&mut self, key: AtomKey) -> Result<AtomId, StateFailure> {
        self.atom_at(self.copy, key)
    }

    fn atom_at(&mut self, copy: u8, key: AtomKey) -> Result<AtomId, StateFailure> {
        let keyed = (self.copy_of(copy, key), key);
        if let Some(atom) = self.keys.get(&keyed) {
            return Ok(*atom);
        }
        let kind = self.kind(keyed)?;
        let atom = AtomId::try_from(self.problem.atoms.len()).map_err(|_| StateFailure("too many atoms".to_owned()))?;
        self.problem.atoms.push(kind);
        self.atom_keys.push(keyed);
        self.keys.insert(keyed, atom);
        Ok(atom)
    }

    fn kind(&mut self, (copy, key): Key) -> Result<AtomKind, StateFailure> {
        let (tag, value) = match key {
            AtomKey::Value(value) => (false, value),
            AtomKey::Tag(value) => (true, value),
            AtomKey::Selector(_) => return Ok(AtomKind::Plain),
        };
        let (version, path) = match self.state.node(value).clone() {
            Node::Leaf { content, path } => (Version::Content(0, content), path),
            Node::Header { content, path } => (Version::Content(1, content), path),
            Node::Fresh { content, path } => (Version::Content(2, content), path),
            Node::Entry { root, path } => (Version::Entry(root), path),
            Node::Sub { value, path } => (Version::Below(value), path),
            _ => return Ok(AtomKind::Plain),
        };
        if !path.iter().any(|step| matches!(step, Step::Index(_))) {
            return Ok(AtomKind::Plain);
        }
        let mut subscripts = Vec::new();
        let mut holed = Vec::with_capacity(path.len());
        for step in &path {
            if let Step::Index(index) = step {
                subscripts.push(self.lin_at(copy, AtomKey::Value(*index))?);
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
        let base = Base {
            copy: if varies {
                copy
            } else {
                0
            },
            tag,
            version,
            path: holed,
        };
        let next = u32::try_from(self.bases.len()).unwrap_or(u32::MAX);
        let base = *self.bases.entry(base).or_insert(next);
        Ok(AtomKind::Read { base, subscripts })
    }

    /// The integer a constant key stands for: an integer literal's value at
    /// its type, a storage row's constant, or a truth literal's tag.
    fn constant_of(&self, key: AtomKey) -> Option<Num> {
        match key {
            AtomKey::Value(value) => integer_constant(self.state, value),
            AtomKey::Tag(value) => match self.state.node(value) {
                Node::Operation { row, operands } if operands.is_empty() => match self.state.operation_row(*row) {
                    Some(IrOperation::Constant(IrConstant::Bool(truth))) => Some(Num::from(i128::from(*truth))),
                    _ => None,
                },
                _ => None,
            },
            AtomKey::Selector(_) => None,
        }
    }

    /// What a key stands for in a literal: a constant's integer, since a
    /// literal is its mathematical value [REL-2], and otherwise its atom.
    pub(crate) fn lin(&mut self, key: AtomKey) -> Result<Lin, StateFailure> {
        self.lin_at(self.copy, key)
    }

    fn lin_at(&mut self, copy: u8, key: AtomKey) -> Result<Lin, StateFailure> {
        match self.constant_of(key) {
            Some(constant) => Ok(Lin::constant(constant)),
            None => Ok(Lin::atom(self.atom_at(copy, key)?)),
        }
    }

    /// `constant + sum coefficient * value`, constants folded.
    fn sum(&mut self, terms: &[(ValueId, i128)], constant: i128) -> Result<Lin, StateFailure> {
        let mut lin = Lin::constant(Num::from(constant));
        for (value, coefficient) in terms {
            lin = lin.plus(&self.lin(AtomKey::Value(*value))?.scaled(&Num::from(*coefficient)));
        }
        Ok(lin)
    }

    fn lin_of(&mut self, linear: &Linear<ValueId>) -> Result<Lin, StateFailure> {
        self.sum(&linear.terms, linear.constant)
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
    /// alternatives, one of which holds, each a conjunction.
    pub(crate) fn alternatives(&mut self, relation: &Relation<ValueId>, positive: bool) -> Result<Vec<Vec<Literal>>, StateFailure> {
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
            Relation::Not(inner) => self.alternatives(inner, !positive)?,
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
                    let part = self.alternatives(part, positive)?;
                    if product {
                        out = out
                            .iter()
                            .flat_map(|left| {
                                part.iter().map(move |right| {
                                    let mut both = left.clone();
                                    both.extend(right.iter().cloned());
                                    both
                                })
                            })
                            .collect();
                    } else {
                        out.extend(part);
                    }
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
        let (alternatives, reaches) = match inner {
            Fact::Selection { value, selected } => {
                let literal = match selected {
                    Selected::Tag(tag) => Literal::equal(
                        &self.lin(AtomKey::Tag(*value))?,
                        &Lin::constant(Num::from(i128::from(*tag))),
                    ),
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
            Fact::Bound { relation } => (self.alternatives(relation, true)?, false),
            // A clause "when G:", a family and a range clause are facts step
            // 1 instantiates [DER-1]; it forms no instance of them, so they
            // add no literal and no rule.
            Fact::Guarded { .. } | Fact::When { .. } | Fact::Family { .. } | Fact::Clause { .. } => return Ok(()),
        };
        if guards.is_empty() {
            self.hold(alternatives, reaches);
            return Ok(());
        }
        let mut premises = Vec::new();
        for (join, excluded) in &guards {
            let arms = self.state.arm_sources(*join).len();
            premises.push(self.selector_is(*join, (0..arms).filter(|arm| !excluded.contains(arm)))?);
        }
        let named = alternatives.iter().flatten().flat_map(Literal::atoms).collect::<Vec<_>>();
        for (join, _) in &guards {
            let copy = self.copy_of(self.copy, AtomKey::Selector(*join));
            self.join_names.entry((copy, *join)).or_default().extend(named.iter().copied());
        }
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

    /// Step 2, with each value's type range: opens the definition of every
    /// atom not yet opened, until none is left.
    pub(crate) fn open(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::All)?;
        self.bypasses()
    }

    /// The type range of every atom, with no definition opened [DER-3].
    pub(crate) fn ranges(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::Ranges)
    }

    /// The type range of every atom and the definitions that are
    /// equalities, a constant's or an offset's, with no case [STATE-4].
    pub(crate) fn ranges_and_equalities(&mut self) -> Result<(), StateFailure> {
        self.walk(Opening::RangesAndEqualities)
    }

    fn walk(&mut self, opening: Opening) -> Result<(), StateFailure> {
        while self.opened < self.atom_keys.len() {
            let atom = AtomId::try_from(self.opened).unwrap_or(AtomId::MAX);
            let key = self.atom_keys[self.opened];
            self.opened += 1;
            self.range(atom, key)?;
            if opening != Opening::Ranges {
                self.define(atom, key, opening == Opening::All)?;
            }
        }
        Ok(())
    }

    fn give(&mut self, literal: Literal, reaches: bool) {
        self.problem.given.push(Given { literal, reaches });
    }

    fn range(&mut self, atom: AtomId, (_, key): Key) -> Result<(), StateFailure> {
        let (low, high) = match key {
            AtomKey::Value(value) => match self.state.type_of(value) {
                Some(CheckedType::Integer(ty)) => integer_range(ty),
                _ => return Ok(()),
            },
            AtomKey::Tag(value) => match self.state.type_of(value).and_then(|ty| self.state.variants(ty)) {
                Some(count) => (Num::ZERO, Num::from(i128::from(count) - 1)),
                None => return Ok(()),
            },
            AtomKey::Selector(join) => {
                let arms = self.state.arm_sources(join).len() as i128;
                // A join that dominates the point was reached on the way.
                let bypassed = !self.state.dominates(join, self.point.block);
                (Num::ZERO, Num::from(if bypassed { arms } else { arms - 1 }))
            }
        };
        let value = Lin::atom(atom);
        self.give(Literal::at_most(&Lin::constant(low), &value), false);
        self.give(Literal::at_most(&value, &Lin::constant(high)), false);
        Ok(())
    }

    fn sub_key(key: AtomKey, value: ValueId) -> AtomKey {
        match key {
            AtomKey::Tag(_) => AtomKey::Tag(value),
            _ => AtomKey::Value(value),
        }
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

    /// Step 2 for one atom: the definition of the value it stands for; a
    /// definition by cases only where `cases`.
    fn define(&mut self, atom: AtomId, (copy, key): Key, cases: bool) -> Result<(), StateFailure> {
        let value = match key {
            AtomKey::Value(value) | AtomKey::Tag(value) => value,
            AtomKey::Selector(_) => return Ok(()),
        };
        let this = Lin::atom(atom);
        match self.state.node(value).clone() {
            Node::Cond {
                conditions,
                then,
                otherwise,
            } if cases => {
                let then = self.lin_at(copy, Self::sub_key(key, then))?;
                let otherwise = self.lin_at(copy, Self::sub_key(key, otherwise))?;
                let mut held = vec![vec![Literal::equal(&this, &then)]];
                let mut alternatives = Vec::new();
                for condition in &conditions {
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
                    inputs.push(self.lin_at(copy, Self::sub_key(key, *input))?);
                }
                let selected = self.copy_of(copy, AtomKey::Selector(join));
                self.join_names.entry((selected, join)).or_default().push(atom);
                self.joins.entry((selected, join.0)).or_default().values.push((this, inputs));
            }
            // In a problem over two iterations, every header value but the
            // binder's is the value its root entered the loop with [PAR-2].
            Node::Header { content, path } if copy != 0 => {
                let entered = self
                    .iterations
                    .as_ref()
                    .and_then(|iterations| iterations.entered.get(&content).copied());
                if let Some(entered) = entered {
                    let before = self.state.leaf(entered, path)?;
                    let before = self.lin_at(copy, Self::sub_key(key, before))?;
                    self.give(Literal::equal(&this, &before), true);
                }
            }
            Node::Offset { value: base, by } => {
                if matches!(key, AtomKey::Value(_)) {
                    let base = self.lin_at(copy, AtomKey::Value(base))?;
                    self.give(Literal::equal(&this, &base.plus_constant(&Num::from(i128::from(by)))), true);
                }
            }
            Node::Constant(constant) => {
                if matches!(key, AtomKey::Value(_)) {
                    self.give(Literal::equal(&this, &Lin::constant(Num::from(constant))), true);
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

    /// Each join's one choice [DER-1]: for each input, the selector at that
    /// input, each joined value the one that input passes, and the facts that
    /// input's conditions give; or the join bypassed. It names the values it
    /// defines and those its inputs' facts name. A join some of whose inputs
    /// did not pass an earlier join, taking one of those inputs or itself
    /// bypassed, bypassed that earlier join.
    fn bypasses(&mut self) -> Result<(), StateFailure> {
        for ((copy, join), cases) in std::mem::take(&mut self.joins) {
            let join = IrBlockId(join);
            let arms = self.state.arm_sources(join).len();
            let selector = Lin::atom(self.atom_at(copy, AtomKey::Selector(join))?);
            let mut alternatives = Vec::with_capacity(arms + 1);
            for arm in 0..=arms {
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
            }
        }
        Ok(())
    }
}

