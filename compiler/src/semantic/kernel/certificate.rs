//! C6, certificates [PRF-1, PRF-2]: the steps written after a local
//! invariant, each derived in the entering state by the one derivation
//! [DER-1] without the other steps, then added together to the problem of
//! the certificate's target.
//!
//! [`judge`] takes a target and its steps at the entering point, the steps
//! formed by the relation formation (C5) and their reads named by the state
//! (C2). It returns whether the certificate holds, the first rejection in
//! PRF-1's order, or the target not derived with the steps, which the place
//! that owes the target rejects with its own rule [REL-6, PAR-3]. A
//! separation certificate's pair obligation [PAR-3] is judged through the
//! same entry by the parallel permission's block.
//!
//! - [`recording`] keeps each certificate the active checker meets, as
//!   written, for the compiler's tests.
//! - [`rejection`] holds the payloads PRF-1, PRF-2 and REL-6 carry, and each
//!   condition's repair.

pub(crate) mod recording;
pub(crate) mod rejection;

use super::derive::domain::{Domain, row_domain};
use super::derive::number::Num;
use super::derive::problem::integer_constant;
use super::derive::{Judgment, Outcome as Derived, basis, judge as derive_one, judge_with};
use super::relation::{
    Atom, CompareOp, Exact, Formed, FormationFailure, Linear, Operand, OverI128, RangeClause, Read, Relation,
    Root, Step as ReadStep, Sum, Written, compare,
};
use super::state::facts::Fact;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{IrBlockId, IrInstruction, IrIntegerOperation, IrOperation, IrRootId, IrRootKey};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{CheckedConstantId, CheckedMeasure, CheckedType};
use rejection::{Alternative, Condition, Derivation, Disposition, Lookup, Prf1, Prf2, Rejection};

/// The most steps one certificate holds [PRF-1].
pub(crate) const STEPS: usize = 4096;

/// The target a certificate is written for, at its entering point.
#[derive(Clone, Debug)]
pub(crate) struct Target {
    /// The node that owes the target: a local invariant's statement.
    pub(crate) node: NodePath,
    /// The target as written.
    pub(crate) spelling: String,
    pub(crate) goal: Relation<ValueId>,
}

/// One written step [PRF-1].
#[derive(Clone, Debug)]
pub(crate) struct Step {
    pub(crate) node: NodePath,
    /// The step as written.
    pub(crate) spelling: String,
    pub(crate) premise: Premise,
}

/// What a step states.
#[derive(Clone, Debug)]
pub(crate) enum Premise {
    /// A comparison in parentheses, with the multiplicity written before it.
    Comparison {
        relation: Result<Relation<Read>, FormationFailure>,
        multiplicity: Option<Multiplicity>,
    },
    /// A name applied to values [PRF-2].
    Named(Named),
}

/// A named step and what each lookup found of its name [PRF-2].
#[derive(Clone, Debug)]
pub(crate) struct Named {
    pub(crate) name: String,
    pub(crate) values: Result<Vec<Operand>, FormationFailure>,
    /// The range fact the lexical lookup found: a range requirement of the
    /// function or a range invariant of an enclosing loop header.
    pub(crate) lexical: Option<Formed<Read>>,
    /// The invariant the type of the first value declares under that name,
    /// over its binder as the parameter 0.
    pub(crate) by_type: Option<Formed<Read>>,
}

/// A step's written multiplicity.
#[derive(Clone, Debug)]
pub(crate) enum Multiplicity {
    /// A binding, read where the step is written.
    Binding {
        spelling: String,
        read: Read,
        ty: CheckedType,
        live: bool,
    },
    /// A named const [CONST-2], and the const a read of it reads, where the
    /// active checker names one.
    Const {
        spelling: String,
        value: i128,
        ty: CheckedType,
        constant: Option<CheckedConstantId>,
    },
    /// A named const whose value is no integer.
    NotInteger { spelling: String },
}

impl Multiplicity {
    fn spelling(&self) -> &str {
        match self {
            Self::Binding { spelling, .. } | Self::Const { spelling, .. } | Self::NotInteger { spelling } => spelling,
        }
    }
}

/// What the certificate checker found.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    /// Every step is derived and folded, and the target is derived with
    /// them.
    Holds,
    Rejected(Rejection),
    /// The steps hold and the target is not derived with them: the place
    /// that owes the target rejects [REL-6, PAR-3].
    TargetNotDerived(Judgment),
    /// A form the new checker cannot judge yet: a compiler capability gap,
    /// never a source verdict.
    Unsupported(String),
}

/// A step formed over the values of the entering state.
struct FormedStep {
    /// The relation the step derives: its comparison, or its instance.
    derived: Relation<ValueId>,
    /// The multiplicity's value and spelling, where one is written.
    multiplied: Option<(Factor, String)>,
}

/// A multiplicity's value: a binding's value, or a const's integer.
#[derive(Clone, Debug)]
enum Factor {
    Value(ValueId),
    /// A named const's integer, and the storage root a read of it reads.
    Const(Num, Option<IrRootId>),
}

/// Why a step did not form.
enum Fault {
    Rejected(Box<Rejection>),
    Unsupported(String),
}

impl From<StateFailure> for Fault {
    fn from(failure: StateFailure) -> Self {
        Self::Unsupported(failure.0)
    }
}

/// Judges the certificate `steps` written for `target` at `point`, the
/// entering state [PRF-1].
pub(crate) fn judge(state: &mut State<'_>, point: Point, target: &Target, steps: &[Step]) -> Result<Outcome, StateFailure> {
    // 1. Each step's formation and its multiplicity, in source order; a
    // named step's lookups and count are judged as it forms [PRF-2].
    let mut formed = Vec::with_capacity(steps.len());
    for step in steps {
        match form_step(state, point, step) {
            Ok(step) => formed.push(step),
            Err(Fault::Rejected(rejection)) => return Ok(Outcome::Rejected(*rejection)),
            Err(Fault::Unsupported(why)) => return Ok(Outcome::Unsupported(why)),
        }
    }
    // 2. Redundancy: the basis decides the target with no step [DER-3].
    if !steps.is_empty() && basis(state, point, Some(&target.goal))? {
        return Ok(rejected(Prf1 {
            node: target.node.clone(),
            step: None,
            condition: Condition::Redundant,
            derivation: Some(Derivation {
                goal: target.spelling.clone(),
                disposition: Disposition::Redundant,
                residual: Vec::new(),
            }),
            repair: vec![Alternative::DeleteSteps],
        }));
    }
    // 3. The count of steps, then a repeated step, compared as DER-1 writes
    // each, whatever its multiplicity.
    if steps.len() > STEPS {
        return Ok(rejected(Prf1 {
            node: target.node.clone(),
            step: None,
            condition: Condition::Count { steps: steps.len() },
            derivation: None,
            repair: vec![Alternative::SplitTarget],
        }));
    }
    for (later, step) in formed.iter().enumerate() {
        if let Some(earlier) = formed[..later].iter().position(|other| other.derived == step.derived) {
            return Ok(rejected(Prf1 {
                node: steps[later].node.clone(),
                step: Some(steps[later].spelling.clone()),
                condition: Condition::Repeated {
                    earlier: steps[earlier].spelling.clone(),
                },
                derivation: None,
                repair: vec![Alternative::DeleteStep {
                    step: steps[later].spelling.clone(),
                }],
            }));
        }
    }
    // 4. Each step derived in the entering state, then its products folded,
    // in source order.
    let mut added = Vec::with_capacity(formed.len());
    for (step, written) in formed.iter().zip(steps) {
        let judgment = derive_one(state, point, &step.derived)?;
        if judgment.outcome != Derived::Proved {
            return Ok(rejected(step_not_derived(written, &judgment)));
        }
        let relation = match &step.multiplied {
            None => step.derived.clone(),
            Some((factor, multiplicity)) => match fold(state, point, &step.derived, factor)? {
                Folded::Relation(relation) => relation,
                Folded::Unfolded { term } => {
                    return Ok(rejected(Prf1 {
                        node: written.node.clone(),
                        step: Some(written.spelling.clone()),
                        condition: Condition::Fold { term },
                        derivation: None,
                        repair: vec![Alternative::BindProduct {
                            multiplicity: multiplicity.clone(),
                            term,
                            step: written.spelling.clone(),
                        }],
                    }));
                }
                Folded::Unsupported(why) => return Ok(Outcome::Unsupported(why)),
            },
        };
        added.push(Fact::Relation(relation));
    }
    // 5. The target, with every step's relation added to its problem.
    let judgment = judge_with(state, point, &added, &target.goal)?;
    Ok(if judgment.outcome == Derived::Proved {
        Outcome::Holds
    } else {
        Outcome::TargetNotDerived(judgment)
    })
}

fn rejected(payload: Prf1) -> Outcome {
    Outcome::Rejected(Rejection::Prf1(payload))
}

/// The rejection of a step the derivation does not derive in the entering
/// state: a refuted step is replaced or deleted, never proved; an unproved
/// one is established first; one over a ceiling is made smaller [DIAG-1].
fn step_not_derived(step: &Step, judgment: &Judgment) -> Prf1 {
    let (disposition, repair) = match &judgment.outcome {
        Derived::Refuted => (
            Disposition::Refuted,
            Alternative::ReplaceOrDeleteStep {
                step: step.spelling.clone(),
            },
        ),
        Derived::OverCeiling(ceiling) => (
            Disposition::OverCeiling(*ceiling),
            Alternative::SplitStepProblem {
                step: step.spelling.clone(),
            },
        ),
        Derived::Open { .. } | Derived::Proved => (
            Disposition::Unproved,
            Alternative::ProveStepFirst {
                step: step.spelling.clone(),
            },
        ),
    };
    Prf1 {
        node: step.node.clone(),
        step: Some(step.spelling.clone()),
        condition: Condition::Derivation,
        derivation: Some(Derivation {
            goal: step.spelling.clone(),
            disposition,
            residual: if judgment.residual.is_empty() {
                Vec::new()
            } else {
                vec![step.spelling.clone()]
            },
        }),
        repair: vec![repair],
    }
}

/// Forms one step over the values of the entering state.
fn form_step(state: &mut State<'_>, point: Point, step: &Step) -> Result<FormedStep, Fault> {
    match &step.premise {
        Premise::Comparison { relation, multiplicity } => {
            let relation = formation(step, relation.as_ref())?;
            let derived = named_values(state, point, relation)?;
            let multiplied = match multiplicity {
                None => None,
                Some(multiplicity) => Some((factor(state, point, step, relation, multiplicity)?, multiplicity.spelling().to_owned())),
            };
            Ok(FormedStep { derived, multiplied })
        }
        Premise::Named(named) => {
            let instance = instance(step, named)?;
            Ok(FormedStep {
                derived: named_values(state, point, &instance)?,
                multiplied: None,
            })
        }
    }
}

/// A formation's outcome as a step's: a refused form rejects at its node,
/// and any other failure is the compiler's.
fn formation<'r, T>(step: &Step, formed: Result<&'r T, &FormationFailure>) -> Result<&'r T, Fault> {
    match formed {
        Ok(formed) => Ok(formed),
        Err(FormationFailure::Refused { node, .. }) => Err(Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
            node: node.clone(),
            step: Some(step.spelling.clone()),
            condition: Condition::Formation,
            derivation: None,
            repair: vec![
                Alternative::UseLiveSpelling {
                    step: step.spelling.clone(),
                },
                Alternative::DeleteStep {
                    step: step.spelling.clone(),
                },
            ],
        })))),
        Err(other) => Err(Fault::Unsupported(format!("the step {} does not form: {other:?}", step.spelling))),
    }
}

/// `relation` over the values its reads name at `point`; a read the state
/// names no value for is the compiler's gap.
fn named_values(state: &mut State<'_>, point: Point, relation: &Relation<Read>) -> Result<Relation<ValueId>, Fault> {
    over_values(relation, &mut |read| state.value_of(point, read))?
        .ok_or_else(|| Fault::Unsupported("the state names no value for a read of a step".to_owned()))
}

/// The value a multiplied step's multiplicity names: a live binding or a
/// named const of an unsigned integer type, before a comparison other than
/// `!=` [PRF-1].
fn factor(
    state: &mut State<'_>,
    point: Point,
    step: &Step,
    relation: &Relation<Read>,
    multiplicity: &Multiplicity,
) -> Result<Factor, Fault> {
    let refuse = |reason: &'static str| {
        Fault::Rejected(Box::new(Rejection::Prf1(Prf1 {
            node: step.node.clone(),
            step: Some(step.spelling.clone()),
            condition: Condition::Multiplicity { reason },
            derivation: None,
            repair: vec![Alternative::BindUnsigned {
                multiplicity: multiplicity.spelling().to_owned(),
            }],
        })))
    };
    let comparison = match relation {
        Relation::True | Relation::False => true,
        Relation::Atom(Atom::Compare(atom)) => atom.op() != CompareOp::Ne,
        _ => false,
    };
    if !comparison {
        return Err(refuse("a multiplied step's comparison is not one of `<`, `<=`, `==`, `>=` and `>`"));
    }
    match multiplicity {
        Multiplicity::Binding { read, ty, live, .. } => {
            if !*live {
                return Err(refuse("the multiplicity names no live binding"));
            }
            if !unsigned(*ty) {
                return Err(refuse("the multiplicity's type is not an unsigned integer type"));
            }
            match state.value_of(point, read)? {
                Some(value) => Ok(Factor::Value(value)),
                None => Err(Fault::Unsupported("the state names no value for a multiplicity".to_owned())),
            }
        }
        Multiplicity::Const { value, ty, constant, .. } => {
            if !unsigned(*ty) {
                return Err(refuse("the multiplicity's type is not an unsigned integer type"));
            }
            let root = (*constant).and_then(|constant| state.root_of(IrRootKey::Storage(CheckedPlaceRoot::Constant(constant))));
            Ok(Factor::Const(Num::from(*value), root))
        }
        Multiplicity::NotInteger { .. } => Err(refuse("the multiplicity names a const of no integer type")),
    }
}

const fn unsigned(ty: CheckedType) -> bool {
    matches!(ty, CheckedType::Integer(ty) if !ty.signed())
}

/// What a multiplied step's fold gives.
enum Folded {
    /// n * e <= 0, or n * e == 0, each product the result of an
    /// application of the exact multiplication.
    Relation(Relation<ValueId>),
    /// The product with the term numbered `term` (from 1) of e folds to no
    /// application.
    Unfolded { term: usize },
    Unsupported(String),
}

/// Folds n * e for a step whose comparison over values is `derived`
/// [PRF-1]: each product of n with a value w of e is the result of an exact
/// multiplication of n and w, in either order, applied on every path to the
/// step [STATE-3] where its domain is derived [OP-17].
fn fold(state: &mut State<'_>, point: Point, derived: &Relation<ValueId>, factor: &Factor) -> Result<Folded, StateFailure> {
    let atom = match derived {
        // A comparison of constants: n * e is a constant of e's sign.
        Relation::True | Relation::False => return Ok(Folded::Relation(derived.clone())),
        Relation::Atom(Atom::Compare(atom)) => atom,
        _ => return Ok(Folded::Unsupported("a multiplied step is not one comparison".to_owned())),
    };
    let mut sum = Sum::<ValueId>::constant(Exact::default());
    match factor {
        Factor::Value(value) => sum.add_term(*value, &Exact::from(atom.constant())),
        Factor::Const(value, _) => sum.add_scaled(&Sum::constant(Exact::from(atom.constant())), &value.exact()),
    }
    for (term, (value, coefficient)) in atom.terms().iter().enumerate() {
        match product(state, point, factor, *value)? {
            Some(result) => sum.add_term(result, &Exact::from(*coefficient)),
            None => return Ok(Folded::Unfolded { term: term + 1 }),
        }
    }
    let written = match atom.op() {
        CompareOp::Eq => Written::Equal,
        CompareOp::Le => Written::LessEqual,
        CompareOp::Ne => return Ok(Folded::Unsupported("a multiplied step's comparison is `!=`".to_owned())),
    };
    Ok(match compare(&sum, written, &Sum::constant(Exact::default())) {
        Ok(relation) => Folded::Relation(relation),
        Err(OverI128) => Folded::Unsupported("a folded step leaves i128".to_owned()),
    })
}

/// The result of an exact multiplication of the multiplicity and `value`
/// applied on every path to `point` with its domain derived, where there is
/// one.
fn product(state: &mut State<'_>, point: Point, factor: &Factor, value: ValueId) -> Result<Option<ValueId>, StateFailure> {
    let form = state.form();
    let mut applied = Vec::new();
    for (block, body) in form.blocks.iter().enumerate() {
        let block = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        if !state.reachable(block) {
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Define {
                result,
                operation:
                    operation @ IrOperation::Integer {
                        operation: IrIntegerOperation::MultiplyExact,
                        arguments,
                        ..
                    },
                ..
            } = instruction
            else {
                continue;
            };
            let [left, right] = arguments.as_slice() else {
                continue;
            };
            let operands = [state.class(*left)?, state.class(*right)?];
            let at = Point { block, index };
            // A named const is one with its integer, and with a read of its
            // own storage, which holds that integer at every point [CONST-2].
            let read = match factor {
                Factor::Const(_, Some(root)) => state.value_at(at, *root, &[])?,
                _ => None,
            };
            let matches = |state: &State<'_>, operand: ValueId| match factor {
                Factor::Value(factor) => operand == *factor,
                Factor::Const(factor, _) => {
                    read == Some(operand) || integer_constant(state, operand).as_ref() == Some(factor)
                }
            };
            let one_with = (operands[1] == value && matches(&*state, operands[0]))
                || (operands[0] == value && matches(&*state, operands[1]));
            if !one_with {
                continue;
            }
            if row_domain(state, at, operation, &operands)? == Domain::Derived {
                applied.push((at, state.class(*result)?));
            }
        }
    }
    let Some((_, result)) = applied.first().copied() else {
        return Ok(None);
    };
    // Equal rows on equal operand values are one value [STATE-3]; a second
    // result would be a defect of the state.
    if applied.iter().any(|(_, other)| *other != result) {
        return Err(StateFailure("two applications of one row on one operand pair name two values".to_owned()));
    }
    let points = applied.iter().map(|(at, _)| *at).collect::<Vec<_>>();
    Ok(covers(state, &points, point).then_some(result))
}

/// Whether every path from the function's entry to `point` passes one of
/// `applications` before it.
fn covers(state: &State<'_>, applications: &[Point], point: Point) -> bool {
    let first = |block: IrBlockId| {
        applications
            .iter()
            .filter(|at| at.block == block)
            .map(|at| at.index)
            .min()
    };
    let mut seen = std::collections::HashSet::new();
    let mut pending = vec![IrBlockId(0)];
    while let Some(block) = pending.pop() {
        if !seen.insert(block) {
            continue;
        }
        let applied = first(block);
        if block == point.block && applied.is_none_or(|index| index >= point.index) {
            return false;
        }
        if applied.is_some() {
            continue;
        }
        pending.extend(state.successors(block));
    }
    true
}

/// A named step's instance [PRF-2]: its name found by exactly one lookup,
/// at as many values as the instance takes.
fn instance(step: &Step, named: &Named) -> Result<Relation<Read>, Fault> {
    let mut found_by = Vec::new();
    if named.lexical.is_some() {
        found_by.push(Lookup::Lexical);
    }
    if named.by_type.is_some() {
        found_by.push(Lookup::Type);
    }
    let lookup = |takes: Option<usize>, found_by: Vec<Lookup>, repair: Alternative| {
        Fault::Rejected(Box::new(Rejection::Prf2(Prf2 {
            node: step.node.clone(),
            name: named.name.clone(),
            found_by,
            takes,
            repair: vec![repair],
        })))
    };
    let (found, by_type) = match (&named.lexical, &named.by_type) {
        (Some(found), None) => (found, false),
        (None, Some(found)) => (found, true),
        (None, None) => {
            return Err(lookup(
                None,
                found_by,
                Alternative::NameFound {
                    name: named.name.clone(),
                },
            ));
        }
        (Some(_), Some(_)) => {
            return Err(lookup(
                None,
                found_by,
                Alternative::NameOneFact {
                    name: named.name.clone(),
                },
            ));
        }
    };
    let bound = match found {
        Formed::Plain(_) => 0,
        Formed::Forall(clause) => clause.binders.len(),
    };
    let takes = bound + usize::from(by_type);
    let values = formation(step, named.values.as_ref())?;
    if values.len() != takes {
        return Err(lookup(
            Some(takes),
            found_by,
            Alternative::WriteValues {
                name: named.name.clone(),
                takes,
            },
        ));
    }
    let (first, rest) = if by_type {
        match values.split_first() {
            Some((Operand::Place(read, _), rest)) => (Some(read.clone()), rest),
            // The first value of a type invariant's instance is the value
            // whose type declares it: a place, never an integer sum.
            _ => {
                return Err(lookup(
                    Some(takes),
                    found_by,
                    Alternative::NameFound {
                        name: named.name.clone(),
                    },
                ));
            }
        }
    } else {
        (None, values.as_slice())
    };
    let substitution = Substitution {
        first,
        bound: rest
            .iter()
            .map(|value| match value {
                Operand::Integer(linear, _) => linear.clone(),
                Operand::Place(read, _) => Linear {
                    terms: vec![(read.clone(), 1)],
                    constant: 0,
                },
            })
            .collect(),
    };
    let instance = match found {
        Formed::Plain(relation) => substitution.relation(relation),
        Formed::Forall(clause) => substitution.clause(clause),
    };
    instance.map_err(|OverI128| Fault::Unsupported(format!("the instance of {} leaves i128", named.name)))
}

/// The written values a named step puts for a fact's binder and bound
/// variables.
struct Substitution {
    /// The value whose type declares the invariant, for its binder.
    first: Option<Read>,
    /// The value of each bound variable, in order.
    bound: Vec<Linear<Read>>,
}

impl Substitution {
    fn read(&self, read: &Read) -> Result<Linear<Read>, OverI128> {
        let mut steps = Vec::with_capacity(read.steps.len());
        for step in &read.steps {
            steps.push(match step {
                ReadStep::Index(offset) => ReadStep::Index(self.linear(offset)?),
                other => other.clone(),
            });
        }
        let single = |read: Read| Linear {
            terms: vec![(read, 1)],
            constant: 0,
        };
        Ok(match (&read.root, &self.first) {
            (Root::Bound(position), _) if steps.is_empty() => self
                .bound
                .get(*position as usize)
                .cloned()
                .unwrap_or_else(|| Linear::constant(0)),
            (Root::Parameter(0), Some(first)) => {
                let mut whole = first.steps.clone();
                whole.extend(steps);
                single(Read {
                    root: first.root.clone(),
                    steps: whole,
                    version: first.version,
                    domain: read.domain,
                })
            }
            _ => single(Read { steps, ..read.clone() }),
        })
    }

    fn linear(&self, linear: &Linear<Read>) -> Result<Linear<Read>, OverI128> {
        let mut sum = Sum::constant(Exact::from(linear.constant));
        for (read, coefficient) in &linear.terms {
            sum.add_scaled(&self.read(read)?.sum(), &Exact::from(*coefficient));
        }
        sum.linear()
    }

    fn relation(&self, relation: &Relation<Read>) -> Result<Relation<Read>, OverI128> {
        let mut failed = false;
        let substituted = relation.map_keys(&mut |read| {
            self.read(read).unwrap_or_else(|_| {
                failed = true;
                Linear::constant(0)
            })
        })?;
        if failed { Err(OverI128) } else { Ok(substituted) }
    }

    /// The instance of a range fact at the written values: each conclusion
    /// where the ranges and guards hold at them and every read it depends on
    /// is defined [PRF-2, REL-4].
    fn clause(&self, clause: &RangeClause<Read>) -> Result<Relation<Read>, OverI128> {
        let mut premises = Vec::new();
        for (position, (lower, upper)) in clause.binders.iter().enumerate() {
            let value = self.bound.get(position).cloned().unwrap_or_else(|| Linear::constant(0));
            let (value, lower, upper) = (value.sum(), self.linear(lower)?.sum(), self.linear(upper)?.sum());
            premises.push(compare(&lower, Written::LessEqual, &value)?);
            premises.push(compare(&value, Written::Less, &upper)?);
        }
        for guard in &clause.guards {
            premises.push(self.relation(guard)?);
        }
        let mut conclusions = Vec::with_capacity(clause.conclusions.len());
        for conclusion in &clause.conclusions {
            let conclusion = self.relation(conclusion)?;
            let mut alternatives = premises
                .iter()
                .chain(&defined(&conclusion)?)
                .map(|premise| Relation::Not(Box::new(premise.clone())))
                .collect::<Vec<_>>();
            alternatives.push(conclusion);
            conclusions.push(Relation::Or(alternatives));
        }
        Ok(match conclusions.len() {
            1 => conclusions.pop().unwrap_or(Relation::True),
            _ => Relation::And(conclusions),
        })
    }
}

/// Where the reads of `relation` that hold only where defined are defined:
/// each element subscript within its run's length [REL-4].
fn defined(relation: &Relation<Read>) -> Result<Vec<Relation<Read>>, OverI128> {
    let mut reads = Vec::new();
    collect_reads(relation, &mut reads);
    let mut premises = Vec::new();
    for read in reads {
        if read.domain != super::relation::DomainSide::HoldsWhereDefined {
            continue;
        }
        for (position, step) in read.steps.iter().enumerate() {
            let ReadStep::Index(offset) = step else {
                continue;
            };
            let mut length = Read {
                steps: read.steps[..position].to_vec(),
                ..read.clone()
            };
            length.steps.push(ReadStep::Measure(CheckedMeasure::Length));
            let offset = offset.sum();
            premises.push(compare(&offset, Written::GreaterEqual, &Sum::constant(Exact::default()))?);
            premises.push(compare(&offset, Written::Less, &Sum::term(length))?);
        }
    }
    premises.dedup();
    Ok(premises)
}

fn collect_reads(relation: &Relation<Read>, out: &mut Vec<Read>) {
    match relation {
        Relation::True | Relation::False => {}
        Relation::Not(inner) => collect_reads(inner, out),
        Relation::And(parts) | Relation::Or(parts) => {
            for part in parts {
                collect_reads(part, out);
            }
        }
        Relation::Atom(Atom::Compare(atom)) => {
            for (read, _) in atom.terms() {
                if !out.contains(read) {
                    out.push(read.clone());
                }
            }
        }
        Relation::Atom(Atom::Domain(atom)) => {
            for operand in &atom.operands {
                for (read, _) in &operand.terms {
                    if !out.contains(read) {
                        out.push(read.clone());
                    }
                }
            }
        }
    }
}

/// A relation over the values `value` names for its reads; `None` where a
/// read names none or a coefficient leaves i128.
pub(crate) fn over_values(
    relation: &Relation<Read>,
    value: &mut dyn FnMut(&Read) -> Result<Option<ValueId>, StateFailure>,
) -> Result<Option<Relation<ValueId>>, StateFailure> {
    let mut missing = None;
    let mapped = relation.map_keys(&mut |read| match value(read) {
        Ok(Some(value)) => Linear {
            terms: vec![(value, 1)],
            constant: 0,
        },
        Ok(None) => {
            missing.get_or_insert(Ok(()));
            Linear::<ValueId>::constant(0)
        }
        Err(failure) => {
            missing = Some(Err(failure));
            Linear::<ValueId>::constant(0)
        }
    });
    match (missing, mapped) {
        (Some(Err(failure)), _) => Err(failure),
        (Some(Ok(())), _) | (None, Err(_)) => Ok(None),
        (None, Ok(goal)) => Ok(Some(goal)),
    }
}
