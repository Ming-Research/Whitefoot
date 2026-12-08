//! Contracts as fact sources and as goals [REL-3, REL-6, CALL-6]: a
//! function's requirements hold from its entry; a callee's requirements are
//! the goals its call owes, its postconditions facts after the call; a
//! function's postconditions are the goals each of its exits owes.
//!
//! A relation is formed once, over reads, by the relation formation of its
//! contract; an instance reads each of its reads through a binder: in the
//! function's own body, or at a call, where a parameter's entry reads name
//! the argument's values before the call, its exit reads the new versions
//! the call writes, and the result binder the call's result.

use std::collections::HashMap;

use super::obligations::{DraftKind, Formed, RecordKind};
use super::operations::{relation, sum};
use super::{Claim, Goal, Unsupported, Walk};
use crate::NodePath;
use crate::ir::IrAnalysisCall;
use crate::ir::IrValueId;
use crate::semantic::kernel::relation::{
    Formed as FormedRelation, Linear, Read, Relation, Root, Step as ReadStep, Version, Written,
};
use crate::semantic::kernel::state::facts::{Fact, Selected, relation_keys};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{Point, ReadBase, State, StateFailure};
use crate::semantic::model::{CheckedMeasure, FunctionId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::postcondition::PayloadRoute;

use super::derivation::Derivation;

/// One relation of a function's contract, as its formation formed it.
#[derive(Clone, Debug)]
pub(crate) struct Contract {
    /// The node it is formed from: a requirement's expression or range
    /// clause, or a postcondition's block.
    pub(crate) node: NodePath,
    pub(crate) route: Option<PayloadRoute>,
    /// The result ordinal the route restricts.
    pub(crate) ordinal: u32,
    /// Whether the function writes an ordered result list [CALL-4].
    pub(crate) result_list: bool,
    /// The clause as written.
    pub(crate) spelling: String,
    /// The relation, or why it was not formed.
    pub(crate) formed: Result<FormedRelation<Read>, String>,
}

/// Which clause of a contract a relation is formed from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseKind {
    Requires,
    Ensures,
}

/// Every function's formed requirements and postconditions, each in source
/// order: one table per checked unit, which the relation formation fills as
/// it forms each clause, before any body's sources read it.
#[derive(Clone, Debug, Default)]
pub(crate) struct ContractTable {
    requires: HashMap<FunctionId, Vec<Contract>>,
    ensures: HashMap<FunctionId, Vec<Contract>>,
}

impl ContractTable {
    /// Adds the relation the formation formed for one clause of
    /// `function`'s contract, unless the clause has one already: the first
    /// formation of a clause is kept, each function's in source order.
    pub(crate) fn add(&mut self, function: FunctionId, clause: ClauseKind, contract: Contract) {
        let contracts = match clause {
            ClauseKind::Requires => self.requires.entry(function).or_default(),
            ClauseKind::Ensures => self.ensures.entry(function).or_default(),
        };
        if contracts.iter().any(|kept| kept.node == contract.node) {
            return;
        }
        let at = contracts.partition_point(|kept| kept.node.components() <= contract.node.components());
        contracts.insert(at, contract);
    }

    /// The requirements of `function`, in source order.
    pub(crate) fn requirements(&self, function: FunctionId) -> &[Contract] {
        self.requires.get(&function).map_or(&[], Vec::as_slice)
    }

    /// The postconditions of `function`, in source order.
    pub(crate) fn postconditions(&self, function: FunctionId) -> &[Contract] {
        self.ensures.get(&function).map_or(&[], Vec::as_slice)
    }

    /// The requirement of `function` its `requires` clause `clause` writes.
    pub(crate) fn requirement(&self, function: FunctionId, clause: &NodePath) -> Option<&Contract> {
        self.requirements(function)
            .iter()
            .find(|contract| contract.node.components().starts_with(clause.components()))
    }

    /// The postcondition of `function` whose block is `block`.
    pub(crate) fn postcondition(&self, function: FunctionId, block: &NodePath) -> Option<&Contract> {
        self.postconditions(function)
            .iter()
            .find(|contract| contract.node == *block)
    }
}

/// What a contract's result reads name: the value a function returns or a
/// call gives, a result list's result at each ordinal [CALL-4], and a routed
/// clause's variant field of the result at its ordinal [FN-9].
#[derive(Clone, Copy)]
pub(crate) struct Results {
    pub(crate) value: ValueId,
    pub(crate) list: bool,
    pub(crate) route: Option<(u32, PayloadRoute)>,
}

impl Results {
    /// The results `contract` reads, of `value`.
    pub(crate) fn of(contract: &Contract, value: ValueId) -> Self {
        Self {
            value,
            list: contract.result_list,
            route: contract.route.map(|route| (contract.ordinal, route)),
        }
    }

    /// The result at `ordinal`, before any route; none past a single
    /// result.
    pub(crate) fn result(&self, state: &mut State<'_>, ordinal: u32) -> Result<Option<ValueId>, StateFailure> {
        if self.list {
            return state.sub(self.value, vec![Step::Field(ordinal)]).map(Some);
        }
        Ok((ordinal == 0).then_some(self.value))
    }

    /// What a result read at `ordinal` names: the result there, and its
    /// routed field where the route restricts that ordinal.
    fn datum(&self, state: &mut State<'_>, ordinal: u32) -> Result<Option<ValueId>, StateFailure> {
        let Some(result) = self.result(state, ordinal)? else {
            return Ok(None);
        };
        match self.route {
            Some((routed, route)) if routed == ordinal => state
                .sub(
                    result,
                    vec![Step::Payload {
                        variant: route.tag,
                        field: route.field,
                    }],
                )
                .map(Some),
            _ => Ok(Some(result)),
        }
    }
}

/// Where a contract's reads are read.
#[derive(Clone, Copy)]
pub(crate) enum Binder<'a> {
    /// In the function's own body at `at`: entry reads at entry, other reads
    /// at `at`, and result reads of `results`.
    Body { at: Point, results: Option<Results> },
    /// At a call: a parameter's entry reads before the call, its exit reads
    /// after it, and result reads of `results` [CALL-6].
    Call {
        call: &'a IrAnalysisCall,
        before: Point,
        after: Point,
        results: Option<Results>,
    },
}

impl Binder<'_> {
    const fn results(&self) -> Option<Results> {
        match self {
            Self::Body { results, .. } | Self::Call { results, .. } => *results,
        }
    }

    /// The value `read` names under the binder.
    pub(crate) fn resolve(&self, state: &mut State<'_>, read: &Read) -> Result<Option<ValueId>, StateFailure> {
        match (&read.root, self) {
            (Root::Parameter(_), Self::Body { at, .. }) => state.value_of(*at, read),
            (Root::Parameter(position), Self::Call { call, before, after, .. }) => {
                let Some(subscripts) = self.subscripts(state, read)? else {
                    return Ok(None);
                };
                let position = *position as usize;
                let Some(argument) = call.arguments.get(position) else {
                    return Ok(None);
                };
                if argument.reference.is_some() {
                    let Some((root, path)) = state.window(call, position)? else {
                        return Ok(None);
                    };
                    let steps = match read.steps.first() {
                        Some(ReadStep::Referent) => &read.steps[1..],
                        _ => read.steps.as_slice(),
                    };
                    let at = if read.version == Version::Exit { *after } else { *before };
                    state.read_from(
                        ReadBase::Root {
                            root,
                            path,
                            entry: false,
                            at,
                        },
                        steps,
                        &subscripts,
                    )
                } else {
                    let value = state.class(argument.value)?;
                    state.read_from(ReadBase::Value(value), &read.steps, &subscripts)
                }
            }
            (Root::Result(ordinal), _) => {
                let Some(results) = self.results() else {
                    return Ok(None);
                };
                let (Some(datum), Some(subscripts)) = (results.datum(state, *ordinal)?, self.subscripts(state, read)?)
                else {
                    return Ok(None);
                };
                state.read_from(ReadBase::Value(datum), &read.steps, &subscripts)
            }
            (Root::Apply(application), _) => {
                let mut operands = Vec::with_capacity(application.operands.len());
                for operand in &application.operands {
                    let Some(value) = self.linear(state, operand)? else {
                        return Ok(None);
                    };
                    operands.push(value);
                }
                let Some(applied) = super::operations::application(state, &application.row, operands)? else {
                    return Ok(None);
                };
                let Some(subscripts) = self.subscripts(state, read)? else {
                    return Ok(None);
                };
                state.read_from(ReadBase::Value(applied), &read.steps, &subscripts)
            }
            _ => Ok(None),
        }
    }

    /// The value of each subscript of `read`, in order.
    fn subscripts(&self, state: &mut State<'_>, read: &Read) -> Result<Option<Vec<ValueId>>, StateFailure> {
        let mut subscripts = Vec::new();
        for step in &read.steps {
            if let ReadStep::Index(offset) = step {
                let Some(value) = self.linear(state, offset)? else {
                    return Ok(None);
                };
                subscripts.push(value);
            }
        }
        Ok(Some(subscripts))
    }

    /// The value of an affine sum of reads.
    fn linear(&self, state: &mut State<'_>, linear: &Linear<Read>) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(linear.terms.len());
        for (read, coefficient) in &linear.terms {
            let Some(value) = self.resolve(state, read)? else {
                return Ok(None);
            };
            terms.push((value, *coefficient));
        }
        if terms.is_empty() {
            return Ok(None);
        }
        state.affine(&terms, linear.constant)
    }

    /// The relation over the values its reads name under the binder.
    pub(crate) fn instance(
        &self,
        state: &mut State<'_>,
        relation: &Relation<Read>,
    ) -> Result<Result<Relation<ValueId>, Unsupported>, StateFailure> {
        let mut keys = Vec::new();
        relation_keys(relation, &mut keys);
        let mut values: HashMap<Read, ValueId> = HashMap::new();
        for key in keys {
            if values.contains_key(&key) {
                continue;
            }
            match self.resolve(state, &key)? {
                Some(value) => {
                    values.insert(key, value);
                }
                None => return Ok(Err(Unsupported::NoValue(format!("{key:?}")))),
            }
        }
        Ok(relation
            .map_keys(&mut |read| Linear {
                terms: vec![(values[read], 1)],
                constant: 0,
            })
            .map_err(|_| Unsupported::OverI128))
    }
}

/// [REL-3] the function's requirement `ordinal` holds from its entry.
pub(crate) fn entry_requirement(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    ordinal: u32,
) -> Result<(), StateFailure> {
    let function = walk.context.function;
    let Some(requirement) = function.requirements.get(ordinal as usize) else {
        return Err(StateFailure(format!("requirement {ordinal} is not the function's")));
    };
    if requirement.subject.is_some() {
        // A type invariant's requirement: the invariants' block forms it.
        return Ok(());
    }
    let Some(contract) = walk.context.contracts.requirement(function.id, &requirement.clause) else {
        walk.sources.unformed.push(Unsupported::NoContract);
        return Ok(());
    };
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    match &contract.formed {
        Err(why) => walk.sources.unformed.push(Unsupported::Unformed(why.clone())),
        Ok(FormedRelation::Plain(relation)) => {
            match (Binder::Body {
                at: point,
                results: None,
            })
            .instance(state, relation)?
            {
                Ok(relation) => state.add(after, Fact::Relation(relation)),
                Err(unsupported) => walk.sources.unformed.push(unsupported),
            }
        }
        Ok(FormedRelation::Forall(clause)) => state.add(
            after,
            Fact::Clause {
                clause: clause.clone(),
                at: point,
                roots: Vec::new(),
            },
        ),
    }
    Ok(())
}

/// The first call after `point` whose arguments are all defined before it.
fn next_call<'f>(state: &State<'f>, point: Point) -> Option<(usize, IrValueId, &'f IrAnalysisCall)> {
    let form = state.form();
    let ir = form.blocks.get(point.block.index())?;
    ir.instructions
        .iter()
        .enumerate()
        .skip(point.index + 1)
        .find_map(|(index, instruction)| match instruction {
            crate::ir::IrInstruction::Analysis(crate::ir::IrAnalysisInstruction::Call { result, call })
                if call
                    .arguments
                    .iter()
                    .all(|argument| state.defined_before(argument.value, point)) =>
            {
                Some((index, *result, call.as_ref()))
            }
            _ => None,
        })
}

/// [REL-3] the goal of a call's requirement record: the callee's
/// requirement over the arguments' values before the call.
pub(crate) fn requirement_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let ObligationSubject::CallRequirement {
        callee,
        requires_clause,
        ..
    } = &record.subject
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some((index, _, call)) = next_call(state, point) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some(contract) = walk.context.contracts.requirement(*callee, requires_clause) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let binder = Binder::Call {
        call,
        before: point,
        after: Point {
            block: point.block,
            index: index + 1,
        },
        results: None,
    };
    let formed = call_requirement(state, &binder, contract, Some(record.site.clone()))?;
    Ok(formed.map(|formed| Formed {
        guarded: Some((point.block.index(), index)),
        ..formed
    }))
}

/// The goal one requirement of a callee poses at a call, with the
/// draft-only goals its reads owe.
fn call_requirement(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    contract: &Contract,
    site: Option<NodePath>,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let relation = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Forall(_)) => return Ok(Err(Unsupported::ClauseAtCall)),
        Ok(FormedRelation::Plain(relation)) => relation,
    };
    let goal = match binder.instance(state, relation)? {
        Ok(goal) => goal,
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    let drafts = requirement_reads(state, binder, relation, site.as_ref())?
        .into_iter()
        .map(|formed| (DraftKind::RequirementReads, formed))
        .collect();
    Ok(Ok(Formed {
        kind: RecordKind::CallRequirement,
        goal: Goal::relation(goal),
        guarded: None,
        site,
        clause: Some(contract.spelling.clone()),
        drafts,
    }))
}

/// [REL-4] each subscript of a requirement's reads lies below the length of
/// what it subscripts, where the call owes the requirement.
fn requirement_reads(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    relation: &Relation<Read>,
    site: Option<&NodePath>,
) -> Result<Vec<Formed>, StateFailure> {
    let mut keys = Vec::new();
    relation_keys(relation, &mut keys);
    let mut goals = Vec::new();
    for key in keys {
        for (position, step) in key.steps.iter().enumerate() {
            let ReadStep::Index(offset) = step else {
                continue;
            };
            let prefix = Read {
                steps: key.steps[..position].to_vec(),
                ..key.clone()
            };
            let Some(base) = binder.resolve(state, &prefix)? else {
                continue;
            };
            let measurable = state.type_of(base).and_then(|ty| ty.measured()).is_some_and(|measured| {
                CheckedMeasure::Length.cell(measured) != crate::semantic::model::MeasureCell::Absent
            });
            if !measurable {
                continue;
            }
            let mut measured = prefix;
            measured.steps.push(ReadStep::Measure(CheckedMeasure::Length));
            let (Some(length), Some(offset)) = (binder.resolve(state, &measured)?, binder.linear(state, offset)?) else {
                continue;
            };
            let Some(goal) = relation_of(offset, Written::Less, length) else {
                continue;
            };
            goals.push(Formed {
                kind: RecordKind::Bounds,
                goal: Goal::relation(goal),
                guarded: None,
                site: site.cloned(),
                clause: None,
                drafts: Vec::new(),
            });
        }
    }
    Ok(goals)
}

fn relation_of(left: ValueId, written: Written, right: ValueId) -> Option<Relation<ValueId>> {
    relation(&sum(&[(left, 1)], 0), written, &sum(&[(right, 1)], 0))
}

/// [CALL-6] after a call, the callee's postconditions hold of the
/// arguments' values and the call's result, a routed one where the result
/// holds its variant; a call with no requirement record of a callee that
/// has requirements owes them as goals the walk lists as unrecorded.
pub(crate) fn call(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
    result: IrValueId,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    if call.formal_effects.is_some() {
        // A function-kind formal's contract is the formal's, which the
        // contract table does not hold.
        walk.sources.unformed.push(Unsupported::FormalContract);
        return Ok(());
    }
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    let contracts = walk.context.contracts;
    let binder_at = |results| Binder::Call {
        call,
        before: point,
        after,
        results,
    };
    if walk.guarded(point, RecordKind::CallRequirement).is_empty() {
        for contract in contracts.requirements(call.callee) {
            if let Ok(formed) = call_requirement(state, &binder_at(None), contract, None)? {
                walk.draft(state, derivation, point, DraftKind::CallRequirement, formed, None)?;
            }
        }
    }
    let value = state.class(result)?;
    let mut facts = Vec::new();
    for contract in contracts.postconditions(call.callee) {
        let relation = match &contract.formed {
            Err(why) => {
                walk.sources.unformed.push(Unsupported::Unformed(why.clone()));
                continue;
            }
            Ok(FormedRelation::Forall(_)) => {
                walk.sources.unformed.push(Unsupported::ClauseAtCall);
                continue;
            }
            Ok(FormedRelation::Plain(relation)) => relation,
        };
        let results = Results::of(contract, value);
        let instance = match binder_at(Some(results)).instance(state, relation)? {
            Ok(instance) => instance,
            Err(unsupported) => {
                walk.sources.unformed.push(unsupported);
                continue;
            }
        };
        facts.push(match contract.route {
            Some(route) => {
                let Some(routed) = results.result(state, contract.ordinal)? else {
                    walk.sources.unformed.push(Unsupported::NoContract);
                    continue;
                };
                Fact::When {
                    guard: Box::new(Fact::Selection {
                        value: routed,
                        selected: Selected::Tag(route.tag),
                    }),
                    fact: Box::new(Fact::Relation(instance)),
                }
            }
            None => Fact::Relation(instance),
        });
    }
    Walk::publish(state, derivation, point, after, facts)
}

/// Whether the value `value` returned at `point` may hold the variant
/// `tag`: it is not built as another, and no fact there selects another.
fn may_hold(state: &mut State<'_>, point: Point, value: ValueId, tag: u32) -> Result<bool, StateFailure> {
    if let Node::Construct {
        variant: Some(variant), ..
    } = state.node(value)
    {
        return Ok(*variant == tag);
    }
    Ok(!state.facts(point)?.iter().any(|fact| {
        matches!(fact, Fact::Selection { value: held, selected: Selected::Tag(other) } if *held == value && *other != tag)
    }))
}

/// [REL-6] the goal of a postcondition record at the exit `point`, which
/// returns `value`: `None` where the exit returns a variant other than the
/// clause's route.
pub(crate) fn exit_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: u32,
    value: IrValueId,
) -> Result<Result<Option<Formed>, Unsupported>, StateFailure> {
    let function = walk.context.function;
    let Some(ObligationSubject::Postcondition { relation_ordinal }) =
        function.obligations.get(record as usize).map(|record| &record.subject)
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let Some(postcondition) = function.postconditions.get(*relation_ordinal as usize) else {
        return Err(StateFailure(format!("postcondition {relation_ordinal} is not the function's")));
    };
    let selector = &postcondition.selector;
    let returned = state.class(value)?;
    let Some(contract) = walk.context.contracts.postcondition(function.id, &selector.block) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let results = Results::of(contract, returned);
    let Some(result) = results.result(state, selector.ordinal)? else {
        return Ok(Err(Unsupported::NoContract));
    };
    let assuming = match selector.route {
        Some(route) => {
            if !may_hold(state, point, result, route.tag)? {
                return Ok(Ok(None));
            }
            vec![Fact::Selection {
                value: result,
                selected: Selected::Tag(route.tag),
            }]
        }
        None => Vec::new(),
    };
    let claim = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Plain(relation)) => match (Binder::Body {
            at: point,
            results: Some(results),
        })
        .instance(state, relation)?
        {
            Ok(instance) => Claim::Relation(instance),
            Err(unsupported) => return Ok(Err(unsupported)),
        },
        Ok(FormedRelation::Forall(clause)) => {
            let Some(datum) = results.datum(state, selector.ordinal)? else {
                return Ok(Err(Unsupported::NoContract));
            };
            Claim::Clause {
                clause: clause.clone(),
                at: point,
                roots: vec![(Root::Result(selector.ordinal), datum)],
            }
        }
    };
    // The construct that owes the instance is the exit [REL-3], which the
    // repair names; the rejection stays at the record's site.
    let form = state.form();
    let exit = form
        .blocks
        .get(point.block.index())
        .and_then(|block| block.origins.get(point.index))
        .and_then(|origin| form.analysis.nodes.get(origin.node.index()))
        .cloned();
    Ok(Ok(Some(Formed {
        kind: RecordKind::Postcondition,
        goal: Goal { claim, assuming },
        guarded: None,
        site: Some(exit.unwrap_or_else(|| selector.selector.clone())),
        clause: Some(contract.spelling.clone()),
        drafts: Vec::new(),
    })))
}
