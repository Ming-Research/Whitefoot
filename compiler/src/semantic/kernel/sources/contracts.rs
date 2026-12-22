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

use std::collections::{HashMap, HashSet};

use super::obligations::{DraftKind, Formed, RecordKind};
use super::{Claim, Goal, Unsupported, Walk};
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrInstruction, IrProof};
use crate::ir::IrValueId;
use crate::semantic::kernel::certificate::{Step as CertificateStep, TypeInvariant};
use crate::semantic::kernel::certificate::recording::{Lookups, NotPosed, TypeInvariantName, WrittenCertificate};
use crate::{DeclarationId, NodePath};
use crate::semantic::kernel::relation::{
    Bound, Formed as FormedRelation, Linear, RangeClause, Read, Relation, Root, Step as ReadStep, Subscript, Sum,
    Version, Written, compare,
};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::state::facts::{ClauseRoot, ClauseRoots, Fact, Selected, relation_keys};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{Point, ReadBase, State, StateFailure};
use crate::semantic::model::{CheckedMeasure, FunctionId, NominalId};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject, OwedIn};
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
    /// Each name the contract defines, with the expression it abbreviates
    /// [REL-1].
    pub(crate) definitions: Vec<(String, String)>,
    /// Whether the clause is a range clause, formed or not [REL-3].
    pub(crate) range: bool,
    /// The relation, or why it was not formed.
    pub(crate) formed: Result<FormedRelation<Read>, String>,
    pub(crate) type_bound: Option<Box<Bound<Read>>>,
    /// Each place the relation reads in the present state, with its text as
    /// written.
    pub(crate) reads: Vec<(Read, String)>,
    /// Each subscript the relation's reads form.
    pub(crate) subscripts: Vec<Subscript>,
}

/// Which clause of a contract, or which invariant of a body, a relation
/// is formed from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseKind {
    Requires,
    Ensures,
    HeaderInvariant,
    LocalInvariant,
}

/// Every function's formed requirements, postconditions and loop header and
/// local invariants, and every type's declared invariants, each in source
/// order, with the certificate written after each local invariant and each
/// type invariant's name: one table per checked unit, which the relation
/// formation fills as it forms each relation, before any body's sources read
/// it.
#[derive(Clone, Debug, Default)]
pub(crate) struct ContractTable {
    requires: HashMap<FunctionId, Vec<Contract>>,
    ensures: HashMap<FunctionId, Vec<Contract>>,
    headers: HashMap<FunctionId, Vec<Contract>>,
    locals: HashMap<FunctionId, Vec<Contract>>,
    /// Each type's declared invariants, formed over their binder
    /// `Parameter(0)` [REL-3].
    invariants: HashMap<NominalId, Vec<Contract>>,
    /// Each local invariant's certificate as written [PRF-1], by function.
    certificates: HashMap<FunctionId, Vec<WrittenCertificate>>,
    /// Each type invariant's name, by the struct that declares it [PRF-2].
    invariant_names: Vec<TypeInvariantName>,
}

impl ContractTable {
    /// Adds the relation the formation formed for one clause or invariant
    /// of `function`, unless it has one already: the first formation of a
    /// relation is kept, each function's in source order.
    pub(crate) fn add(&mut self, function: FunctionId, clause: ClauseKind, contract: Contract) {
        let contracts = match clause {
            ClauseKind::Requires => self.requires.entry(function).or_default(),
            ClauseKind::Ensures => self.ensures.entry(function).or_default(),
            ClauseKind::HeaderInvariant => self.headers.entry(function).or_default(),
            ClauseKind::LocalInvariant => self.locals.entry(function).or_default(),
        };
        keep(contracts, contract);
    }

    /// Adds an invariant the type `nominal` declares, formed over its binder
    /// `Parameter(0)`, unless it has one already.
    pub(crate) fn add_invariant(&mut self, nominal: NominalId, contract: Contract) {
        keep(self.invariants.entry(nominal).or_default(), contract);
    }

    /// Keeps the certificate written after a local invariant of `function`,
    /// unless one is kept for that invariant already.
    pub(crate) fn add_certificate(&mut self, function: FunctionId, certificate: WrittenCertificate) {
        let certificates = self.certificates.entry(function).or_default();
        if !certificates.iter().any(|kept| kept.invariant == certificate.invariant) {
            certificates.push(certificate);
        }
    }

    /// Keeps a type invariant's name, unless it is kept already.
    pub(crate) fn add_invariant_name(&mut self, name: TypeInvariantName) {
        if !self
            .invariant_names
            .iter()
            .any(|kept| kept.declaration == name.declaration && kept.name == name.name)
        {
            self.invariant_names.push(name);
        }
    }

    /// The certificate written after the local invariant of `function` at
    /// `invariant`, its statement.
    pub(crate) fn certificate(&self, function: FunctionId, invariant: &NodePath) -> Option<&WrittenCertificate> {
        self.certificates
            .get(&function)?
            .iter()
            .find(|certificate| certificate.invariant == *invariant)
    }

    /// The steps of `certificate`, written in `function`, with what each
    /// named step's lookups find in this table [PRF-2].
    pub(crate) fn steps(&self, function: FunctionId, certificate: &WrittenCertificate) -> Result<Vec<CertificateStep>, NotPosed> {
        certificate.steps(&TableLookups { table: self, function })
    }

    /// The invariant named `name` that the struct `declaration` declares,
    /// formed over its binder as the parameter 0, or why it is not formed;
    /// `None` where it declares none of that name [PRF-2].
    pub(crate) fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        let named = self
            .invariant_names
            .iter()
            .find(|named| named.declaration == declaration && named.name == name)?;
        // [FN-2] Use the invariant substituted for the first value's type.
        Some(
            self.invariants(nominal)
                .iter()
                .find(|contract| contract.node == named.node)
                .ok_or_else(|| "the new formation formed no invariant for the name".to_owned())
                .and_then(|contract| contract.formed.clone().map(|formed| TypeInvariant {
                    formed: Box::new(formed),
                    bound: contract.type_bound.clone(),
                })),
        )
    }

    /// The invariants the type `nominal` declares, in declaration order.
    pub(crate) fn invariants(&self, nominal: NominalId) -> &[Contract] {
        self.invariants.get(&nominal).map_or(&[], Vec::as_slice)
    }

    /// The loop header invariant of `function` formed at `site`, or at a
    /// node at or below it, or at the node above it.
    pub(crate) fn header_invariant(&self, function: FunctionId, site: &NodePath) -> Option<&Contract> {
        at_site(self.headers.get(&function)?, site)
    }

    /// The local invariant of `function` formed at `site`, as
    /// [`Self::header_invariant`] finds one.
    pub(crate) fn local_invariant(&self, function: FunctionId, site: &NodePath) -> Option<&Contract> {
        at_site(self.locals.get(&function)?, site)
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

/// A certificate's lookups in the contract table of the unit, for a step
/// written in `function`.
struct TableLookups<'t> {
    table: &'t ContractTable,
    function: FunctionId,
}

impl Lookups for TableLookups<'_> {
    fn range_fact(&self, node: &NodePath) -> Option<FormedRelation<Read>> {
        self.table
            .requirements(self.function)
            .iter()
            .chain(self.table.headers.get(&self.function).into_iter().flatten())
            .find(|contract| contract.node == *node)
            .and_then(|contract| contract.formed.clone().ok())
    }

    fn type_invariant(
        &self,
        name: &str,
        declaration: DeclarationId,
        nominal: NominalId,
    ) -> Option<Result<TypeInvariant, String>> {
        self.table.type_invariant(name, declaration, nominal)
    }
}

/// Inserts `contract` in source order, unless a relation formed at its node
/// is kept already.
fn keep(contracts: &mut Vec<Contract>, contract: Contract) {
    if contracts.iter().any(|kept| kept.node == contract.node) {
        return;
    }
    let at = contracts.partition_point(|kept| kept.node.components() <= contract.node.components());
    contracts.insert(at, contract);
}

/// The invariant formed at `site`, or else at a node below it, or else at the
/// node above it: an invariant's record names its relation's node, which a
/// range invariant forms at its range clause below.
fn at_site<'c>(contracts: &'c [Contract], site: &NodePath) -> Option<&'c Contract> {
    contracts
        .iter()
        .find(|contract| contract.node == *site)
        .or_else(|| {
            contracts
                .iter()
                .find(|contract| contract.node.components().starts_with(site.components()))
        })
        .or_else(|| {
            contracts
                .iter()
                .find(|contract| site.components().starts_with(contract.node.components()))
        })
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
    pub(crate) fn datum(&self, state: &mut State<'_>, ordinal: u32) -> Result<Option<ValueId>, StateFailure> {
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
    /// [STATE-5] The next iteration sees b + 1 even before the shared update.
    Next { at: Point, binder: crate::semantic::model::BindingId, value: ValueId },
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
            Self::Next { .. } => None,
            Self::Body { results, .. } | Self::Call { results, .. } => *results,
        }
    }

    /// The point the binder's reads that name no root of its own are read
    /// at: the body's point, or the state before the call.
    pub(crate) const fn at(&self) -> Point {
        match self {
            Self::Body { at, .. } | Self::Next { at, .. } => *at,
            Self::Call { before, .. } => *before,
        }
    }

    /// The value `read` names under the binder.
    pub(crate) fn resolve(&self, state: &mut State<'_>, read: &Read) -> Result<Option<ValueId>, StateFailure> {
        match (&read.root, self) {
            (Root::Local(id), Self::Next { binder, value, .. }) if id == binder => Ok(Some(*value)),
            (Root::Parameter(_) | Root::Local(_), Self::Next { at, .. }) => {
                let Some(subscripts) = self.subscripts(state, read)? else { return Ok(None) };
                state.read_binding(*at, read, &subscripts)
            }
            (Root::Parameter(_) | Root::Local(_), Self::Body { at, .. }) => state.value_of(*at, read),
            (Root::Parameter(position), Self::Call { call, before, after, .. }) => {
                let Some(subscripts) = self.subscripts(state, read)? else {
                    return Ok(None);
                };
                let position = *position as usize;
                let Some(argument) = call.arguments.get(position) else {
                    return Ok(None);
                };
                if argument.reference.is_some() {
                    // A run reference's `len` is the argument's own, before
                    // and after the call alike [REF-4].
                    if let [ReadStep::Referent, ReadStep::Measure(measure)] = read.steps.as_slice()
                        && let Some(measure) = state.reference_measure(argument.value, *measure)?
                    {
                        return Ok(Some(measure));
                    }
                    let steps = match read.steps.first() {
                        Some(ReadStep::Referent) => &read.steps[1..],
                        _ => read.steps.as_slice(),
                    };
                    let at = if read.version == Version::Exit { *after } else { *before };
                    state.read_argument((call, position), at, steps, &subscripts)
                } else {
                    let value = state.class(argument.value)?;
                    state.read_from(ReadBase::Value(value), &read.steps, &subscripts)
                }
            }
            // [MSR-6] the symbolic instance reads a const generic as one
            // symbolic constant, the value its body's reads are too.
            (Root::ConstGeneric(declaration, ty), _) => state.const_generic(*declaration, *ty).map(Some),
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
            // A named const's integers are formed as constants [CONST-2]; its
            // elements and its values of other types have no value here yet.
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
    pub(crate) fn linear(&self, state: &mut State<'_>, linear: &Linear<Read>) -> Result<Option<ValueId>, StateFailure> {
        let mut terms = Vec::with_capacity(linear.terms.len());
        for (read, coefficient) in &linear.terms {
            let Some(value) = self.resolve(state, read)? else {
                return Ok(None);
            };
            terms.push((value, coefficient.clone()));
        }
        if terms.is_empty() {
            return Ok(None);
        }
        state.affine(&terms, &linear.constant)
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
        Ok(Ok(relation.map_keys(&mut |read| Linear::term(values[read]))))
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
        // A range clause holds from the entry, which [`range_requirements`]
        // gives every range requirement.
        Ok(FormedRelation::Forall(_)) => {}
    }
    Ok(())
}

/// [REL-3] the function's range requirements hold from `at`, the point after
/// its written requirements, in source order: each a range clause read at
/// `at`, its reads of the parameters at their entry versions. A range
/// requirement has no requirement record of its own, so the walk adds them
/// where it adds the requirements each parameter's type carries.
///
/// Before that, each read in a clause's ranges is owed defined in the state
/// after the requirements written before the clause [REL-3, REL-4].
pub(crate) fn range_requirements(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    at: Point,
) -> Result<(), StateFailure> {
    let contracts = walk.context.contracts;
    let mut earlier = Vec::new();
    for contract in contracts.requirements(walk.context.function.id) {
        let clause = match &contract.formed {
            Ok(FormedRelation::Forall(clause)) => clause,
            // [`entry_requirement`] reports a written requirement.
            Err(why) if contract.range => {
                walk.sources.unformed.push(Unsupported::Unformed(why.clone()));
                continue;
            }
            Ok(FormedRelation::Plain(_)) | Err(_) => continue,
        };
        if clause.endpoints.iter().any(|endpoint| !endpoint.checks.is_empty()) {
            let point = before_requirement(walk, state, contract, at);
            let formed = Formed {
                kind: RecordKind::RangeEndpoints,
                goal: Goal {
                    claim: Claim::Clause {
                        clause: clause.ranges_alone(),
                        at: point,
                        roots: Vec::new(),
                    },
                    assuming: earlier.clone(),
                },
                guarded: None,
                site: Some(contract.node.clone()),
                clause: Some(contract.spelling.clone()),
                relation: Some(contract.node.clone()),
                drafts: Vec::new(),
            };
            walk.draft(state, derivation, point, DraftKind::RangeEndpoints, formed)?;
        }
        earlier.push(Fact::Clause {
            lexical: Some(contract.node.clone()),
            clause: clause.clone(),
            at,
            roots: Vec::new(),
        });
    }
    for fact in earlier {
        state.add(at, fact);
    }
    Ok(())
}

/// The point of the entry block, at most `at`, that the function's other
/// requirements written before `contract` hold at and no later one does.
fn before_requirement(walk: &Walk<'_>, state: &State<'_>, contract: &Contract, at: Point) -> Point {
    let function = walk.context.function;
    let later = |instruction: &IrInstruction| match instruction {
        IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Requirement { ordinal })) => {
            function.requirements.get(*ordinal as usize).is_none_or(|requirement| {
                requirement.subject.is_some() || requirement.clause.components() > contract.node.components()
            })
        }
        _ => false,
    };
    let block = state.form().blocks.get(at.block.index());
    let index = block.and_then(|block| block.instructions.iter().take(at.index).position(later));
    Point {
        index: index.unwrap_or(at.index),
        ..at
    }
}

/// The first call after `point` whose arguments are all defined before it.
pub(crate) fn next_call<'f>(state: &State<'f>, point: Point) -> Option<(usize, IrValueId, &'f IrAnalysisCall)> {
    let form = state.form();
    let ir = form.blocks.get(point.block.index())?;
    ir.instructions
        .iter()
        .enumerate()
        .skip(point.index + 1)
        .find_map(|(index, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }
                | IrAnalysisInstruction::ContextStart { start: result, call, .. })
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
pub(crate) fn call_requirement(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    contract: &Contract,
    site: Option<NodePath>,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let relation = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Forall(clause)) => {
            let roots = match clause_roots(state, binder, clause)? {
                Ok(roots) => roots,
                Err(unsupported) => return Ok(Err(unsupported)),
            };
            return Ok(Ok(Formed {
                kind: RecordKind::CallRequirement,
                goal: Goal {
                    claim: Claim::Clause {
                        clause: clause.clone(),
                        at: binder.at(),
                        roots,
                    },
                    assuming: Vec::new(),
                },
                guarded: None,
                site,
                clause: Some(contract.spelling.clone()),
                relation: Some(contract.node.clone()),
                drafts: Vec::new(),
            }));
        }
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
        relation: None,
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
            goals.push(Formed {
                kind: RecordKind::Bounds,
                goal: Goal::relation(compare(&Sum::term(offset), Written::Less, &Sum::term(length))),
                guarded: None,
                site: site.cloned(),
                clause: None,
                relation: None,
                drafts: Vec::new(),
            });
        }
    }
    Ok(goals)
}

/// [REL-3, REL-4] the bounds of a subscript the function's own requirement
/// reads, at the entry after its earlier requirements: the offset lies below
/// the length of what it subscripts, and an offset that is no one value is
/// also at least zero. A page selector's has no goal: the state forms no
/// value of a read through one ([`Unsupported::NoValue`]).
pub(crate) fn requirement_bounds(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: &ObligationRecord,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let OwedIn::Relation { clause, .. } = &record.owed_in else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let contracts = walk.context.contracts;
    let Some(contract) = contracts.requirement(walk.context.function.id, clause) else {
        return Ok(Err(Unsupported::NoContract));
    };
    if let Err(why) = &contract.formed {
        return Ok(Err(Unsupported::Unformed(why.clone())));
    }
    let Some(subscript) = contract.subscripts.iter().find(|subscript| subscript.node == record.site) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let binder = Binder::Body { at: point, results: None };
    let (offset, length) = match subscript_values(&binder, state, subscript)? {
        Ok(values) => values,
        Err(read) => return Ok(Err(Unsupported::NoValue(format!("{read:?}")))),
    };
    let below = compare(&offset, Written::Less, &Sum::term(length));
    let (terms, constant) = offset.parts();
    let one_value = terms.is_empty() || (terms.len() == 1 && terms.values().all(|coefficient| *coefficient == Num::ONE));
    let goal = if one_value && !constant.is_negative() {
        below
    } else {
        Relation::And(vec![compare(&Sum::constant(Num::ZERO), Written::LessEqual, &offset), below])
    };
    walk.spelled
        .entry((length, point))
        .or_insert_with(|| format!("{}.len", subscript.base_text));
    super::payloads::name_reads(walk, state, point, &contract.reads)?;
    Ok(Ok(Formed {
        kind: RecordKind::RequirementBounds,
        goal: Goal::relation(goal),
        guarded: None,
        site: Some(record.site.clone()),
        clause: Some(contract.spelling.clone()),
        relation: None,
        drafts: Vec::new(),
    }))
}

/// The values the bound of `subscript` compares: its offset and the length
/// of what it subscripts; or the read the state forms no value of.
fn subscript_values(
    binder: &Binder<'_>,
    state: &mut State<'_>,
    subscript: &Subscript,
) -> Result<Result<(Sum<ValueId>, ValueId), Read>, StateFailure> {
    let mut measured = subscript.base.clone();
    measured.steps.push(ReadStep::Measure(CheckedMeasure::Length));
    let Some(length) = binder.resolve(state, &measured)? else {
        return Ok(Err(measured));
    };
    let mut offset = Sum::constant(subscript.offset.constant.clone());
    for (read, coefficient) in &subscript.offset.terms {
        let Some(value) = binder.resolve(state, read)? else {
            return Ok(Err(read.clone()));
        };
        offset.add_term(value, coefficient);
    }
    Ok(Ok((offset, length)))
}

/// Whether `read` selects through `subscript`.
fn selects_through(read: &Read, subscript: &Subscript) -> bool {
    let Read {
        root,
        steps,
        version,
        domain: _,
    } = &subscript.base;
    read.root == *root
        && read.version == *version
        && read.steps.starts_with(steps)
        && matches!(read.steps.get(steps.len()), Some(ReadStep::Index(offset)) if *offset == subscript.offset)
}

/// The first of the function's requirements that reads the subscript at
/// `site`, whose record it is, and that subscript.
fn subscript_of<'c>(walk: &Walk<'c>, site: &NodePath) -> Option<(&'c Contract, &'c Subscript)> {
    walk.context
        .contracts
        .requirements(walk.context.function.id)
        .iter()
        .find_map(|contract| Some((contract, contract.subscripts.iter().find(|subscript| subscript.node == *site)?)))
}

/// The subscripted place at `site` of a requirement of the function, as
/// written.
pub(crate) fn requirement_place(walk: &Walk<'_>, site: &NodePath) -> Option<String> {
    let (_, subscript) = subscript_of(walk, site)?;
    Some(format!("{}[{}]", subscript.base_text, subscript.offset_text))
}

/// The requirement written after the one that reads the subscript at `site`
/// that states `goal`, at `point`: moved ahead of that one, it gives the
/// bound. Its own subscripts are then judged there, so each must be one
/// already proved there: one an earlier requirement reads, or one the
/// subscripted place or the offset reads, which is judged before the
/// subscript whose failure is reported.
pub(crate) fn later_requirement(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    site: &NodePath,
    goal: &Relation<ValueId>,
) -> Result<Option<String>, StateFailure> {
    let Some((owner, failed)) = subscript_of(walk, site) else {
        return Ok(None);
    };
    let requirements = walk.context.contracts.requirements(walk.context.function.id);
    let binder = Binder::Body { at: point, results: None };
    let mut reads = Vec::new();
    read_reads(&failed.base, &mut reads);
    linear_reads(&failed.offset, &mut reads);
    let mut proved = Vec::new();
    for contract in requirements {
        let earlier = contract.node.components() < owner.node.components();
        for subscript in &contract.subscripts {
            if (earlier || contract.node == owner.node && reads.iter().any(|read| selects_through(read, subscript)))
                && let Ok(values) = subscript_values(&binder, state, subscript)?
            {
                proved.push(values);
            }
        }
    }
    for contract in requirements {
        let Ok(FormedRelation::Plain(relation)) = &contract.formed else {
            continue;
        };
        if contract.node.components() <= owner.node.components() {
            continue;
        }
        let Ok(stated) = binder.instance(state, relation)? else {
            continue;
        };
        if stated != *goal && !matches!(&stated, Relation::And(parts) if parts.contains(goal)) {
            continue;
        }
        let mut movable = true;
        for subscript in &contract.subscripts {
            movable &= subscript_values(&binder, state, subscript)?.is_ok_and(|values| proved.contains(&values));
        }
        if movable {
            return Ok(Some(contract.spelling.clone()));
        }
    }
    Ok(None)
}

/// [CALL-6] Requirements are owed when the arguments are transferred.
pub(crate) fn launch(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    point: Point,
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
    // A range requirement has no record; a written one has where the call
    // has any. Whether one with no formed relation has a record is not
    // known, so it is listed as unformed.
    let recorded = !walk.guarded(point, RecordKind::CallRequirement).is_empty();
    for contract in contracts.requirements(call.callee) {
        let range = matches!(contract.formed, Ok(FormedRelation::Forall(_)));
        if recorded && matches!(contract.formed, Ok(FormedRelation::Plain(_))) {
            continue;
        }
        let site = if range { site_at(state, point) } else { None };
        match call_requirement(state, &binder_at(None), contract, site)? {
            Ok(formed) => {
                let kind = if range {
                    DraftKind::RangeRequirement
                } else {
                    DraftKind::CallRequirement
                };
                let formed = Formed {
                    guarded: range.then_some((point.block.index(), point.index)),
                    ..formed
                };
                walk.draft(state, derivation, point, kind, formed)?;
            }
            Err(unsupported) => walk.sources.unformed.push(unsupported),
        }
    }
    crate::semantic::kernel::invariant::boundary::launch(walk, state, derivation, point, call)
}

/// Follow the SSA use to the particular start that the await delivers.
pub(super) fn started<'f>(state: &State<'f>, start: IrValueId) -> Option<(Point, &'f IrAnalysisCall)> {
    let (block, Some(index)) = state.definition(start)? else { return None };
    let IrInstruction::Analysis(IrAnalysisInstruction::ContextStart { call, bound: true, .. }) =
        state.form().blocks.get(block)?.instructions.get(index)? else { return None };
    Some((Point::at(block, index).ok()?, call))
}

/// [CALL-6] The ordinary return or the normal await makes the guarantees
/// available. Entry reads still name the values supplied at launch.
pub(crate) fn deliver(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    before: Point,
    point: Point,
    result: IrValueId,
    call: &IrAnalysisCall,
) -> Result<(), StateFailure> {
    if call.formal_effects.is_some() {
        return Ok(());
    }
    let after = Point { index: point.index + 1, ..point };
    let binder_at = |results| Binder::Call { call, before, after, results };
    let contracts = walk.context.contracts;
    let value = state.class(result)?;
    let mut facts = Vec::new();
    for contract in contracts.postconditions(call.callee) {
        let results = Results::of(contract, value);
        let binder = binder_at(Some(results));
        let fact = match &contract.formed {
            Err(why) => {
                walk.sources.unformed.push(Unsupported::Unformed(why.clone()));
                continue;
            }
            Ok(FormedRelation::Forall(clause)) => match clause_roots(state, &binder, clause)? {
                Ok(roots) => Fact::Clause {
                    lexical: None,
                    clause: clause.clone(),
                    at: after,
                    roots,
                },
                Err(unsupported) => {
                    walk.sources.unformed.push(unsupported);
                    continue;
                }
            },
            Ok(FormedRelation::Plain(relation)) => match binder.instance(state, relation)? {
                Ok(instance) => Fact::Relation(instance),
                Err(unsupported) => {
                    walk.sources.unformed.push(unsupported);
                    continue;
                }
            },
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
                    fact: Box::new(fact),
                }
            }
            None => fact,
        });
    }
    Walk::publish(state, after, facts);
    crate::semantic::kernel::invariant::boundary::deliver(walk, state, before, point, result, call)
}

/// What each root a range clause reads stands for under `binder`, at each
/// version it is read at [CALL-6]: under a call's binder a parameter's
/// and a result's, in the function's own body a result's, the state reading
/// every other root at its own point.
pub(crate) fn clause_roots(
    state: &mut State<'_>,
    binder: &Binder<'_>,
    clause: &RangeClause<Read>,
) -> Result<Result<ClauseRoots, Unsupported>, StateFailure> {
    let mut reads = Vec::new();
    for (start, end) in &clause.binders {
        linear_reads(start, &mut reads);
        linear_reads(end, &mut reads);
    }
    for read in clause.path_reads.iter()
        .chain(clause.endpoints.iter().flat_map(|endpoint| &endpoint.reads))
        .chain(&clause.guard_reads)
        .chain(clause.conclusion_reads.iter().flatten())
    {
        read_reads(read, &mut reads);
    }
    for relation in clause.guards.iter().chain(&clause.conclusions) {
        let mut keys = Vec::new();
        relation_keys(relation, &mut keys);
        for key in &keys {
            read_reads(key, &mut reads);
        }
    }
    let mut roots: ClauseRoots = Vec::new();
    for read in reads {
        let named = matches!(
            (&read.root, binder),
            (Root::Parameter(_), Binder::Call { .. }) | (Root::Result(_), _)
        ) || matches!((&read.root, binder), (Root::Local(id), Binder::Next { binder, .. }) if id == binder);
        if !named || roots.iter().any(|(root, version, _)| *root == read.root && *version == read.version) {
            continue;
        }
        if let (Root::Parameter(position), Binder::Call { call, before, after, .. }) = (&read.root, binder)
            && call.arguments.get(*position as usize).is_some_and(|argument| argument.reference.is_some())
        {
            let argument = ClauseRoot::Argument {
                call: *before,
                position: *position as usize,
                at: if read.version == Version::Exit { *after } else { *before },
            };
            roots.push((read.root.clone(), read.version, argument));
            continue;
        }
        let steps = match read.steps.first() {
            Some(ReadStep::Referent) => vec![ReadStep::Referent],
            _ => Vec::new(),
        };
        let whole = Read {
            steps,
            ..read.clone()
        };
        match binder.resolve(state, &whole)? {
            Some(value) => roots.push((read.root.clone(), read.version, ClauseRoot::Value(value))),
            None => return Ok(Err(Unsupported::NoValue(format!("{whole:?}")))),
        }
    }
    Ok(Ok(roots))
}

/// Each read `linear` names, the reads of its subscripts and operands after
/// it.
fn linear_reads(linear: &Linear<Read>, reads: &mut Vec<Read>) {
    for (read, _) in &linear.terms {
        read_reads(read, reads);
    }
}

/// `read`, then each read one of its subscripts or its root's operands
/// names.
fn read_reads(read: &Read, reads: &mut Vec<Read>) {
    reads.push(read.clone());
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

/// Whether the value `value` returned at `point` may hold the variant
/// `tag`: it is not built as another, no fact there selects another, and
/// where a join gives it, some input may hold `tag` where that input ends.
pub(crate) fn may_hold(state: &mut State<'_>, point: Point, value: ValueId, tag: u32) -> Result<bool, StateFailure> {
    may_hold_in(state, point, value, tag, &mut HashSet::new())
}

/// [`may_hold`], where `seen` holds the values with inputs asked about so
/// far, each with its point, whose facts bear on the answer: each is asked
/// about once, since the first asking answers for its inputs.
fn may_hold_in(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
    tag: u32,
    seen: &mut HashSet<(ValueId, Point)>,
) -> Result<bool, StateFailure> {
    if selects_another(state, point, value, tag)? {
        return Ok(false);
    }
    let node = state.node(value).clone();
    if matches!(node, Node::Select { .. } | Node::Cond { .. }) && !seen.insert((value, point)) {
        return Ok(false);
    }
    match node {
        Node::Construct {
            variant: Some(variant), ..
        } => Ok(variant == tag),
        Node::Select { join, arms } => {
            for (arm, source) in arms.into_iter().zip(state.arm_sources(join)) {
                let end = state.end(source);
                if may_hold_in(state, end, arm, tag, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Node::Cond { then, otherwise, .. } => {
            Ok(may_hold_in(state, point, then, tag, seen)? || may_hold_in(state, point, otherwise, tag, seen)?)
        }
        _ => Ok(true),
    }
}

/// Whether a fact at `point` selects a variant of `value` other than `tag`.
fn selects_another(state: &mut State<'_>, point: Point, value: ValueId, tag: u32) -> Result<bool, StateFailure> {
    Ok(state.facts(point)?.iter().any(|fact| {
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
    if selector.generated {
        return crate::semantic::kernel::invariant::boundary::exit_goal(walk, state, point, record, value);
    }
    let Some(contract) = walk.context.contracts.postcondition(function.id, &selector.block) else {
        return Ok(Err(Unsupported::NoContract));
    };
    let goal = match exit_instance(walk, state, point, contract, value)? {
        Ok(Some(goal)) => goal,
        Ok(None) => return Ok(Ok(None)),
        Err(unsupported) => return Ok(Err(unsupported)),
    };
    // The construct that owes the instance is the exit [REL-3], which the
    // repair names; the rejection stays at the record's site.
    Ok(Ok(Some(Formed {
        kind: RecordKind::Postcondition,
        goal,
        guarded: None,
        site: Some(site_at(state, point).unwrap_or_else(|| selector.selector.clone())),
        clause: Some(contract.spelling.clone()),
        relation: None,
        drafts: Vec::new(),
    })))
}

/// The source node of the instruction at `point`.
pub(crate) fn site_at(state: &State<'_>, point: Point) -> Option<NodePath> {
    let form = state.form();
    let node = form.blocks.get(point.block.index())?.origins.get(point.index)?.node;
    form.analysis.nodes.get(node.index()).cloned()
}

/// [REL-6] the instance of the postcondition `contract` at the exit `point`,
/// which returns `value`: `None` where the exit returns a variant other than
/// the clause's route.
fn exit_instance(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    contract: &Contract,
    value: IrValueId,
) -> Result<Result<Option<Goal>, Unsupported>, StateFailure> {
    let returned = state.class(value)?;
    let results = Results::of(contract, returned);
    let Some(result) = results.result(state, contract.ordinal)? else {
        return Ok(Err(Unsupported::NoContract));
    };
    let assuming = match contract.route {
        Some(route) => {
            if !may_hold(state, point, result, route.tag)? {
                return Ok(Ok(None));
            }
            let mut assuming = vec![Fact::Selection {
                value: result,
                selected: Selected::Tag(route.tag),
            }];
            assuming.extend(super::branches::where_variant(walk, state, point, result, route.tag)?);
            assuming
        }
        None => Vec::new(),
    };
    let binder = Binder::Body {
        at: point,
        results: Some(results),
    };
    let claim = match &contract.formed {
        Err(why) => return Ok(Err(Unsupported::Unformed(why.clone()))),
        Ok(FormedRelation::Plain(relation)) => {
            super::payloads::name_reads(walk, state, point, &contract.reads)?;
            binder.instance(state, relation)?.map(Claim::Relation)
        }
        Ok(FormedRelation::Forall(clause)) => clause_roots(state, &binder, clause)?.map(|roots| Claim::Clause {
            clause: clause.clone(),
            at: point,
            roots,
        }),
    };
    Ok(claim.map(|claim| Some(Goal { claim, assuming })))
}

/// [REL-3, REL-6] each range postcondition of the function whose route the
/// exit `end`, which returns `value`, selects is a goal there; the active
/// checker's range judgment judges them with no record. One that is not
/// formed is reported where an exit selects it.
pub(crate) fn range_exits(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    end: Point,
    value: IrValueId,
) -> Result<(), StateFailure> {
    let contracts = walk.context.contracts;
    let tables = &state.form().analysis;
    let exit = tables.returns.get(&end.block.0).and_then(|node| tables.nodes.get(node.index()));
    for contract in contracts.postconditions(walk.context.function.id) {
        if !contract.range {
            continue;
        }
        let goal = match exit_instance(walk, state, end, contract, value)? {
            Ok(Some(goal)) => goal,
            Ok(None) => continue,
            Err(unsupported) => {
                walk.selected_ranges.insert(contract.node.clone());
                walk.sources.unformed.push(unsupported);
                continue;
            }
        };
        walk.selected_ranges.insert(contract.node.clone());
        let formed = Formed {
            kind: RecordKind::Postcondition,
            goal,
            guarded: None,
            site: Some(exit.cloned().unwrap_or_else(|| contract.node.clone())),
            clause: Some(contract.spelling.clone()),
            relation: Some(contract.node.clone()),
            drafts: Vec::new(),
        };
        walk.draft(state, derivation, end, DraftKind::RangePostcondition, formed)?;
    }
    Ok(())
}
