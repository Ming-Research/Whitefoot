//! [INV-2, REL-3] the positions that owe or give a type's invariants: each
//! parameter, each result, each referent a callee writes, a value a
//! formation forms and the state an atomic statement holds. The walk and the
//! limit on carried invariants both read their positions here, so a position
//! one judges is one the other judges.
//!
//! What a `&[T]` or a `&Run<T>` carries is the run of elements it names, which
//! INV-2 counts as a type of its own; a `&Entries<V>` carries nothing.
//!
//! The limit is judged at the parameters and the results of a function whose
//! body the build checks, at a call of a function whose definition the build
//! supplies, at a close of a shared object, whose state carries its type's
//! invariants though the call owes none of them, at a formation and at an
//! atomic statement's hold, for every such function before its fact sources
//! are formed, since they list the invariants.
//!
//! The parameters and the results are asked first, then the body's
//! constructs in the order the analysis phase reaches them, and the first
//! type over the limit is the function's refusal. A construction a `const`
//! item writes is in no function; `judge_constant_limit` judges it.

use std::collections::HashMap;
use std::sync::Arc;

use super::boundary::nested;
use super::identity::{self, CarriedIdentity, Position};
pub(crate) use super::limit::Owner;
use super::limit::{CarriedSet, Excess};
use crate::NodePath;
use crate::ir::{IrAnalysisCall, IrAnalysisInstruction, IrFunction, IrInstruction, IrType, IrValueId};
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::entailment::{EntailmentCallee, Entries};
use crate::semantic::kernel::relation::Step;
use crate::semantic::kernel::state::{GivenResult, StorageRow, Types};
use crate::semantic::model::{CheckedFunction, CheckedMode, CheckedNominalKind, CheckedType, NominalId};

/// A parameter whose type, or whose referent, may carry invariants.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Taken {
    pub(crate) ordinal: u32,
    pub(crate) mode: CheckedMode,
    /// What carries them: the parameter's type or its referent's, or the run
    /// of elements a `&[T]` or a `&Run<T>` names.
    pub(crate) owner: Owner,
}

impl Taken {
    /// Whether the invariants are the referent's.
    pub(crate) fn referent(self) -> bool {
        self.mode != CheckedMode::Own
    }
}

/// The positions the parameters of the given modes and types are, in
/// parameter order. A range parameter's type is its element's.
pub(crate) fn taken(parameters: impl Iterator<Item = (CheckedMode, CheckedType)>) -> impl Iterator<Item = Taken> {
    (0..).zip(parameters).map(|(ordinal, (mode, ty))| {
        let owner = if mode.is_range() { Owner::Run(ty) } else { Owner::Value(ty) };
        Taken { ordinal, mode, owner }
    })
}

/// The parameters of `function` that are positions.
pub(crate) fn parameters(function: &CheckedFunction) -> impl Iterator<Item = Taken> + '_ {
    taken(function.parameters.iter().map(|parameter| (parameter.mode, parameter.ty)))
}

/// The parameters of the callee of `row` whose arguments a call owes as
/// requirements, each of the type the instance declares it with [FN-2]. The
/// exchange owes OP-11's conditions alone [REL-3, GRAM-13]: it leaves each
/// value whole in the other place, where the next position judges it.
pub(crate) fn arguments(row: &EntailmentCallee) -> impl Iterator<Item = Taken> + '_ {
    (!exchanges(row)).then(|| row_parameters(row)).into_iter().flatten()
}

/// Whether `row` is the exchange's [OP-11].
pub(crate) fn exchanges(row: &EntailmentCallee) -> bool {
    row.storage_row == Some(StorageRow::Exchange)
}

fn row_parameters(row: &EntailmentCallee) -> impl Iterator<Item = Taken> + '_ {
    taken(row.parameter_modes.iter().copied().zip(row.parameter_types.iter().copied()))
}

/// The reference parameters `row` writes that are positions: the exit
/// version of each one's referent is a postcondition's [REL-3].
pub(crate) fn written(row: &EntailmentCallee) -> impl Iterator<Item = Taken> + '_ {
    row_parameters(row).filter(|taken| {
        taken.referent()
            && row
                .parameter_writes
                .get(taken.ordinal as usize)
                .is_some_and(|writes| !writes.is_empty())
    })
}

/// The reference arguments `call`, of the callee of `row`, may write that are
/// positions: at a call through a function parameter those the formal's row
/// writes [FN-5, EFF-5].
pub(crate) fn written_by(row: &EntailmentCallee, call: &IrAnalysisCall) -> impl Iterator<Item = Taken> {
    row_parameters(row).filter(move |taken| {
        taken.referent()
            && call
                .row(row, taken.ordinal as usize, Entries::Writes)
                .is_some_and(|writes| !writes.is_empty())
    })
}

/// The type of the state of the object a call of the callee of `row` closes
/// [EXEC-2]; `None` for a call that closes none.
pub(crate) fn closed_state(types: Types<'_>, row: &EntailmentCallee) -> Option<CheckedType> {
    if row.given_result != Some(GivenResult::ClosedState) {
        return None;
    }
    let CheckedType::Nominal(handle) = *row.parameter_types.first()? else {
        return None;
    };
    match types.nominals.get(handle.0 as usize)?.kind {
        CheckedNominalKind::Shared { state, .. } => Some(state),
        _ => None,
    }
}

/// A result a function hands back, and the steps to it from the one value
/// the function returns.
#[derive(Clone, Debug)]
pub(crate) struct Handed {
    pub(crate) ordinal: u32,
    pub(crate) ty: CheckedType,
    pub(crate) within: Vec<Step>,
}

/// The results a function hands back as one value of `ty`, in result order:
/// each field where that value is a result list [CALL-4], and otherwise the
/// value itself.
pub(crate) fn results(types: Types<'_>, ty: CheckedType) -> Vec<Handed> {
    match listed_results(types, ty) {
        Some(results) => (0..)
            .zip(results)
            .map(|(ordinal, ty)| Handed {
                ordinal,
                ty,
                within: vec![Step::Field(ordinal)],
            })
            .collect(),
        None => vec![Handed {
            ordinal: 0,
            ty,
            within: Vec::new(),
        }],
    }
}

/// The results of `function` that are positions: a borrowed result is a
/// reference, which owns no part [REF-1].
pub(crate) fn own_results(types: Types<'_>, function: &CheckedFunction) -> Vec<Handed> {
    match function.result_mode {
        CheckedMode::Own => results(types, function.result),
        CheckedMode::Reference | CheckedMode::Range | CheckedMode::Run => Vec::new(),
    }
}

/// The types of the results in a value of `ty` where it is a result list.
fn listed_results(types: Types<'_>, ty: CheckedType) -> Option<Vec<CheckedType>> {
    let CheckedType::Nominal(nominal) = ty else {
        return None;
    };
    let nominal = types.nominals.get(nominal.0 as usize).filter(|nominal| nominal.result_list)?;
    match &nominal.kind {
        CheckedNominalKind::Struct { fields } => Some(fields.iter().map(|field| field.ty).collect()),
        _ => None,
    }
}

/// The type of a value of `nominal` a formation forms; `None` for the one
/// value a result list is handed back in, which is of no source type: each
/// result is a position of its own at the exit.
pub(crate) fn formed(types: Types<'_>, nominal: NominalId) -> Option<CheckedType> {
    let ty = CheckedType::Nominal(nominal);
    listed_results(types, ty).is_none().then_some(ty)
}

/// The type of the value `content` of `form`, as of the state an atomic
/// statement holds.
pub(crate) fn content_type(form: &IrFunction, content: IrValueId) -> Option<CheckedType> {
    match form.values.get(content.index()) {
        Some(IrType::Checked(ty)) => form.analysis.types.get(ty.index()).copied(),
        _ => None,
    }
}

/// A type over the limit at a position of a function.
#[derive(Clone, Debug)]
pub(crate) struct OverLimit {
    pub(crate) site: LimitSite,
    /// What carries the invariants at the position, and the mode of the
    /// parameter that takes it.
    pub(crate) carrying: Owner,
    pub(crate) mode: CheckedMode,
    pub(crate) set: Arc<CarriedSet>,
}

impl OverLimit {
    pub(crate) fn excess(&self) -> Option<&Excess> {
        match &*self.set {
            CarriedSet::Over(excess) => Some(excess),
            CarriedSet::Within(_) => None,
        }
    }
}

/// The node a refusal is reported at.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LimitSite {
    /// The written type of the parameter declared at this node.
    Parameter(NodePath),
    /// The written type of a result, this node.
    Result(NodePath),
    /// The call, the formation or the atomic statement's target at this node.
    Construct(NodePath),
}

fn types_of<'i>(inputs: &AnalysisInputs<'i>) -> Types<'i> {
    Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    }
}

/// The positions the construct `instruction` of `form` has, each with its
/// type: a call's arguments, a formed value or the state an atomic statement
/// holds.
fn at_construct(
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
    instruction: &IrAnalysisInstruction,
) -> Vec<(Position, Owner, CheckedMode)> {
    match instruction {
        IrAnalysisInstruction::Construct { nominal, .. } => formed(types_of(inputs), *nominal)
            .map(|ty| (Position::Formed, ty.into(), CheckedMode::Own))
            .into_iter()
            .collect(),
        IrAnalysisInstruction::Hold { new_content, target, .. } => content_type(form, *new_content)
            .map(|ty| (Position::Target(*target), ty.into(), CheckedMode::Own))
            .into_iter()
            .collect(),
        IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => inputs
            .callees
            .get(call.callee.0 as usize)
            .into_iter()
            .flat_map(arguments)
            .map(|taken| {
                let position = Position::Argument {
                    callee: call.callee,
                    parameter: taken.ordinal,
                };
                (position, taken.owner, taken.mode)
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// A carried invariant a function owes that the active checker forms no
/// record for.
#[derive(Clone, Debug)]
pub(crate) struct Unrecorded {
    /// The call, the formation or the atomic statement that owes it, or for
    /// an exit's the node that declares its result or parameter.
    pub(crate) site: NodePath,
    /// The invariant's declaration.
    pub(crate) clause: NodePath,
    /// Whether the type at the position declares it, and no part of it does.
    pub(crate) own: bool,
}

/// Each invariant `function`, whose analysis phase is `form`, owes at one of
/// its positions [REL-3] with no record of it there.
pub(crate) fn unrecorded(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) -> Vec<Unrecorded> {
    let types = types_of(inputs);
    let mut owed = Vec::new();
    if !(inputs.names.supplied)(function.id) {
        let results = own_results(types, function).into_iter().map(|result| (Position::Result(result.ordinal), Owner::from(result.ty)));
        let referents = inputs
            .callees
            .get(function.id.0 as usize)
            .into_iter()
            .flat_map(written)
            .map(|taken| (Position::Parameter(taken.ordinal), taken.owner));
        owed.extend(results.chain(referents).map(|(position, owner)| (position, owner, None)));
    }
    for block in &form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            if let IrInstruction::Analysis(instruction) = instruction {
                let node = form.analysis.nodes.get(origin.node.index());
                owed.extend(at_construct(form, inputs, instruction).into_iter().map(|(position, owner, _)| (position, owner, node)));
            }
        }
    }
    let mut unrecorded = Vec::new();
    let mut recorded = None;
    for (position, owner, node) in owed {
        let set = inputs.contracts.carried(owner, types);
        let CarriedSet::Within(carried) = &*set else {
            continue;
        };
        for carried in carried {
            let recorded = recorded.get_or_insert_with(|| {
                function
                    .obligations
                    .iter()
                    .filter_map(|record| {
                        let (node, identity) = identity::of_record(function, inputs.contracts, record)?;
                        Some((identity, (node, identity::clause_of(function, record)?)))
                    })
                    .fold(HashMap::<_, Vec<_>>::new(), |mut recorded, (identity, record)| {
                        recorded.entry(identity).or_default().push(record);
                        recorded
                    })
            });
            let identity = CarriedIdentity {
                position,
                path: carried.path.clone(),
                ordinal: carried.ordinal,
            };
            let Some(site) = node.or_else(|| identity.declared_node(function)) else {
                continue;
            };
            // Two sites, and two types' first invariants at one position, have
            // equal identities, so the node and the declaration tell them apart.
            let answers = |(node, clause): &(NodePath, &NodePath)| {
                nested(node, site) && carried.invariant.node.components().starts_with(clause.components())
            };
            if !recorded.get(&identity).is_some_and(|records| records.iter().any(answers)) {
                unrecorded.push(Unrecorded {
                    site: site.clone(),
                    clause: carried.invariant.node.clone(),
                    own: carried.path.is_empty(),
                });
            }
        }
    }
    unrecorded
}

/// The first position of `function`, whose analysis phase is `form`, whose
/// type carries an invariant on more paths than the limit allows.
pub(crate) fn over_limit(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> Option<OverLimit> {
    let types = types_of(inputs);
    let judge = |(carrying, mode): (Owner, CheckedMode), site: LimitSite| -> Option<OverLimit> {
        let set = inputs.contracts.carried(carrying, types);
        matches!(*set, CarriedSet::Over(_)).then_some(OverLimit { site, carrying, mode, set })
    };
    if !(inputs.names.supplied)(function.id) {
        for taken in parameters(function) {
            if let Some(parameter) = function.parameters.get(taken.ordinal as usize)
                && let Some(over) = judge((taken.owner, taken.mode), LimitSite::Parameter(parameter.node_path.clone()))
            {
                return Some(over);
            }
        }
        for (result, node) in own_results(types, function).into_iter().zip(&function.result_nodes) {
            if let Some(over) = judge((result.ty.into(), CheckedMode::Own), LimitSite::Result(node.clone())) {
                return Some(over);
            }
        }
    }
    for block in &form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            // A callee whose body the build checks reports its own parameters.
            if let IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } = instruction
                && !(inputs.names.supplied)(call.callee)
            {
                continue;
            }
            let closed = match instruction {
                IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => inputs
                    .callees
                    .get(call.callee.0 as usize)
                    .and_then(|row| closed_state(types, row))
                    .map(|state| (Owner::Value(state), CheckedMode::Own)),
                _ => None,
            };
            let positions = at_construct(form, inputs, instruction).into_iter().map(|(_, owner, mode)| (owner, mode));
            for (owner, mode) in positions.chain(closed) {
                let Some(node) = form.analysis.nodes.get(origin.node.index()) else {
                    continue;
                };
                if let Some(over) = judge((owner, mode), LimitSite::Construct(node.clone())) {
                    return Some(over);
                }
            }
        }
    }
    None
}
