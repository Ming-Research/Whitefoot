//! The checker's obligation records this block answers: the goal each poses
//! over the state's values, at the point the analysis phase owes it
//! [OP-4, OP-17, REF-4], a question about places by its judgments
//! ([`super::separations`]); the key each is known by in the draft's ledger;
//! and the kinds of the obligations the checker's own records are of
//! ([`super::own`]).

use std::collections::HashMap;

use super::operations::{conversion_domain, integer_domain, relation, sum};
use super::{Context, Goal, Unsupported, Walk, payloads, range_text};
use crate::NodePath;
use crate::diagnostic_repairs::described;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConversionMode, IrInstruction, IrOperation, IrPlaceId, IrProof, IrStep, IrValueId,
};
use crate::semantic::obligations::ObligationFamily;
use crate::semantic::kernel::invariant::identity;
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedFunction, CheckedMeasure};
use crate::semantic::{RelationPlace, SemanticRule};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject, OwedIn};
use crate::semantic::postcondition::CheckedPostcondition;

/// What one record asks, as this block answers it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RecordKind {
    /// [OP-4] a subscript's offset lies below its base's length.
    Bounds,
    /// [REL-3, REL-4] the bounds of a subscript a relation of the function
    /// reads, owed where the relation's place is judged, before the relation:
    /// a requirement's at the entry after the earlier ones, a
    /// postcondition's at one exit that selects it, a local invariant's at
    /// its point and a loop header invariant's at each input of its header.
    RelationBounds(RelationPlace),
    /// [REL-4, PRF-1] the bounds of a subscript a certificate's comparison
    /// step reads, which the certificate's own judgment answers.
    CertificateBounds,
    /// [OP-17] an exact integer row's domain.
    IntegerDomain,
    /// [OP-17] an exact conversion's domain.
    ConversionDomain,
    /// [REF-4] one of a range formation's two conjuncts: 0 for `lo <= hi`,
    /// 1 for `hi <= len`.
    RangeFormation(u8),
    /// [REL-3] one written requirement of the callee, owed at the call.
    CallRequirement,
    /// [REL-4] the reads in the ranges of one of the function's own range
    /// requirements, owed at its entry.
    RangeEndpoints,
    /// [REL-6] one postcondition, owed at each exit.
    Postcondition,
    /// [REL-3, INV-2] a type invariant a callee's parameter carries, owed at
    /// the call as a requirement after the written ones.
    CarriedRequirement,
    /// [REL-3, INV-2] a type invariant a result or a written reference's
    /// exit version carries, owed at each exit as a postcondition after the
    /// written ones.
    CarriedPostcondition,
    /// [REL-3] a type invariant owed at a formation of a value of its type.
    Construction,
    /// [REL-3, SHARE-2] a type invariant of an atomic statement's state, owed
    /// at an edge that leaves its block.
    AtomicExit,
    /// [REL-3, STATE-5] a loop header invariant, owed at each input of its
    /// header.
    HeaderInvariant,
    /// [REL-3, PRF-1] a local invariant, owed at its point.
    LocalInvariant,
    /// [EFF-5] two accesses of one call.
    CallSeparation,
    /// [OP-11] an exchange's two places.
    ExchangeSeparation,
    /// [REF-2] a reference valid at its use through an event before it.
    ReferencePreservation,
    /// [HOLD-1] a write beside a block's protected regions.
    HeldSeparation,
    /// [SHARE-2] two targets of one atomic statement.
    AtomicTargets,
    /// [OP-5] an `if`'s condition, judged at the end of its block.
    Condition,
}

impl RecordKind {
    /// Whether the obligation is that of an invariant a type carries [INV-2],
    /// whose identity is [`identity::CarriedIdentity`].
    pub(crate) const fn carried(self) -> bool {
        match self {
            Self::CarriedRequirement | Self::CarriedPostcondition | Self::Construction | Self::AtomicExit => true,
            Self::Bounds
            | Self::RelationBounds(_)
            | Self::CertificateBounds
            | Self::IntegerDomain
            | Self::ConversionDomain
            | Self::RangeFormation(_)
            | Self::CallRequirement
            | Self::RangeEndpoints
            | Self::Postcondition
            | Self::HeaderInvariant
            | Self::LocalInvariant
            | Self::CallSeparation
            | Self::ExchangeSeparation
            | Self::ReferencePreservation
            | Self::HeldSeparation
            | Self::AtomicTargets
            | Self::Condition => false,
        }
    }

    /// Whether the proof of the record's goal gives the state a fact after it.
    pub(crate) const fn adds_a_fact(self) -> bool {
        matches!(
            self,
            Self::HeaderInvariant
                | Self::LocalInvariant
                | Self::RangeFormation(_)
                | Self::RelationBounds(RelationPlace::LoopHeaderInvariant | RelationPlace::LocalInvariant)
        )
    }

    /// Whether the record is a question about places, which a judgment of
    /// [`CheckedFunction::separations`] stands behind.
    pub(crate) const fn separation(self) -> bool {
        matches!(
            self,
            Self::CallSeparation
                | Self::ExchangeSeparation
                | Self::ReferencePreservation
                | Self::HeldSeparation
                | Self::AtomicTargets
        )
    }
}

/// What an obligation with no shared record is ([`super::own::OwnRecord`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnKind {
    /// The kinds the shared records cover in a function with a body of its
    /// own: one of them with no shared record there is a defect of those
    /// records.
    IntegerDomain,
    ConversionDomain,
    CallRequirement,
    PostconditionReads,
    /// [REL-3, INV-2] a type invariant a site owes, its own or a part's
    /// lifted to its path, whether or not the checker forms a record for it:
    /// the goal answers the record where there is one.
    CarriedInvariant,
    /// [REL-4] the reads in the ranges of the function's own range
    /// requirement, owed at its entry after its earlier requirements, which
    /// the active checker judges nowhere.
    RangeEndpoints,
    /// [REL-3] a callee's range requirement, owed at the call, which the
    /// active checker's range judgment judges with no record.
    RangeRequirement,
    /// [REL-3, STATE-5] a loop header invariant written as a range clause,
    /// owed at each input of its header in its loop's batch, which the
    /// active checker's range judgment judges with no record.
    RangeHeaderInvariant,
    /// [REL-3, REL-6] the function's own range postcondition, owed at each
    /// exit its route selects, which the active checker's range judgment
    /// judges with no record.
    RangePostcondition,
    /// The function's own requirement or postcondition only the new checker
    /// has a form of ([`crate::semantic::model::MovedClause`]), or a callee's,
    /// which nothing of the active checker judges: the bounds of each
    /// subscript the requirement reads, at the entry after the earlier
    /// requirements [REL-3, REL-4], or a type invariant's at its declaration,
    MovedRequirementReads,
    /// a callee's requirement, owed at the call [REL-3],
    MovedRequirement,
    /// the bounds of each subscript the postcondition reads, and
    MovedPostconditionReads,
    /// its instance, at each exit its route selects [REL-3, REL-4, REL-6].
    MovedPostcondition,
    /// The same of a loop header invariant, at each input of its header in
    /// its loop's batch [REL-3, STATE-5]: the bounds of each subscript it
    /// reads, and
    MovedHeaderReads,
    /// its instance;
    MovedHeaderInvariant,
    /// and the bounds of each subscript a local invariant reads, at its point:
    /// its record owes the instance.
    MovedLocalReads,
}

impl OwnKind {
    /// Whether the goal is owed at an exit of the function.
    pub(crate) const fn at_exit(self) -> bool {
        matches!(self, Self::RangePostcondition | Self::MovedPostconditionReads | Self::MovedPostcondition)
    }
}

/// One record's key in the draft's ledger: DIAG-2's terminal-root identity
/// (`spec/next/README.md`).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ObligationKey {
    pub(crate) module: String,
    pub(crate) function: String,
    pub(crate) node: String,
    pub(crate) role: String,
    pub(crate) n: u32,
}

/// One goal formed, with what answers and spells it.
#[derive(Clone, Debug)]
pub(crate) struct Formed {
    pub(crate) kind: RecordKind,
    pub(crate) goal: Goal,
    /// The instruction the goal guards: its block and index.
    pub(crate) guarded: Option<(usize, usize)>,
    /// The construct that poses the goal.
    pub(crate) site: Option<NodePath>,
    /// The clause, as written, for a contract's goal.
    pub(crate) clause: Option<String>,
    /// The node the goal of a clause without a record is formed from.
    pub(crate) relation: Option<NodePath>,
    /// A carried invariant's instance over the value the site names, where it
    /// names one.
    pub(crate) stated: Option<Stated>,
}

/// A carried invariant's instance as the source writes it [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Stated {
    pub(crate) instance: String,
    /// Whether the name the instance is written with, an atomic statement's
    /// binding, names another object where the block is left.
    pub(crate) rebound: bool,
    /// Whether the relation spelled by its values is the instance where each
    /// has a spelling: a formed value has no name yet.
    pub(crate) by_values: bool,
}

/// The postcondition the record `record` of `function` owes, where it owes
/// one.
pub(crate) fn postcondition(function: &CheckedFunction, record: u32) -> Option<&CheckedPostcondition> {
    match function.obligations.get(record as usize)?.subject {
        ObligationSubject::Postcondition { relation_ordinal } => function.postconditions.get(relation_ordinal as usize),
        _ => None,
    }
}

/// Which records of a function its exits answer, and how often.
#[derive(Debug, Default)]
pub(crate) struct ExitRecords {
    /// How many reachable exits owe each postcondition record and each
    /// record of a subscript a postcondition reads; none for a record no
    /// reachable exit owes.
    pub(crate) owed: HashMap<u32, usize>,
    /// The records of the subscripts a postcondition reads at one exit, by
    /// the postcondition's block and the exit's statement.
    reads: HashMap<(NodePath, NodePath), Vec<u32>>,
}

impl ExitRecords {
    pub(crate) fn of(state: &State<'_>, function: &CheckedFunction) -> Result<Self, StateFailure> {
        let mut records = Self::default();
        for (index, record) in (0_u32..).zip(&function.obligations) {
            if let (OwedIn::Relation { place: RelationPlace::Postcondition, clause }, Some(exit)) = (&record.owed_in, &record.exit) {
                records.reads.entry((clause.clone(), exit.clone())).or_default().push(index);
            }
        }
        for (block, ir) in state.form().blocks.iter().enumerate() {
            let id = IrBlockId::from_index(block).ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
            if !state.reachable(id) {
                continue;
            }
            for (index, instruction) in ir.instructions.iter().enumerate() {
                let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Postcondition { record, .. })) = instruction else {
                    continue;
                };
                *records.owed.entry(*record).or_default() += 1;
                for read in records.reads_at(state, function, Point { block: id, index }, *record).to_vec() {
                    *records.owed.entry(read).or_default() += 1;
                }
            }
        }
        Ok(records)
    }

    /// The records of the subscripts the postcondition of `record` reads at
    /// the exit `point`, in record order.
    pub(crate) fn reads_at(&self, state: &State<'_>, function: &CheckedFunction, point: Point, record: u32) -> &[u32] {
        postcondition(function, record)
            .zip(exit_statement(state, point))
            .and_then(|(owed, exit)| self.reads.get(&(owed.selector.block.clone(), exit.clone())))
            .map_or(&[][..], Vec::as_slice)
    }
}

/// The statement of the exit that owes its postconditions at `point`, or
/// that ends the block `point` is the end of: a `return`, or a propagation
/// on its error edge [ERR-3].
pub(crate) fn exit_statement<'f>(state: &State<'f>, point: Point) -> Option<&'f NodePath> {
    let form = state.form();
    let origin = form.blocks.get(point.block.index())?.origins.get(point.index).map(|origin| origin.node);
    let node = origin.or_else(|| form.analysis.returns.get(&point.block.0).copied())?;
    form.analysis.nodes.get(node.index())
}

/// The kind of a record of `function`.
pub(crate) fn kind(function: &CheckedFunction, record: &ObligationRecord) -> RecordKind {
    match &record.subject {
        ObligationSubject::Source { family, conjunct } => match family {
            ObligationFamily::Bounds => match &record.owed_in {
                OwedIn::Body => RecordKind::Bounds,
                OwedIn::Relation { place, .. } => RecordKind::RelationBounds(*place),
                OwedIn::CertificateStep => RecordKind::CertificateBounds,
            },
            ObligationFamily::IntegerDomain => RecordKind::IntegerDomain,
            ObligationFamily::ConversionDomain => RecordKind::ConversionDomain,
            ObligationFamily::RangeFormation => RecordKind::RangeFormation(*conjunct),
            ObligationFamily::CallSeparation(query) => {
                // A held region's question is of the same family.
                let held = function
                    .call_separations
                    .get(*query as usize)
                    .is_some_and(|question| question.held_use.is_some());
                if held { RecordKind::HeldSeparation } else { RecordKind::CallSeparation }
            }
            ObligationFamily::ExchangeSeparation(_) => RecordKind::ExchangeSeparation,
            ObligationFamily::ReferencePreservation(_) => RecordKind::ReferencePreservation,
            ObligationFamily::AtomicTargetSeparation(_) => RecordKind::AtomicTargets,
        },
        // [TYPE-11] a construction's type invariants are requirements the
        // function owes itself.
        ObligationSubject::CallRequirement {
            callee, subject: None, ..
        } if record.rule == SemanticRule::Type11 && *callee == function.id => RecordKind::Construction,
        ObligationSubject::AtomicExit { .. } => RecordKind::AtomicExit,
        ObligationSubject::CallRequirement { subject: None, .. } => RecordKind::CallRequirement,
        ObligationSubject::CallRequirement { subject: Some(_), .. } => RecordKind::CarriedRequirement,
        ObligationSubject::Postcondition { relation_ordinal } => match function
            .postconditions
            .get(*relation_ordinal as usize)
        {
            Some(postcondition) if postcondition.selector.generated => RecordKind::CarriedPostcondition,
            Some(_) => RecordKind::Postcondition,
            None => RecordKind::Condition,
        },
        ObligationSubject::LoopInvariant { .. } => RecordKind::HeaderInvariant,
        ObligationSubject::SourceProof => RecordKind::LocalInvariant,
        ObligationSubject::Condition => RecordKind::Condition,
    }
}

/// A node path as the key writes it: its child ordinals, joined by dots.
pub(crate) fn path_text(path: &NodePath) -> String {
    path.components()
        .iter()
        .map(u32::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

/// One key per record of the context's function, in record order. The
/// separations one node owes, which share their rule, are numbered in
/// record order, which is the order the check meets them in the source.
pub(crate) fn keys(context: &Context<'_>) -> Result<Vec<ObligationKey>, StateFailure> {
    let mut keys = formed_keys(context)?;
    let mut seen: std::collections::HashMap<(String, String), u32> = std::collections::HashMap::new();
    for (key, record) in keys.iter_mut().zip(&context.function.obligations) {
        if let ObligationSubject::Source {
            family:
                ObligationFamily::CallSeparation(_)
                | ObligationFamily::ExchangeSeparation(_)
                | ObligationFamily::AtomicTargetSeparation(_)
                | ObligationFamily::ReferencePreservation(_),
            ..
        } = record.subject
        {
            let count = seen.entry((key.node.clone(), key.role.clone())).or_default();
            key.n = *count;
            *count += 1;
        }
    }
    Ok(keys)
}

/// Each record's key, a separation's numbered 0.
fn formed_keys(context: &Context<'_>) -> Result<Vec<ObligationKey>, StateFailure> {
    let function = context.function;
    let names = context.names;
    function
        .obligations
        .iter()
        .map(|record| {
            if kind(function, record).carried() {
                let (node, identity) = identity::of_record(function, context.contracts, record).ok_or_else(|| {
                    StateFailure(format!("the type invariant of the record at {} is not the unit's", path_text(&record.site)))
                })?;
                return identity.key(names, &node);
            }
            let (node, role, n) = match &record.subject {
                ObligationSubject::Source { family, conjunct } => {
                    let role = match family {
                        ObligationFamily::Bounds => "OP-4",
                        ObligationFamily::IntegerDomain | ObligationFamily::ConversionDomain => "OP-17",
                        ObligationFamily::RangeFormation => "REF-4",
                        _ => record.rule.id(),
                    };
                    (path_text(&record.site), role.to_owned(), u32::from(*conjunct))
                }
                ObligationSubject::CallRequirement {
                    callee,
                    requires_clause,
                    ..
                } => {
                    let callee = names
                        .functions
                        .get(callee)
                        .cloned()
                        .ok_or_else(|| StateFailure(format!("function {} has no name", callee.0)))?;
                    (
                        path_text(&record.site),
                        format!("requires:{callee}:{}", path_text(requires_clause)),
                        0,
                    )
                }
                ObligationSubject::Postcondition { relation_ordinal } => {
                    let postcondition = function
                        .postconditions
                        .get(*relation_ordinal as usize)
                        .ok_or_else(|| StateFailure(format!("postcondition {relation_ordinal} is not the function's")))?;
                    (
                        path_text(&postcondition.selector.block),
                        "ensures".to_owned(),
                        *relation_ordinal,
                    )
                }
                ObligationSubject::Condition
                | ObligationSubject::LoopInvariant { .. }
                | ObligationSubject::AtomicExit { .. }
                | ObligationSubject::SourceProof => (path_text(&record.site), record.rule.id().to_owned(), 0),
            };
            Ok(ObligationKey {
                module: names.module.clone(),
                function: names.function.clone(),
                node,
                role,
                n,
            })
        })
        .collect()
}

/// The goal the record `record`, owed at `point`, poses: `Err` where it
/// cannot be formed, with why.
pub(crate) fn record_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    record: u32,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let function = walk.context.function;
    let Some(entry) = function.obligations.get(record as usize) else {
        return Err(StateFailure(format!("record {record} is not the function's")));
    };
    let site = entry.site.clone();
    match kind(function, entry) {
        RecordKind::IntegerDomain => domain_goal(walk, state, point, site, RecordKind::IntegerDomain),
        RecordKind::ConversionDomain => domain_goal(walk, state, point, site, RecordKind::ConversionDomain),
        RecordKind::Bounds => bounds_goal(walk, state, point, site),
        RecordKind::RelationBounds(RelationPlace::Requirement) => super::contracts::requirement_bounds(walk, state, point, entry),
        RecordKind::RangeFormation(conjunct) => range_goal(walk, state, point, site, conjunct),
        RecordKind::CallRequirement => super::contracts::requirement_goal(walk, state, point, entry),
        RecordKind::RelationBounds(_)
        | RecordKind::CertificateBounds
        | RecordKind::Postcondition
        | RecordKind::CarriedRequirement
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::AtomicExit
        | RecordKind::HeaderInvariant
        | RecordKind::LocalInvariant
        | RecordKind::RangeEndpoints
        | RecordKind::CallSeparation
        | RecordKind::ExchangeSeparation
        | RecordKind::ReferencePreservation
        | RecordKind::HeldSeparation
        | RecordKind::AtomicTargets
        | RecordKind::Condition => Ok(Err(Unsupported::NoInstruction)),
    }
}

/// The place an instruction reads, writes, moves, borrows or releases.
pub(crate) const fn place_of(instruction: &IrInstruction) -> Option<IrPlaceId> {
    match instruction {
        IrInstruction::Analysis(
            IrAnalysisInstruction::Read { place, .. }
            | IrAnalysisInstruction::Take { place, .. }
            | IrAnalysisInstruction::Write { place, .. }
            | IrAnalysisInstruction::Borrow { place, .. }
            | IrAnalysisInstruction::Release { place },
        ) => Some(*place),
        _ => None,
    }
}

/// The first exact row after `point` in its block whose operands are all
/// defined before it and that `claimed` leaves: the one a record of `kind`
/// owed at `point` guards, since it is owed after the row's operands and before
/// the row [OP-17].
pub(crate) fn guarded_row(state: &State<'_>, point: Point, kind: RecordKind, claimed: &dyn Fn(usize) -> bool) -> Option<usize> {
    let ir = state.form().blocks.get(point.block.index())?;
    ir.instructions.iter().enumerate().skip(point.index + 1).find_map(|(index, instruction)| {
        let IrInstruction::Define { operation, .. } = instruction else {
            return None;
        };
        let arguments = row_arguments(kind, operation)?;
        (arguments.iter().all(|argument| state.defined_before(*argument, point)) && !claimed(index)).then_some(index)
    })
}

/// The operands of the exact row `operation` is, where a record of `kind`
/// guards such a row.
fn row_arguments(kind: RecordKind, operation: &IrOperation) -> Option<&[IrValueId]> {
    match (kind, operation) {
        (RecordKind::IntegerDomain, IrOperation::Integer { operation, arguments, .. })
            if super::operations::integer_row(*operation).1 == super::operations::Mode::Exact =>
        {
            Some(arguments)
        }
        (RecordKind::ConversionDomain, IrOperation::NumericConversion { mode: IrConversionMode::Exact, value, .. }) => {
            Some(std::slice::from_ref(value))
        }
        _ => None,
    }
}

/// [OP-17] the domain of the row the record at `point` guards.
fn domain_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    site: NodePath,
    kind: RecordKind,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let block = point.block.index();
    let claimed = |index| walk.claimed.contains(&(block, index, usize::MAX, 0));
    let Some(index) = guarded_row(state, point, kind, &claimed) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    walk.claimed.insert((block, index, usize::MAX, 0));
    let Some(IrInstruction::Define { operation, .. }) = state.form().blocks.get(block).and_then(|ir| ir.instructions.get(index))
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let operands = row_arguments(kind, operation)
        .unwrap_or_default()
        .iter()
        .map(|argument| state.class(*argument))
        .collect::<Result<Vec<_>, _>>()?;
    let goal = match operation {
        IrOperation::Integer {
            operation,
            operand_type,
            ..
        } => {
            let Some(ty) = state.checked(*operand_type) else {
                return Ok(Err(Unsupported::NoValue(described("the operation's type"))));
            };
            integer_domain(*operation, ty, &operands)
        }
        IrOperation::NumericConversion {
            source_type,
            destination_type,
            ..
        } => {
            let (Some(source), Some(destination)) = (state.checked(*source_type), state.checked(*destination_type)) else {
                return Ok(Err(Unsupported::NoValue(described("the conversion's types"))));
            };
            operands
                .first()
                .map(|operand| conversion_domain(source, destination, *operand))
        }
        _ => None,
    };
    let Some(goal) = goal else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    Ok(Ok(Formed {
        kind,
        goal: Goal::relation(goal),
        guarded: Some((block, index)),
        site: Some(site),
        clause: None,
        relation: None,
        stated: None,
    }))
}

/// The first place after `point` with an unclaimed step `select` picks,
/// among the steps whose values are all defined before `point`, the one
/// whose values were defined last: the step whose operands the analysis
/// phase evaluated just before it owed the record.
fn claim_step(
    walk: &mut Walk<'_>,
    state: &State<'_>,
    point: Point,
    conjunct: u8,
    select: impl Fn(&IrStep) -> Option<Vec<IrValueId>>,
) -> Option<(usize, IrPlaceId, usize)> {
    let form = state.form();
    let block = point.block.index();
    let ir = form.blocks.get(block)?;
    for (index, instruction) in ir.instructions.iter().enumerate().skip(point.index + 1) {
        let Some(place) = place_of(instruction) else {
            continue;
        };
        let steps = &form.analysis.places.get(place.index())?.steps;
        let mut best: Option<(usize, i128)> = None;
        for (position, step) in steps.iter().enumerate() {
            let Some(values) = select(step) else {
                continue;
            };
            if !values.iter().all(|value| state.defined_before(*value, point))
                || walk.claimed.contains(&(block, index, position, conjunct))
            {
                continue;
            }
            let latest = values
                .iter()
                .map(|value| match state.definition(*value) {
                    Some((defined, Some(at))) if defined == block => i128::try_from(at).unwrap_or(i128::MAX),
                    _ => -1,
                })
                .max()
                .unwrap_or(-1);
            if best.is_none_or(|(_, held)| latest > held) {
                best = Some((position, latest));
            }
        }
        if let Some((position, _)) = best {
            walk.claimed.insert((block, index, position, conjunct));
            return Some((index, place, position));
        }
    }
    None
}

/// The value of the measure `measure` of the place's first `keep` steps at
/// `point`: a run reference's own where those steps are its referent.
fn prefix_measure(
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    keep: usize,
    measure: CheckedMeasure,
) -> Result<Option<crate::semantic::kernel::state::values::ValueId>, StateFailure> {
    if let Some(value) = state.referent_measure(point, place, keep, measure)? {
        return Ok(Some(value));
    }
    state.place_measure(point, place, keep, measure)
}

/// [OP-4] the bounds of the subscript the record guards: its offset lies
/// below the length of what it subscripts, a page's below the pages.
fn bounds_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    site: NodePath,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let Some((index, place, position)) = claim_step(walk, state, point, 0, |step| match step {
        IrStep::Index { offset, .. } | IrStep::Page(offset) => Some(vec![*offset]),
        _ => None,
    }) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let form = state.form();
    let (offset, measure) = match form.analysis.places.get(place.index()).and_then(|place| place.steps.get(position)) {
        Some(IrStep::Index { offset, .. }) => (*offset, CheckedMeasure::Length),
        Some(IrStep::Page(offset)) => (*offset, CheckedMeasure::Pages),
        _ => return Ok(Err(Unsupported::NoInstruction)),
    };
    let Some(length) = prefix_measure(state, point, place, position, measure)? else {
        return Ok(Err(Unsupported::NoValue(described("the length of the subscripted place"))));
    };
    let offset = state.class(offset)?;
    let goal = relation(&sum(&[(offset, 1)], 0), Written::Less, &sum(&[(length, 1)], 0));
    let later = form.analysis.places.get(place.index()).map_or(0, |place| {
        let after = place.steps.iter().skip(position + 1);
        after.filter(|step| matches!(step, IrStep::Index { .. } | IrStep::Page(_) | IrStep::Range { .. })).count()
    });
    let read = subscripted_read(walk, state, point, index, &site, later);
    let base = match &read {
        Some((_, base)) => Some(base.clone()),
        None => walk.context.names.bases.get(&site).cloned(),
    };
    if let Some(base) = base.filter(|_| measure == CheckedMeasure::Length) {
        name_length(walk, state, point, (place, position), length, &base)?;
    }
    let site = read.map_or(site, |(read, _)| read);
    Ok(Ok(Formed {
        kind: RecordKind::Bounds,
        goal: Goal::relation(goal),
        guarded: Some((point.block.index(), index)),
        site: Some(site),
        clause: None,
        relation: None,
        stated: None,
    }))
}

/// Keeps `base.len` as the text of `length`, the length of the place's first
/// `keep` steps at `point`, which no read of the body need give [DIAG-1].
fn name_length(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    (place, keep): (IrPlaceId, usize),
    length: crate::semantic::kernel::state::values::ValueId,
    base: &str,
) -> Result<(), StateFailure> {
    let measure = CheckedMeasure::Length;
    let text = format!("{base}.{}", measure.spelling());
    // A requirement writes the same text where the entry names the same
    // length by it.
    if let Some(entry) = payloads::entry_point(state)
        && prefix_measure(state, entry, place, keep, measure)? == Some(length)
        && payloads::place_named(walk, state, entry, place, keep, 0)?
    {
        walk.spelled.entry((length, entry)).or_insert_with(|| text.clone());
    }
    walk.spelled.entry((length, point)).or_insert(text);
    Ok(())
}

/// The read the subscript at `site` belongs to, as the writer wrote it, and
/// the subscripted place's spelling before the subscript, after which the
/// place the instruction `index` of `point`'s block reads writes `later`
/// others: the node of that instruction where its source text ends with the
/// subscript's own, and the subscript's otherwise. Its measure at `point` is the length the subscript is
/// bounded by, which no read of the body need give.
fn subscripted_read(
    walk: &Walk<'_>,
    state: &State<'_>,
    point: Point,
    index: usize,
    site: &NodePath,
    later: usize,
) -> Option<(NodePath, String)> {
    let form = state.form();
    let text = |path: &NodePath| {
        let node = form.analysis.nodes.iter().position(|node| node == path)?;
        walk.context.names.nodes.get(node).cloned().flatten()
    };
    let node = form.blocks.get(point.block.index())?.origins.get(index)?.node;
    let read = form.analysis.nodes.get(node.index())?.clone();
    let (whole, subscript) = (text(&read)?, text(site)?);
    if read == *site {
        return None;
    }
    if let Some(base) = whole.strip_suffix(subscript.as_str()) {
        let base = base.trim_end();
        return (!base.is_empty()).then(|| (read, base.to_owned()));
    }
    range_text::subscripted_base(&whole, &subscript, later).map(|base| (site.clone(), base.to_owned()))
}

/// [REF-4] one conjunct of the range formation the record guards: `lo <=
/// hi`, or `hi` at most the length of what it selects from.
fn range_goal(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    site: NodePath,
    conjunct: u8,
) -> Result<Result<Formed, Unsupported>, StateFailure> {
    let Some((index, place, position)) = claim_step(walk, state, point, conjunct, |step| match step {
        IrStep::Range { start, end } => Some(vec![*start, *end]),
        _ => None,
    }) else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let form = state.form();
    let Some(IrStep::Range { start, end }) = form
        .analysis
        .places
        .get(place.index())
        .and_then(|place| place.steps.get(position))
    else {
        return Ok(Err(Unsupported::NoInstruction));
    };
    let (start, end) = (state.class(*start)?, state.class(*end)?);
    let goal = if conjunct == 0 {
        relation(&sum(&[(start, 1)], 0), Written::LessEqual, &sum(&[(end, 1)], 0))
    } else {
        let Some(length) = prefix_measure(state, point, place, position, CheckedMeasure::Length)? else {
            return Ok(Err(Unsupported::NoValue(described("the length of the place the range selects from"))));
        };
        if let Some(base) = walk.context.names.bases.get(&site).cloned() {
            name_length(walk, state, point, (place, position), length, &base)?;
        }
        relation(&sum(&[(end, 1)], 0), Written::LessEqual, &sum(&[(length, 1)], 0))
    };
    Ok(Ok(Formed {
        kind: RecordKind::RangeFormation(conjunct),
        goal: Goal::relation(goal),
        guarded: Some((point.block.index(), index)),
        site: Some(site),
        clause: None,
        relation: None,
        stated: None,
    }))
}
