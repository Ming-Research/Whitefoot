//! The obligations the shared records of a function leave out, each formed as
//! a record of the new checker's own before the walk starts: a clause the
//! active formation has no record of, at every place it is owed, and each
//! invariant a type carries at every position that owes it [REL-3, INV-2].
//!
//! They are formed from the checked function, its analysis phase and the
//! contract table, and never from what the walk meets (decision
//! `draft-only-obligations-come-from-one-table`). The walk then only answers
//! them: one it passes over stays unanswered, and a goal it poses of none is
//! a defect of the checker, so neither leaves a function accepted.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::contracts::{Contract, next_call, unrecorded_requirements};
use super::obligations::{self, ExitRecords, OwnKind, RecordKind};
use super::{Context, Drafted, Unsupported};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConversionMode, IrInstruction, IrOperation, IrProof, IrRegionId, IrTerminator,
};
use crate::semantic::RelationPlace;
use crate::semantic::kernel::invariant::boundary;
use crate::semantic::kernel::invariant::identity::{CarriedIdentity, Position};
use crate::semantic::kernel::invariant::limit::{CarriedSet, Owner};
use crate::semantic::kernel::invariant::positions;
use crate::semantic::kernel::relation::{Formed as FormedRelation, Selection};
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::CheckedLoopId;
use crate::semantic::obligations::ObligationSubject;

/// Which obligation of a point a record is.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct OwnKey {
    /// Where the walk judges it.
    pub(crate) point: Point,
    /// The node the clause is formed from, or the operation's own.
    pub(crate) clause: NodePath,
    /// Which read of the clause owes it, by its place among them.
    pub(crate) read: Option<usize>,
    /// Which carried invariant it is, and at an edge that leaves an atomic
    /// block that statement's region.
    pub(crate) carried: Option<(CarriedIdentity, Option<IrRegionId>)>,
}

impl OwnKey {
    /// The clause at `clause` itself, owed at `point`.
    pub(crate) fn clause(point: Point, clause: &NodePath) -> Self {
        Self { point, clause: clause.clone(), read: None, carried: None }
    }

    /// The read of that clause at the place `read` among its reads.
    pub(crate) fn read(point: Point, clause: &NodePath, read: usize) -> Self {
        Self { read: Some(read), ..Self::clause(point, clause) }
    }
}

/// One obligation with no shared record.
#[derive(Clone, Debug)]
pub(crate) struct OwnRecord {
    pub(crate) kind: OwnKind,
    pub(crate) key: OwnKey,
    /// The construct that owes it, or the subscript whose bound it is.
    pub(crate) site: NodePath,
}

/// The own records of one function.
#[derive(Default)]
pub(crate) struct Own {
    pub(crate) records: Vec<OwnRecord>,
    by_key: HashMap<OwnKey, usize>,
    by_point: HashMap<Point, Vec<usize>>,
}

/// The records alone: the two indexes are of their keys, and list them in no
/// order of their own.
impl std::fmt::Debug for Own {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_list().entries(&self.records).finish()
    }
}

/// What the walk gave of one own record.
#[derive(Clone, Debug, Default)]
pub(crate) enum OwnSlot {
    /// No answer, and why the walk could not form or judge the goal; with no
    /// reason, the walk never posed it.
    #[default]
    Missing,
    Unanswered(Unsupported),
    Judged(Box<Drafted>),
    /// The exit returns a variant other than the clause's route.
    NotSelected,
    /// A map's key, which selects an entry and owes no bound [TYPE-12].
    Unowed,
}

impl Own {
    /// The record of `key`.
    pub(crate) fn find(&self, key: &OwnKey) -> Option<usize> {
        self.by_key.get(key).copied()
    }

    /// The records owed at `point`.
    pub(crate) fn at(&self, point: Point) -> impl Iterator<Item = (usize, &OwnRecord)> {
        self.by_point.get(&point).into_iter().flatten().map(|index| (*index, &self.records[*index]))
    }

    /// Every obligation of the context's function that has no shared record,
    /// owed at a point some path reaches.
    pub(crate) fn of(state: &State<'_>, context: &Context<'_>) -> Result<Arc<Self>, StateFailure> {
        let mut own = Self::default();
        let covered = Covered::of(state, context);
        let exits = ExitRecords::of(state, context.function)?;
        let edges = boundary::edges(state, context.function)?;
        for (position, block) in state.order().to_vec().into_iter().enumerate() {
            let id = IrBlockId::from_index(block).ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
            let form = state.form();
            let Some(ir) = form.blocks.get(block) else {
                continue;
            };
            if position == 0 {
                own.entry(state, context, block)?;
            }
            if let Some(inputs) = form.analysis.loops.get(&id.0) {
                let points = state
                    .arm_edges(id)
                    .into_iter()
                    .map(|edge| edge.from)
                    .chain(inputs.next.iter().map(|(from, _)| *from).filter(|from| state.reachable(*from)))
                    .map(|from| state.end(from))
                    .collect::<Vec<_>>();
                own.header(context, inputs.id, &points)?;
            }
            for (index, instruction) in ir.instructions.iter().enumerate() {
                let point = Point { block: id, index };
                match instruction {
                    IrInstruction::Define { operation, .. } => own.row(state, &covered, point, operation)?,
                    IrInstruction::Analysis(instruction) => {
                        own.instruction(state, context, &covered, &exits, point, instruction)?;
                        own.construct(state, context, point, instruction)?;
                    }
                    _ => {}
                }
            }
            if matches!(ir.terminator, IrTerminator::Return { .. }) {
                own.exit(state, context, state.end(id))?;
            }
        }
        own.atomic_edges(state, context, &edges)?;
        Ok(Arc::new(own))
    }

    fn add(&mut self, kind: OwnKind, key: OwnKey, site: NodePath) -> Result<(), StateFailure> {
        let index = self.records.len();
        if self.by_key.insert(key.clone(), index).is_some() {
            return Err(StateFailure(format!("two obligations of the checker's own share the identity {key:?}")));
        }
        self.by_point.entry(key.point).or_default().push(index);
        self.records.push(OwnRecord { kind, key, site });
        Ok(())
    }

    /// The bound of each selection of `contract`'s relation, owed at `point`.
    /// The clause goes by `clause`, which its instance goes by too.
    fn reads(&mut self, kind: OwnKind, point: Point, (clause, contract): (&NodePath, &Contract)) -> Result<(), StateFailure> {
        for (read, selection) in contract.selections().into_iter().enumerate() {
            self.add(kind, OwnKey::read(point, clause, read), selected(selection).clone())?;
        }
        Ok(())
    }

    /// What the function's own requirements with no shared record read, owed
    /// where each starts to hold [REL-4]. At a binding the declarations the
    /// requirements are written in owe it instead.
    fn entry(&mut self, state: &State<'_>, context: &Context<'_>, block: usize) -> Result<(), StateFailure> {
        if !context.contracts.owes_entry_reads() {
            return Ok(());
        }
        let Some(ir) = state.form().blocks.get(block) else {
            return Ok(());
        };
        for (index, contract) in unrecorded_requirements(context, state, ir) {
            let point = Point::at(block, index.min(ir.instructions.len()))?;
            match &contract.formed {
                Ok(FormedRelation::Plain(_)) => self.reads(OwnKind::MovedRequirementReads, point, (&contract.node, contract))?,
                Ok(FormedRelation::Forall(clause)) if clause.endpoints.iter().any(|endpoint| !endpoint.checks.is_empty()) => {
                    self.add(OwnKind::RangeEndpoints, OwnKey::clause(point, &contract.node), contract.node.clone())?;
                }
                Ok(FormedRelation::Forall(_)) | Err(_) => {}
            }
        }
        Ok(())
    }

    /// The header invariants of the loop `id` with no shared record, owed at
    /// each of `inputs` after what each reads [STATE-5].
    fn header(
        &mut self,
        context: &Context<'_>,
        id: CheckedLoopId,
        inputs: &[Point],
    ) -> Result<(), StateFailure> {
        let function = context.function;
        let Some(counted) = function.range_facts.loops.get(&id) else {
            return Ok(());
        };
        let clauses = counted.invariants.iter().map(|clause| (&clause.node, OwnKind::RangeHeaderInvariant));
        let moved = counted.moved.iter().map(|node| (node, OwnKind::MovedHeaderInvariant));
        for (node, kind) in clauses.chain(moved) {
            let relation = context.contracts.header_invariant(function.id, node).map(|contract| (contract, &contract.formed));
            for point in inputs {
                let mut kind = kind;
                match relation {
                    Some((contract, Ok(FormedRelation::Plain(_)))) => {
                        self.reads(OwnKind::MovedHeaderReads, *point, (node, contract))?;
                        kind = OwnKind::MovedHeaderInvariant;
                    }
                    Some((_, Ok(FormedRelation::Forall(_)))) => kind = OwnKind::RangeHeaderInvariant,
                    Some((_, Err(_))) | None => {}
                }
                self.add(kind, OwnKey::clause(*point, node), node.clone())?;
            }
        }
        Ok(())
    }

    /// The domain of the exact row at `point` no shared record guards
    /// [OP-17].
    fn row(&mut self, state: &State<'_>, covered: &Covered<'_>, point: Point, operation: &IrOperation) -> Result<(), StateFailure> {
        let kind = match operation {
            IrOperation::Integer { operation, .. }
                if super::operations::integer_row(*operation).1 == super::operations::Mode::Exact =>
            {
                OwnKind::IntegerDomain
            }
            IrOperation::NumericConversion { mode: IrConversionMode::Exact, .. } => OwnKind::ConversionDomain,
            _ => return Ok(()),
        };
        if covered.rows.contains(&(point.block.index(), point.index)) {
            return Ok(());
        }
        let site = site(state, point)?;
        self.add(kind, OwnKey::clause(point, &site), site)
    }

    /// What a call, a local invariant's record and a written postcondition's
    /// owe at `point` with no shared record.
    fn instruction(
        &mut self,
        state: &State<'_>,
        context: &Context<'_>,
        covered: &Covered<'_>,
        exits: &ExitRecords,
        point: Point,
        instruction: &IrAnalysisInstruction,
    ) -> Result<(), StateFailure> {
        let (function, contracts) = (context.function, context.contracts);
        match instruction {
            IrAnalysisInstruction::Call { call, .. } | IrAnalysisInstruction::ContextStart { call, .. } => {
                let Some(of) = call.judged_by() else {
                    return Ok(());
                };
                let recorded = covered.calls.get(&(point.block.index(), point.index));
                for contract in contracts.requirements(of) {
                    if contract.recorded() && recorded.is_some_and(|clauses| clauses.contains(&contract.node)) {
                        continue;
                    }
                    let kind = match (contract.range, contract.moved) {
                        (true, _) => OwnKind::RangeRequirement,
                        (false, true) => OwnKind::MovedRequirement,
                        (false, false) => OwnKind::CallRequirement,
                    };
                    self.add(kind, OwnKey::clause(point, &contract.node), site(state, point)?)?;
                }
                Ok(())
            }
            IrAnalysisInstruction::Proof(IrProof::Obligation { record }) => {
                let local = function
                    .obligations
                    .get(*record as usize)
                    .filter(|entry| obligations::kind(function, entry) == RecordKind::LocalInvariant)
                    .and_then(|entry| contracts.local_invariant(function.id, &entry.site))
                    .filter(|contract| contract.moved && contract.formed.is_ok());
                match local {
                    Some(contract) => self.reads(OwnKind::MovedLocalReads, point, (&contract.node, contract)),
                    None => Ok(()),
                }
            }
            IrAnalysisInstruction::Proof(IrProof::Postcondition { record, .. }) => {
                let written = obligations::postcondition(function, *record).filter(|written| !written.selector.generated);
                let Some(contract) = written.and_then(|written| contracts.postcondition(function.id, &written.selector.block)) else {
                    return Ok(());
                };
                if !matches!(contract.formed, Ok(FormedRelation::Plain(_))) {
                    return Ok(());
                }
                let recorded = exits.reads_at(state, function, point, *record);
                for (read, subscript) in contract.subscripts.iter().enumerate() {
                    let has = |read: &u32| function.obligations.get(*read as usize).is_some_and(|entry| entry.site == subscript.node);
                    if !recorded.iter().any(has) {
                        let key = OwnKey::read(point, &contract.node, read);
                        self.add(OwnKind::PostconditionReads, key, subscript.node.clone())?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// The invariants the values at the positions of the construct at `point`
    /// carry; an atomic statement's are owed where its block is left.
    fn construct(
        &mut self,
        state: &State<'_>,
        context: &Context<'_>,
        point: Point,
        instruction: &IrAnalysisInstruction,
    ) -> Result<(), StateFailure> {
        for (position, owner, _) in positions::at_construct(state.form(), state.types(), &|id| state.callee(id), instruction) {
            if !matches!(position, Position::Target(_)) {
                self.carried(state, context, (point, None), (position, owner), &site(state, point)?)?;
            }
        }
        Ok(())
    }

    /// The postconditions of the function with no shared record, each after
    /// what it reads, and the invariants its results and written referents
    /// carry, owed at the exit `end` [REL-6].
    fn exit(&mut self, state: &State<'_>, context: &Context<'_>, end: Point) -> Result<(), StateFailure> {
        let function = context.function;
        let statement = obligations::exit_statement(state, end);
        for contract in context.contracts.postconditions(function.id).iter().filter(|contract| !contract.recorded()) {
            if matches!(contract.formed, Ok(FormedRelation::Plain(_))) {
                self.reads(OwnKind::MovedPostconditionReads, end, (&contract.node, contract))?;
            }
            let kind = if contract.moved { OwnKind::MovedPostcondition } else { OwnKind::RangePostcondition };
            self.add(kind, OwnKey::clause(end, &contract.node), statement.unwrap_or(&contract.node).clone())?;
        }
        if context.names.supplied.contains(&function.id) {
            return Ok(());
        }
        let leaves = boundary::leaving(state, end);
        let Some(site) = leaves.as_ref().or(statement) else {
            return Err(StateFailure("an exit has no statement".to_owned()));
        };
        for (position, owner) in positions::at_exit(state.types(), function, state.callee(function.id)) {
            self.carried(state, context, (end, None), (position, owner), site)?;
        }
        Ok(())
    }

    /// The invariants the state of each atomic statement carries, owed at
    /// every edge that leaves its block [SHARE-2].
    fn atomic_edges(&mut self, state: &State<'_>, context: &Context<'_>, edges: &[boundary::Edge]) -> Result<(), StateFailure> {
        if edges.is_empty() {
            return Ok(());
        }
        let form = state.form();
        let mut held = Vec::new();
        for block in state.order() {
            let ir = &form.blocks[*block];
            for (instruction, origin) in ir.instructions.iter().zip(&ir.origins) {
                if let IrInstruction::Analysis(hold @ IrAnalysisInstruction::Hold { .. }) = instruction {
                    let targets = positions::at_construct(form, state.types(), &|id| state.callee(id), hold);
                    held.extend(targets.into_iter().map(|(position, owner, _)| (origin.statement, position, owner)));
                }
            }
        }
        for edge in edges.iter().filter(|edge| state.reachable(edge.point.block)) {
            for (atomic, position, owner) in &held {
                if *atomic == edge.atomic {
                    self.carried(state, context, (edge.point, Some(edge.atomic)), (*position, *owner), &edge.leaves)?;
                }
            }
        }
        Ok(())
    }

    /// Each invariant `owner` carries at `position`, owed at `point`.
    fn carried(
        &mut self,
        state: &State<'_>,
        context: &Context<'_>,
        (point, atomic): (Point, Option<IrRegionId>),
        (position, owner): (Position, Owner),
        site: &NodePath,
    ) -> Result<(), StateFailure> {
        let set = context.contracts.carried(owner, state.types());
        let CarriedSet::Within(carried) = &*set else {
            // The limit is judged at each position before any source is formed.
            return Err(StateFailure("a type at a position is over INV-2's limit".to_owned()));
        };
        for carried in carried {
            let identity = CarriedIdentity { position, path: carried.path.clone(), ordinal: carried.ordinal };
            let key = OwnKey {
                carried: Some((identity, atomic)),
                ..OwnKey::clause(point, &carried.invariant.node)
            };
            self.add(OwnKind::CarriedInvariant, key, site.clone())?;
        }
        Ok(())
    }
}

/// The source node of the instruction at `point`.
fn site(state: &State<'_>, point: Point) -> Result<NodePath, StateFailure> {
    state.site(point).ok_or_else(|| StateFailure("an instruction that owes a clause has no node".to_owned()))
}

/// The node a selection is written at.
pub(crate) const fn selected(selection: Selection<'_>) -> &NodePath {
    match selection {
        Selection::Subscript(subscript) => &subscript.node,
        Selection::Payload(payload) => &payload.node,
    }
}

/// What the shared records cover: the calls' written requirements, by the
/// clause, and the exact rows, each by its block and index.
struct Covered<'f> {
    calls: HashMap<(usize, usize), HashSet<&'f NodePath>>,
    rows: HashSet<(usize, usize)>,
}

impl<'f> Covered<'f> {
    fn of(state: &State<'_>, context: &Context<'f>) -> Self {
        let function = context.function;
        let mut covered = Self { calls: HashMap::new(), rows: HashSet::new() };
        for block in state.order() {
            let Some(ir) = state.form().blocks.get(*block) else {
                continue;
            };
            for (index, instruction) in ir.instructions.iter().enumerate() {
                let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record })) = instruction else {
                    continue;
                };
                let (Some(entry), Ok(point)) = (function.obligations.get(*record as usize), Point::at(*block, index)) else {
                    continue;
                };
                match (obligations::kind(function, entry), &entry.subject) {
                    (kind @ (RecordKind::IntegerDomain | RecordKind::ConversionDomain), _) => {
                        if let Some(row) = obligations::guarded_row(state, point, kind, &|row| covered.rows.contains(&(*block, row))) {
                            covered.rows.insert((*block, row));
                        }
                    }
                    (RecordKind::CallRequirement, ObligationSubject::CallRequirement { requires_clause, .. }) => {
                        if let Some((index, _, call)) = next_call(state, point)
                            && let Some(of) = call.judged_by()
                            && let Some(contract) = context.contracts.requirement(of, requires_clause)
                        {
                            covered.calls.entry((*block, index)).or_default().insert(&contract.node);
                        }
                    }
                    _ => {}
                }
            }
        }
        covered
    }
}

/// The kind of record the goal of an own record stands for and the place the
/// clause is written in; `None` for a kind the shared records cover, of which
/// the checked function should have one.
pub(crate) const fn stands_for(kind: OwnKind, carried: Option<Position>) -> Option<(RecordKind, RelationPlace)> {
    Some(match kind {
        OwnKind::CarriedInvariant => match carried {
            Some(position) => (position.kind(), RelationPlace::TypeInvariant),
            None => return None,
        },
        OwnKind::RangeRequirement | OwnKind::MovedRequirement => (RecordKind::CallRequirement, RelationPlace::Requirement),
        OwnKind::RangeEndpoints => (RecordKind::RangeEndpoints, RelationPlace::Requirement),
        OwnKind::RangeHeaderInvariant | OwnKind::MovedHeaderInvariant => {
            (RecordKind::HeaderInvariant, RelationPlace::LoopHeaderInvariant)
        }
        OwnKind::RangePostcondition | OwnKind::MovedPostcondition => (RecordKind::Postcondition, RelationPlace::Postcondition),
        OwnKind::MovedRequirementReads => {
            (RecordKind::RelationBounds(RelationPlace::Requirement), RelationPlace::Requirement)
        }
        OwnKind::MovedHeaderReads => (
            RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant),
            RelationPlace::LoopHeaderInvariant,
        ),
        OwnKind::MovedLocalReads => {
            (RecordKind::RelationBounds(RelationPlace::LocalInvariant), RelationPlace::LocalInvariant)
        }
        OwnKind::MovedPostconditionReads => {
            (RecordKind::RelationBounds(RelationPlace::Postcondition), RelationPlace::Postcondition)
        }
        OwnKind::PostconditionReads | OwnKind::IntegerDomain | OwnKind::ConversionDomain | OwnKind::CallRequirement => {
            return None;
        }
    })
}

/// A test's withholding of the answers of one kind of record from what reads
/// them, and its leaving a clause not judged.
#[cfg(test)]
pub(crate) mod withheld {
    use std::cell::Cell;

    use crate::NodePath;
    pub(crate) use crate::semantic::kernel::sources::obligations::OwnKind;
    use crate::semantic::kernel::sources::obligations::{RecordKind, kind};
    use crate::semantic::kernel::sources::{Gap, OwnSlot, Slot, Sources, Unsupported};
    use crate::semantic::model::CheckedFunction;

    thread_local! {
        static KIND: Cell<Option<OwnKind>> = const { Cell::new(None) };
        static UNJUDGED: Cell<Option<&'static str>> = const { Cell::new(None) };
    }

    /// Whether the answers of `kind` are withheld on this thread.
    pub(in crate::semantic::kernel::sources) fn is(kind: OwnKind) -> bool {
        KIND.get() == Some(kind)
    }

    /// `run`'s result with each answer to a record of `kind` withheld from
    /// what this thread reads.
    pub(crate) fn withholding<T>(kind: OwnKind, run: impl FnOnce() -> T) -> T {
        let before = KIND.replace(Some(kind));
        let result = run();
        KIND.set(before);
        result
    }

    /// `run`'s result where the checker judges no local invariant and no
    /// record of its own whose clause has `text` in it, as it would leave one
    /// its derivation does not express.
    pub(crate) fn unjudging<T>(text: &'static str, run: impl FnOnce() -> T) -> T {
        let before = UNJUDGED.replace(Some(text));
        let result = run();
        UNJUDGED.set(before);
        result
    }

    /// Takes from `sources`, of `function`, the answers [`unjudging`] says
    /// the checker does not give on this thread; `spelling` writes a clause.
    pub(crate) fn unjudge(function: &CheckedFunction, sources: &mut Sources, spelling: impl Fn(&NodePath) -> String) {
        let Some(text) = UNJUDGED.get() else {
            return;
        };
        for (index, record) in function.obligations.iter().enumerate() {
            if kind(function, record) == RecordKind::LocalInvariant && spelling(&record.site).contains(text) {
                sources.answers[index] = Slot::Unanswered;
                sources.unanswered.push((u32::try_from(index).expect("a record's number"), Unsupported::RangeClause));
            }
        }
        for (record, slot) in sources.own.records.iter().zip(&mut sources.own_answers) {
            if spelling(&record.key.clause).contains(text) {
                *slot = OwnSlot::Unanswered(Unsupported::RangeClause);
                let at = Some(record.key.clause.clone());
                sources.unformed.push(Gap { why: Unsupported::RangeClause, at, fact: false });
            }
        }
    }
}
