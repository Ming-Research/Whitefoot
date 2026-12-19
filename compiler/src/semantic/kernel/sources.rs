//! C4, the fact sources [STATE-2]: one walk of a function's analysis phase in
//! program order that adds each source's facts to the state as it reaches
//! them, and answers each obligation record of the checker from the goal it
//! forms over the state's values, judged once by the one derivation.
//!
//! The walk visits the reachable blocks in reverse postorder, each block's
//! instructions in order, then its terminator's edges. Before a step it asks
//! the derivation at the point before the step; after it, it adds the step's
//! facts at the next point, and each edge's facts on that edge. A source
//! whose value the state does not name adds nothing, and an obligation whose
//! goal cannot be formed is listed with why: an unsupported stop, never one
//! passed over (decision `unimplemented-source-stops-as-unsupported`).
//!
//! Each obligation is answered by the record the checker formed for it
//! (decision `every-obligation-is-a-checker-record`); a goal the walk reaches
//! with no record is listed, and only the kinds of
//! [`obligations::DRAFT_ONLY_KINDS`] may stand there (decision
//! `draft-only-obligations-come-from-one-table`).

#[cfg(test)]
pub(crate) mod audit;
pub(crate) mod branches;
pub(crate) mod contracts;
pub(crate) mod derivation;
pub(crate) mod loops;
pub(crate) mod measures;
pub(crate) mod obligations;
pub(crate) mod operations;
pub(crate) mod payloads;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};

use super::relation::{RangeClause, Read, Relation};
use super::state::facts::{ClauseRoots, Fact};
use super::state::values::ValueId;
use super::state::{EdgeId, Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConversionMode, IrInstruction, IrOperation, IrProof, IrTerminator,
    IrValueId,
};
use crate::semantic::model::{CheckedConstant, CheckedFunction, CheckedType, FunctionId};
use contracts::ContractTable;
use super::derive::Outcome;
use super::invariant;
use derivation::Derivation;
use obligations::{DraftKind, ObligationKey, RecordKind};
use operations::{IntegerStep, Mode};
use payloads::{Origin, Payload};

/// What a goal claims.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Claim {
    /// A relation over values [REL-1].
    Relation(Relation<ValueId>),
    /// A range clause whose reads are read at `at`, a root in `roots` read
    /// at a version standing for its value at that version, as
    /// [`Fact::Clause`] reads one.
    Clause {
        clause: RangeClause<Read>,
        at: Point,
        roots: ClauseRoots,
    },
}

/// One goal the derivation judges [DER-1]: the claim, where every fact of
/// `assuming` holds as well as the state's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Goal {
    pub(crate) claim: Claim,
    pub(crate) assuming: Vec<Fact>,
}

impl Goal {
    pub(crate) const fn relation(relation: Relation<ValueId>) -> Self {
        Self {
            claim: Claim::Relation(relation),
            assuming: Vec::new(),
        }
    }
}

/// One goal judged: its outcome and, where it is not proved, the payload a
/// rejection would carry.
#[derive(Clone, Debug)]
pub(crate) struct Answer {
    pub(crate) goal: Goal,
    pub(crate) outcome: Outcome,
    pub(crate) payload: Option<Payload>,
}

/// A postcondition record's answer at one exit [REL-6].
#[derive(Clone, Debug)]
pub(crate) enum ExitAnswer {
    Judged { point: Point, answer: Box<Answer> },
    /// The exit returns a variant other than the clause's route.
    NotSelected { point: Point },
}

impl ExitAnswer {
    pub(crate) const fn point(&self) -> Point {
        match self {
            Self::Judged { point, .. } | Self::NotSelected { point } => *point,
        }
    }
}

/// One record's answer.
#[derive(Clone, Debug)]
pub(crate) enum Slot {
    /// Not answered yet; at the end, the record is listed in
    /// [`Sources::unanswered`].
    Unanswered,
    /// A record of a kind another block answers.
    Other,
    One(Box<Answer>),
    /// A postcondition record's answers, one per exit, in source order.
    Exits(Vec<ExitAnswer>),
    /// A loop header invariant's answers, one per input of its header: the
    /// base input's first, then each next-header input's as the walk
    /// reaches it [STATE-5].
    Inputs(Vec<(Point, Answer)>),
}

/// Why a record of this block's kinds is not answered: a compiler limit,
/// never a property of the program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Unsupported {
    /// A read the state names no value for, described.
    NoValue(String),
    /// No instruction after the record is the one it guards, as for a
    /// record the analysis phase places at entry because no instruction of
    /// the body reaches its site.
    NoInstruction,
    /// The contract has no formed relation for the clause.
    NoContract,
    /// The clause's relation was not formed: why.
    Unformed(String),
    /// The goal's relation does not fit i128.
    OverI128,
    /// No reachable block holds the record's instruction.
    Unreached,
    /// A call through a function-kind formal, whose contract is the
    /// formal's, which the contract table does not hold.
    FormalContract,
    /// A local invariant not derived without its written certificate,
    /// whose steps the certificate block judges over the one derivation,
    /// which the walk's derivation reaches once item #796 answers it by
    /// that derivation [PRF-1].
    Certificate,
    /// A type invariant owed at an edge that leaves an atomic block, which
    /// item #477 models [SHARE-2].
    AtomicExit,
}

/// A goal the walk formed with no checker record.
#[derive(Clone, Debug)]
pub(crate) struct Drafted {
    pub(crate) kind: DraftKind,
    pub(crate) point: Point,
    pub(crate) answer: Answer,
}

/// What the walk gives of one function.
#[derive(Clone, Debug, Default)]
pub(crate) struct Sources {
    /// One slot per record of the function, in record order.
    pub(crate) answers: Vec<Slot>,
    /// One key per record, in record order.
    pub(crate) keys: Vec<ObligationKey>,
    /// Each record of this block's kinds left unanswered, or with an exit
    /// unanswered, with why.
    pub(crate) unanswered: Vec<(u32, Unsupported)>,
    /// Each goal of this block's kinds the walk reached with no record.
    pub(crate) unrecorded: Vec<Drafted>,
    /// Each draft-only goal the walk formed [`obligations::DRAFT_ONLY_KINDS`].
    pub(crate) draft_only: Vec<Drafted>,
    /// Each postcondition record no exit selects [REL-5].
    pub(crate) unselected: Vec<u32>,
    /// Each fact a source could not form, a weaker state, and each goal
    /// owed with no record that the walk could not form or does not judge
    /// yet, with why.
    pub(crate) unformed: Vec<Unsupported>,
}

/// The source text keys and payloads name things by, and what the walk
/// reads of the callees beside their rows.
#[derive(Clone, Debug, Default)]
pub(crate) struct Names {
    /// The module source of the function.
    pub(crate) module: String,
    /// The function instance.
    pub(crate) function: String,
    /// Other functions' names, as a call requirement's key names its callee.
    pub(crate) functions: HashMap<FunctionId, String>,
    /// The source text of each node of the analysis phase, by node id.
    pub(crate) nodes: Vec<Option<String>>,
    /// The callees whose definitions the build supplies [SCOPE-3], which
    /// give no postcondition a body proves [REL-3].
    pub(crate) supplied: HashSet<FunctionId>,
}

/// What the walk reads beside the state.
pub(crate) struct Context<'c> {
    pub(crate) function: &'c CheckedFunction,
    pub(crate) contracts: &'c ContractTable,
    pub(crate) constants: &'c [CheckedConstant],
    pub(crate) names: &'c Names,
}

/// The fact sources of one function, judged under `derivation`.
pub(crate) fn form(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
) -> Result<Sources, StateFailure> {
    Walk::new(state, context)?.run(state, derivation)
}

#[cfg(test)]
pub(crate) fn form_for_wait_restoration(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
) -> Result<Sources, StateFailure> {
    let mut walk = Walk::new(state, context)?;
    walk.atomic_guard_facts = true;
    walk.run(state, derivation)
}

/// The spelling of `value` at `point` once the walk has gone over the
/// function, as a payload would spell it.
#[cfg(test)]
pub(crate) fn spelling(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
    point: Point,
    value: ValueId,
) -> Result<String, StateFailure> {
    let walk = walked(state, derivation, context)?;
    payloads::spell(&walk, state, point, value)
}

/// The spelling of `relation` at `point` once the walk has gone over the
/// function, as a payload would spell it.
#[cfg(test)]
pub(crate) fn relation_spelling(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
    point: Point,
    relation: &Relation<ValueId>,
) -> Result<String, StateFailure> {
    let walk = walked(state, derivation, context)?;
    payloads::spell_relation(&walk, state, point, relation)
}

/// The walk once it has gone over the function.
#[cfg(test)]
fn walked<'c>(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &'c Context<'c>,
) -> Result<Walk<'c>, StateFailure> {
    let mut walk = Walk::new(state, context)?;
    for block in state.order().to_vec() {
        walk.block(state, derivation, block)?;
    }
    Ok(walk)
}

/// The walk's own state.
pub(crate) struct Walk<'c> {
    pub(crate) context: &'c Context<'c>,
    pub(crate) sources: Sources,
    /// Each judged record's outcome, by the instruction it guards.
    pub(crate) guards: HashMap<(usize, usize), Vec<(RecordKind, Outcome)>>,
    /// The place steps a record has claimed: block, instruction, step and
    /// conjunct.
    pub(crate) claimed: HashSet<(usize, usize, usize, u8)>,
    /// How many exits owe each postcondition record.
    exits: HashMap<u32, usize>,
    /// Why a record of this block's kinds stopped.
    stops: HashMap<u32, Unsupported>,
    /// Where each value a read or an operation gave comes from, in walk
    /// order.
    pub(crate) origins: HashMap<ValueId, Vec<Origin>>,
    /// The operands' intervals of each checked row's result, read in the
    /// state before its step [OP-17], whose `Ok` edge reads them; the hull
    /// of each step's where several steps give the one value.
    pub(crate) checked: HashMap<ValueId, Vec<Option<(i128, i128)>>>,
    /// The carried invariants a record answered at a site: the site's block
    /// and index, and the invariant's position in the site's list
    /// [`invariant::boundary`].
    pub(crate) carried: HashSet<(usize, usize, usize)>,
    /// Pending batches keyed by the last input block the walk visits [STATE-5].
    pub(crate) batches: HashMap<usize, Vec<invariant::header::Batch>>,
    #[cfg(test)]
    atomic_guard_facts: bool,
}

impl<'c> Walk<'c> {
    fn run(mut self, state: &mut State<'_>, derivation: &mut dyn Derivation) -> Result<Sources, StateFailure> {
        for block in state.order().to_vec() {
            self.block(state, derivation, block)?;
        }
        self.finish(state)
    }

    fn new(state: &State<'_>, context: &'c Context<'c>) -> Result<Self, StateFailure> {
        let function = context.function;
        // A record owes an answer at each reachable exit, the exits the walk
        // visits.
        let mut exits: HashMap<u32, usize> = HashMap::new();
        for (index, block) in state.form().blocks.iter().enumerate() {
            let id = IrBlockId::from_index(index).ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
            if !state.reachable(id) {
                continue;
            }
            for instruction in &block.instructions {
                if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Postcondition { record, .. })) =
                    instruction
                {
                    *exits.entry(*record).or_default() += 1;
                }
            }
        }
        let answers = function
            .obligations
            .iter()
            .map(|record| match obligations::kind(function, record) {
                RecordKind::Other => Slot::Other,
                RecordKind::Postcondition | RecordKind::CarriedPostcondition => Slot::Exits(Vec::new()),
                _ => Slot::Unanswered,
            })
            .collect();
        Ok(Self {
            context,
            sources: Sources {
                answers,
                keys: obligations::keys(context)?,
                ..Sources::default()
            },
            guards: HashMap::new(),
            claimed: HashSet::new(),
            exits,
            stops: HashMap::new(),
            origins: HashMap::new(),
            checked: HashMap::new(),
            carried: HashSet::new(),
            batches: HashMap::new(),
            #[cfg(test)]
            atomic_guard_facts: false,
        })
    }

    fn block(&mut self, state: &mut State<'_>, derivation: &mut dyn Derivation, block: usize) -> Result<(), StateFailure> {
        let form = state.form();
        let Some(ir) = form.blocks.get(block) else {
            return Ok(());
        };
        let id = IrBlockId::from_index(block).ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
        // The carried requirements hold after the written ones, which the
        // walk adds as it reaches their instructions.
        let entry = (state.order().first() == Some(&block)).then(|| invariant::boundary::entry_index(ir));
        if let Some(inputs) = form.analysis.loops.get(&id.0) {
            loops::header(state, derivation, block)?;
            invariant::header::base(self, state, derivation, id, inputs)?;
        }
        for (index, instruction) in ir.instructions.iter().enumerate() {
            let point = Point::at(block, index)?;
            if entry == Some(index) {
                invariant::boundary::entry(self, state, point)?;
            }
            match instruction {
                IrInstruction::Define { result, operation, .. } => {
                    // A literal's instruction carries its enclosing node.
                    if !matches!(operation, IrOperation::Constant(_)) {
                        self.note_origin(state, point, *result, None)?;
                    }
                    self.define(state, derivation, point, *result, operation)?;
                }
                IrInstruction::Analysis(instruction) => self.instruction(state, derivation, point, instruction)?,
                _ => {}
            }
        }
        let end = Point::at(block, ir.instructions.len())?;
        if entry == Some(ir.instructions.len()) {
            invariant::boundary::entry(self, state, end)?;
        }
        branches::terminator(self, state, derivation, end, &ir.terminator)?;
        invariant::header::next(self, state, derivation, id)?;
        if let IrTerminator::Return { value, .. } = &ir.terminator {
            invariant::boundary::exit(self, state, derivation, end, *value)?;
        }
        Ok(())
    }

    fn instruction(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        instruction: &IrAnalysisInstruction,
    ) -> Result<(), StateFailure> {
        match instruction {
            IrAnalysisInstruction::Proof(IrProof::Requirement { ordinal }) => {
                contracts::entry_requirement(self, state, point, *ordinal)
            }
            IrAnalysisInstruction::Proof(IrProof::Obligation { record }) => {
                self.obligation(state, derivation, point, *record)
            }
            IrAnalysisInstruction::Proof(IrProof::Postcondition { record, value }) => {
                self.exit(state, derivation, point, *record, *value)
            }
            IrAnalysisInstruction::Read { result, place, .. } => {
                if payloads::has_own_node(state, *place) {
                    self.note_origin(state, point, *result, Some(*place))?;
                }
                measures::read(self, state, derivation, point, *result, *place)
            }
            IrAnalysisInstruction::Borrow { place, .. } => measures::borrow(self, state, derivation, point, *place),
            IrAnalysisInstruction::Call { result, call } => {
                contracts::launch(self, state, derivation, point, call)?;
                contracts::deliver(self, state, derivation, point, point, *result, call)
            }
            IrAnalysisInstruction::ContextStart { call, .. } => contracts::launch(self, state, derivation, point, call),
            IrAnalysisInstruction::ContextAwait { start, result, .. } => {
                let (before, call) = contracts::started(state, *start)
                    .ok_or_else(|| StateFailure("an await has no bound start".to_owned()))?;
                contracts::deliver(self, state, derivation, before, point, *result, call)
            }
            IrAnalysisInstruction::Construct { result, nominal, .. } => {
                invariant::boundary::construction(self, state, derivation, point, *result, *nominal)
            }
            IrAnalysisInstruction::Hold { new_content, .. } => {
                invariant::boundary::hold(self, state, *new_content);
                #[cfg(test)]
                if self.atomic_guard_facts {
                    let after = Point { index: point.index + 1, ..point };
                    let facts = invariant::boundary::held_entry_facts(self, state, after, *new_content)?;
                    Self::publish(state, derivation, point, after, facts)?;
                }
                Ok(())
            }
            #[cfg(test)]
            IrAnalysisInstruction::Await { guard } if self.atomic_guard_facts => {
                let value = state.class(*guard)?;
                let mut facts = branches::truth(state, value, true)?;
                facts.push(Fact::Selection { value, selected: super::state::facts::Selected::Tag(1) });
                let after = Point { index: point.index + 1, ..point };
                Self::publish(state, derivation, point, after, facts)
            }
            _ => Ok(()),
        }
    }

    /// Notes where the value `result` defines comes from, for its spelling.
    fn note_origin(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        result: IrValueId,
        place: Option<crate::ir::IrPlaceId>,
    ) -> Result<(), StateFailure> {
        let value = state.class(result)?;
        let Some(node) = state
            .form()
            .blocks
            .get(point.block.index())
            .and_then(|block| block.origins.get(point.index))
            .map(|origin| origin.node)
        else {
            return Ok(());
        };
        self.origins.entry(value).or_default().push(Origin {
            point,
            node,
            place,
            result,
        });
        Ok(())
    }

    /// Answers the record `record` owed at `point`.
    fn obligation(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        record: u32,
    ) -> Result<(), StateFailure> {
        let Some(slot) = self.sources.answers.get(record as usize) else {
            return Err(StateFailure(format!("record {record} is not the function's")));
        };
        if matches!(slot, Slot::Other) {
            return Ok(());
        }
        let function = self.context.function;
        match function
            .obligations
            .get(record as usize)
            .map(|entry| obligations::kind(function, entry))
        {
            // The header's batch answers it as the walk enters the header.
            Some(RecordKind::HeaderInvariant) => return Ok(()),
            Some(RecordKind::LocalInvariant) => return invariant::local::record(self, state, derivation, point, record),
            _ => {}
        }
        match obligations::record_goal(self, state, point, record)? {
            Ok(formed) => {
                let judged = derivation.judge(state, point, &formed.goal)?;
                let payload = payloads::payload(self, state, point, &formed, &judged)?;
                let outcome = judged.outcome;
                if let Some(guarded) = formed.guarded {
                    self.guards
                        .entry(guarded)
                        .or_default()
                        .push((formed.kind, outcome.clone()));
                }
                self.sources.answers[record as usize] = Slot::One(Box::new(Answer {
                    goal: formed.goal,
                    outcome,
                    payload,
                }));
                for (draft, drafted) in formed.drafts {
                    self.draft(state, derivation, point, draft, drafted)?;
                }
            }
            Err(unsupported) => {
                self.stops.insert(record, unsupported);
            }
        }
        Ok(())
    }

    /// Judges a goal the walk formed with no record, and lists it.
    pub(crate) fn draft(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        kind: DraftKind,
        drafted: obligations::Formed,
    ) -> Result<Outcome, StateFailure> {
        let judged = derivation.judge(state, point, &drafted.goal)?;
        let payload = payloads::payload(self, state, point, &drafted, &judged)?;
        let outcome = judged.outcome;
        let entry = Drafted {
            kind,
            point,
            answer: Answer {
                goal: drafted.goal,
                outcome: outcome.clone(),
                payload,
            },
        };
        if obligations::DRAFT_ONLY_KINDS.contains(&entry.kind) {
            self.sources.draft_only.push(entry);
        } else {
            self.sources.unrecorded.push(entry);
        }
        Ok(outcome)
    }

    /// Answers a postcondition record at one exit [REL-6].
    fn exit(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        record: u32,
        value: IrValueId,
    ) -> Result<(), StateFailure> {
        if !matches!(self.sources.answers.get(record as usize), Some(Slot::Exits(_))) {
            return Ok(());
        }
        let answer = match contracts::exit_goal(self, state, point, record, value)? {
            Ok(None) => ExitAnswer::NotSelected { point },
            Ok(Some(formed)) => {
                let judged = derivation.judge(state, point, &formed.goal)?;
                let payload = payloads::payload(self, state, point, &formed, &judged)?;
                ExitAnswer::Judged {
                    point,
                    answer: Box::new(Answer {
                        goal: formed.goal,
                        outcome: judged.outcome,
                        payload,
                    }),
                }
            }
            Err(unsupported) => {
                self.stops.insert(record, unsupported);
                return Ok(());
            }
        };
        if let Some(Slot::Exits(exits)) = self.sources.answers.get_mut(record as usize) {
            exits.push(answer);
        }
        Ok(())
    }

    /// Lists `record` as unanswered for `why`.
    pub(crate) fn stop(&mut self, record: u32, why: Unsupported) {
        self.stops.insert(record, why);
    }

    /// The outcomes of the records of `kind` that guard the instruction at
    /// `point`.
    pub(crate) fn guarded(&self, point: Point, kind: RecordKind) -> Vec<Outcome> {
        self.guards
            .get(&(point.block.index(), point.index))
            .into_iter()
            .flatten()
            .filter(|(guard, _)| *guard == kind)
            .map(|(_, outcome)| outcome.clone())
            .collect()
    }

    /// Adds `facts` from `after` on, unless the state before the step at
    /// `before` is contradictory [STATE-1].
    pub(crate) fn publish(
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        before: Point,
        after: Point,
        facts: Vec<Fact>,
    ) -> Result<(), StateFailure> {
        if facts.is_empty() || derivation.contradictory(state, before)? {
            return Ok(());
        }
        for fact in facts {
            state.add(after, fact);
        }
        Ok(())
    }

    /// Adds `facts` on `edge`, unless the state at `before` is
    /// contradictory.
    pub(crate) fn publish_on_edge(
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        before: Point,
        edge: EdgeId,
        facts: Vec<Fact>,
    ) -> Result<(), StateFailure> {
        if facts.is_empty() || derivation.contradictory(state, before)? {
            return Ok(());
        }
        for fact in facts {
            state.add_on_edge(edge, fact)?;
        }
        Ok(())
    }

    /// The result facts of one operation row, published where its domain is
    /// proved [OP-17].
    fn define(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        result: IrValueId,
        operation: &IrOperation,
    ) -> Result<(), StateFailure> {
        let after = Point {
            block: point.block,
            index: point.index + 1,
        };
        let facts = match operation {
            IrOperation::Integer {
                operation,
                operand_type,
                arguments,
            } => {
                let (family, mode) = operations::integer_row(*operation);
                if mode == Mode::Checked {
                    // Its facts hold on the `Ok` edge, over the intervals
                    // before this step.
                    return self.note_checked(state, derivation, point, result, arguments);
                }
                if mode == Mode::Defined || matches!(family, operations::Family::Compare(_)) {
                    // Their facts hold on the edges that test them.
                    return Ok(());
                }
                let Some(CheckedType::Integer(ty)) = state.checked(*operand_type) else {
                    return Ok(());
                };
                let operands = arguments
                    .iter()
                    .map(|argument| state.class(*argument))
                    .collect::<Result<Vec<_>, _>>()?;
                if mode == Mode::Exact
                    && !self.domain_proved(state, derivation, point, RecordKind::IntegerDomain, || {
                        operations::integer_domain(*operation, CheckedType::Integer(ty), &operands)
                    })?
                {
                    return Ok(());
                }
                let mut intervals = Vec::with_capacity(operands.len());
                for operand in &operands {
                    intervals.push(derivation.interval(state, point, *operand)?);
                }
                let result = state.class(result)?;
                operations::integer_facts(
                    state,
                    &IntegerStep {
                        operation: *operation,
                        ty,
                        operand_type: *operand_type,
                        operands: &operands,
                        result,
                        intervals: &intervals,
                    },
                )?
            }
            IrOperation::NumericConversion {
                mode: IrConversionMode::Exact,
                source_type,
                destination_type,
                value,
            } => {
                let (Some(source), Some(destination)) = (state.checked(*source_type), state.checked(*destination_type))
                else {
                    return Ok(());
                };
                let operand = state.class(*value)?;
                if !self.domain_proved(state, derivation, point, RecordKind::ConversionDomain, || {
                    Some(operations::conversion_domain(source, destination, operand))
                })? {
                    return Ok(());
                }
                match (source, destination) {
                    (CheckedType::Integer(_), CheckedType::Integer(_)) => {
                        let result = state.class(result)?;
                        operations::conversion_facts(operand, result)
                    }
                    _ => Vec::new(),
                }
            }
            IrOperation::Reinterpret {
                source_type,
                destination_type,
                value,
            } => {
                let (Some(CheckedType::Integer(source)), Some(CheckedType::Integer(destination))) =
                    (state.checked(*source_type), state.checked(*destination_type))
                else {
                    return Ok(());
                };
                let operand = state.class(*value)?;
                let interval = derivation.interval(state, point, operand)?;
                let result = state.class(result)?;
                operations::reinterpret_facts(source, destination, operand, result, interval)
            }
            _ => return Ok(()),
        };
        Self::publish(state, derivation, point, after, facts)
    }

    /// Keeps the intervals of the checked row's operands `arguments` before
    /// its step at `point`, for the `Ok` edge of its result [OP-17].
    fn note_checked(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        result: IrValueId,
        arguments: &[IrValueId],
    ) -> Result<(), StateFailure> {
        let mut intervals = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let operand = state.class(*argument)?;
            intervals.push(derivation.interval(state, point, operand)?);
        }
        let result = state.class(result)?;
        self.checked
            .entry(result)
            .and_modify(|hulls| {
                for (hull, interval) in hulls.iter_mut().zip(&intervals) {
                    *hull = hull
                        .zip(*interval)
                        .map(|(hull, interval)| (hull.0.min(interval.0), hull.1.max(interval.1)));
                }
            })
            .or_insert(intervals);
        Ok(())
    }

    /// Whether the domain of the partial step at `point` is proved: by the
    /// outcome of the record that guards it, or, where the checker formed
    /// none, by a goal the walk forms and lists as unrecorded.
    fn domain_proved(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        kind: RecordKind,
        atom: impl FnOnce() -> Option<Relation<ValueId>>,
    ) -> Result<bool, StateFailure> {
        let outcomes = self.guarded(point, kind);
        if !outcomes.is_empty() {
            return Ok(outcomes.iter().all(|outcome| *outcome == Outcome::Proved));
        }
        let Some(atom) = atom() else {
            return Ok(false);
        };
        let draft = match kind {
            RecordKind::ConversionDomain => DraftKind::ConversionDomain,
            _ => DraftKind::IntegerDomain,
        };
        let outcome = self.draft(
            state,
            derivation,
            point,
            draft,
            obligations::Formed {
                kind,
                goal: Goal::relation(atom),
                guarded: None,
                site: None,
                clause: None,
                drafts: Vec::new(),
            },
        )?;
        Ok(outcome == Outcome::Proved)
    }

    /// The sources, each record of this block's kinds answered or listed.
    fn finish(mut self, state: &State<'_>) -> Result<Sources, StateFailure> {
        let form = state.form();
        let origin_of = |point: Point| -> Option<&NodePath> {
            let node = form
                .blocks
                .get(point.block.index())?
                .origins
                .get(point.index)?
                .node;
            form.analysis.nodes.get(node.index())
        };
        for (record, slot) in self.sources.answers.iter_mut().enumerate() {
            let record = u32::try_from(record).map_err(|_| StateFailure("too many records".to_owned()))?;
            match slot {
                Slot::Unanswered => {
                    let why = self.stops.remove(&record).unwrap_or(Unsupported::Unreached);
                    self.sources.unanswered.push((record, why));
                }
                Slot::Exits(exits) => {
                    exits.sort_by(|left, right| {
                        origin_of(left.point())
                            .map(NodePath::components)
                            .cmp(&origin_of(right.point()).map(NodePath::components))
                    });
                    let owed = self.exits.get(&record).copied().unwrap_or(0);
                    if exits.len() < owed {
                        let why = self.stops.remove(&record).unwrap_or(Unsupported::Unreached);
                        self.sources.unanswered.push((record, why));
                    } else if owed > 0 && exits.iter().all(|exit| matches!(exit, ExitAnswer::NotSelected { .. })) {
                        self.sources.unselected.push(record);
                    }
                }
                Slot::Other | Slot::One(_) | Slot::Inputs(_) => {}
            }
        }
        Ok(self.sources)
    }
}
