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

use super::relation::{RangeClause, Read, Relation, Root};
use super::state::facts::Fact;
use super::state::values::ValueId;
use super::state::{EdgeId, Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConversionMode, IrFunction, IrInstruction, IrOperation, IrProof, IrValueId,
};
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::model::{CheckedConstant, CheckedFunction, CheckedSourceProof, CheckedType, FunctionId};
use crate::semantic::obligations::ObligationSubject;
use contracts::ContractTable;
use super::derive::search::Work;
use super::derive::{Outcome, Shortcuts, add};
use super::state::Types;
use derivation::{Derivation, One};
use obligations::{DraftKind, ObligationKey, RecordKind};
use operations::{IntegerStep, Mode};
use payloads::{Origin, Payload};

/// What a goal claims.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Claim {
    /// A relation over values [REL-1].
    Relation(Relation<ValueId>),
    /// A range clause whose reads are read at `at`, a root in `roots`
    /// standing for its value there.
    Clause {
        clause: RangeClause<Read>,
        at: Point,
        roots: Vec<(Root, ValueId)>,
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

/// One goal judged: its outcome, whether it is proved only because the state
/// at its point is contradictory [STATE-1], where it is not proved the
/// payload a rejection would carry, and its place in the order the walk
/// judged the function's goals in.
#[derive(Clone, Debug)]
#[cfg_attr(not(test), expect(dead_code, reason = "the corpus recording and a test's report of contradictory successes read the goal and whether its state is contradictory"))]
pub(crate) struct Answer {
    pub(crate) goal: Goal,
    pub(crate) outcome: Outcome,
    pub(crate) contradictory: bool,
    pub(crate) payload: Option<Payload>,
    pub(crate) order: usize,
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
    /// A subscript's bound in one of the function's own written
    /// requirements, which the draft owes at each call that owes the
    /// requirement, as the definedness of its read, and not in the function
    /// [REL-4]: the walk poses it at those calls as a draft-only goal.
    AtCalls,
    One(Box<Answer>),
    /// A postcondition record's answers, one per exit, in source order.
    Exits(Vec<ExitAnswer>),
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
    /// A range clause owed at a call.
    ClauseAtCall,
    /// The goal's relation does not fit i128.
    OverI128,
    /// No reachable block holds the record's instruction.
    Unreached,
    /// A call through a function-kind formal, whose contract is the
    /// formal's, which the contract table does not hold.
    FormalContract,
    /// A range clause's goal, which the one derivation declines: it forms no
    /// instance of a range fact yet (C6).
    RangeClause,
}

/// A goal the walk formed with no checker record: the construct that poses
/// it, and the record whose goal reached it, where one did.
#[derive(Clone, Debug)]
pub(crate) struct Drafted {
    pub(crate) kind: DraftKind,
    #[cfg_attr(not(test), expect(dead_code, reason = "the corpus recording and the sources' tests read where a draft goal is posed"))]
    pub(crate) point: Point,
    pub(crate) site: Option<NodePath>,
    pub(crate) record: Option<u32>,
    pub(crate) answer: Answer,
}

/// What the walk gives of one function.
#[derive(Clone, Debug, Default)]
pub(crate) struct Sources {
    /// One slot per record of the function, in record order.
    pub(crate) answers: Vec<Slot>,
    /// One key per record, in record order.
    #[cfg_attr(not(test), expect(dead_code, reason = "the corpus recording matches records by key"))]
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
    /// Each fact a source could not form, with why: a weaker state, never
    /// an obligation passed over.
    pub(crate) unformed: Vec<Unsupported>,
}

/// The source text keys and payloads name things by.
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
}

impl Names {
    /// The names `function`'s keys and payloads read: its module's and its
    /// own, each callee's, and each node's of its analysis phase `form`.
    pub(crate) fn of(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) -> Self {
        let mut callees = function
            .obligations
            .iter()
            .filter_map(|record| match record.subject {
                ObligationSubject::CallRequirement { callee, .. } => Some(callee),
                _ => None,
            })
            .collect::<Vec<_>>();
        callees.extend(
            form.blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .filter_map(|instruction| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => Some(call.callee),
                    _ => None,
                }),
        );
        Self {
            module: (inputs.names.module)(function.module).unwrap_or_default(),
            function: function.name.clone(),
            functions: callees
                .into_iter()
                .filter_map(|callee| Some((callee, (inputs.names.function)(callee)?)))
                .collect(),
            nodes: form.analysis.nodes.iter().map(inputs.names.node).collect(),
        }
    }
}

/// What the walk reads beside the state.
pub(crate) struct Context<'c> {
    pub(crate) function: &'c CheckedFunction,
    pub(crate) contracts: &'c ContractTable,
    pub(crate) constants: &'c [CheckedConstant],
    pub(crate) names: &'c Names,
}

/// C7's local invariants [INV-1], which #474 owns: the walk hands each
/// local invariant's proof instruction to them at its point, and they judge
/// it and publish its relation after it where they prove it. Until then a
/// local invariant's record is another block's ([`Slot::Other`]).
pub(crate) trait LocalInvariants {
    fn invariant(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        proof: &CheckedSourceProof,
    ) -> Result<(), StateFailure>;
}

/// No local invariant's relation, as the walk runs before #474.
pub(crate) struct NoLocalInvariants;

impl LocalInvariants for NoLocalInvariants {
    fn invariant(
        &mut self,
        _: &mut State<'_>,
        _: &mut dyn Derivation,
        _: Point,
        _: &CheckedSourceProof,
    ) -> Result<(), StateFailure> {
        Ok(())
    }
}

/// The fact sources of one function, judged under `derivation`, with
/// C7's local invariants as `invariants` gives them.
pub(crate) fn form(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
    invariants: &mut dyn LocalInvariants,
) -> Result<Sources, StateFailure> {
    let mut walk = Walk::new(state, context)?;
    for block in state.order().to_vec() {
        walk.block(state, derivation, invariants, block)?;
    }
    walk.finish(state)
}

/// The fact sources of one function over its state, judged by the one
/// derivation [DER-1] with the shortcut as `shortcuts` says, and the
/// derivation's work, its joins' included.
pub(crate) fn judge_state(
    state: &mut State<'_>,
    context: &Context<'_>,
    shortcuts: Shortcuts,
    invariants: &mut dyn LocalInvariants,
) -> Result<(Sources, Work), StateFailure> {
    let mut one = One::new(shortcuts);
    let sources = form(state, &mut one, context, invariants)?;
    Ok((sources, add(one.work, state.join_work())))
}

/// The fact sources of the function whose analysis phase is `form`, judged
/// by the one derivation, and the state they were formed over: the one path
/// by which the new checker answers a function's records, under the draft's
/// rules and in the corpus test alike.
pub(crate) fn judged<'f>(
    function: &CheckedFunction,
    form: &'f IrFunction,
    inputs: &AnalysisInputs<'f>,
    shortcuts: Shortcuts,
) -> Result<(Sources, State<'f>), StateFailure> {
    let names = Names::of(function, form, inputs);
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
    };
    let mut state = State::new(form, function.id, inputs.callees, types)?;
    let context = Context {
        function,
        contracts: inputs.contracts,
        constants: inputs.constants,
        names: &names,
    };
    let (sources, _) = judge_state(&mut state, &context, shortcuts, &mut NoLocalInvariants)?;
    Ok((sources, state))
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
        walk.block(state, derivation, &mut NoLocalInvariants, block)?;
    }
    Ok(walk)
}

/// The walk's own state.
pub(crate) struct Walk<'c> {
    pub(crate) context: &'c Context<'c>,
    pub(crate) sources: Sources,
    /// Each judged record's outcome, by the instruction it guards.
    pub(crate) guards: HashMap<(usize, usize), Vec<(RecordKind, Outcome)>>,
    /// How many goals the walk has judged.
    judged: usize,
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
}

impl<'c> Walk<'c> {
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
                RecordKind::Postcondition => Slot::Exits(Vec::new()),
                RecordKind::Bounds if obligations::in_own_requirement(function, record) => Slot::AtCalls,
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
            judged: 0,
            claimed: HashSet::new(),
            exits,
            stops: HashMap::new(),
            origins: HashMap::new(),
            checked: HashMap::new(),
        })
    }

    fn block(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        invariants: &mut dyn LocalInvariants,
        block: usize,
    ) -> Result<(), StateFailure> {
        let form = state.form();
        let Some(ir) = form.blocks.get(block) else {
            return Ok(());
        };
        let id = IrBlockId::from_index(block).ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
        if state.is_header(id) {
            loops::header(state, derivation, block)?;
        }
        for (index, instruction) in ir.instructions.iter().enumerate() {
            let point = Point::at(block, index)?;
            match instruction {
                IrInstruction::Define { result, operation, .. } => {
                    // A literal's instruction carries its enclosing node.
                    if !matches!(operation, IrOperation::Constant(_)) {
                        self.note_origin(state, point, *result, None)?;
                    }
                    self.define(state, derivation, point, *result, operation)?;
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    invariants.invariant(state, derivation, point, proof)?;
                }
                IrInstruction::Analysis(instruction) => self.instruction(state, derivation, point, instruction)?,
                _ => {}
            }
        }
        let end = Point::at(block, ir.instructions.len())?;
        branches::terminator(self, state, derivation, end, &ir.terminator)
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
            IrAnalysisInstruction::Read { result, place } => {
                if payloads::has_own_node(state, *place) {
                    self.note_origin(state, point, *result, Some(*place))?;
                }
                measures::read(self, state, derivation, point, *result, *place)
            }
            IrAnalysisInstruction::Borrow { place, .. } => measures::borrow(self, state, derivation, point, *place),
            IrAnalysisInstruction::Call { result, call } => {
                contracts::call(self, state, derivation, point, *result, call)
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
        if matches!(slot, Slot::Other | Slot::AtCalls) {
            return Ok(());
        }
        match obligations::record_goal(self, state, point, record)? {
            Ok(formed) => {
                let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
                    self.stops.insert(record, Unsupported::RangeClause);
                    return Ok(());
                };
                let payload = payloads::payload(self, state, point, &formed, &judged)?;
                let outcome = judged.outcome;
                let contradictory = Self::vacuous(state, derivation, point, &outcome)?;
                if let Some(guarded) = formed.guarded {
                    self.guards
                        .entry(guarded)
                        .or_default()
                        .push((formed.kind, outcome.clone()));
                }
                self.sources.answers[record as usize] = Slot::One(Box::new(Answer {
                    goal: formed.goal,
                    outcome,
                    contradictory,
                    payload,
                    order: self.next_order(),
                }));
                for (draft, drafted) in formed.drafts {
                    self.draft(state, derivation, point, draft, drafted, Some(record))?;
                }
            }
            Err(unsupported) => {
                self.stops.insert(record, unsupported);
            }
        }
        Ok(())
    }

    /// The next place in the order the walk judges goals in.
    fn next_order(&mut self) -> usize {
        self.judged += 1;
        self.judged
    }

    /// Judges a goal the walk formed with no record, which `record`'s goal
    /// reached where one did, and lists it.
    pub(crate) fn draft(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        kind: DraftKind,
        drafted: obligations::Formed,
        record: Option<u32>,
    ) -> Result<Outcome, StateFailure> {
        let judged = derivation.judge(state, point, &drafted.goal)?.ok_or_else(|| {
            StateFailure(format!("the derivation declines the drafted goal {:?}", drafted.goal))
        })?;
        let payload = payloads::payload(self, state, point, &drafted, &judged)?;
        let outcome = judged.outcome;
        let contradictory = Self::vacuous(state, derivation, point, &outcome)?;
        let entry = Drafted {
            kind,
            point,
            site: drafted.site,
            record,
            answer: Answer {
                goal: drafted.goal,
                outcome: outcome.clone(),
                contradictory,
                payload,
                order: self.next_order(),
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
                let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
                    self.stops.insert(record, Unsupported::RangeClause);
                    return Ok(());
                };
                let payload = payloads::payload(self, state, point, &formed, &judged)?;
                let contradictory = Self::vacuous(state, derivation, point, &judged.outcome)?;
                ExitAnswer::Judged {
                    point,
                    answer: Box::new(Answer {
                        goal: formed.goal,
                        outcome: judged.outcome,
                        contradictory,
                        payload,
                        order: self.next_order(),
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

    /// Whether a goal with `outcome` at `point` is proved in a contradictory
    /// state [STATE-1], where every goal is proved; a goal not proved is
    /// not, and is not asked about.
    fn vacuous(
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        outcome: &Outcome,
    ) -> Result<bool, StateFailure> {
        Ok(*outcome == Outcome::Proved && derivation.contradictory(state, point)?)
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
            None,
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
                Slot::Other | Slot::AtCalls | Slot::One(_) => {}
            }
        }
        Ok(self.sources)
    }
}
