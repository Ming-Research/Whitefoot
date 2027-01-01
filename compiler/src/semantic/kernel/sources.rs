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
//! (decision `every-obligation-is-a-checker-record`): the function's shared
//! ones, and those the checker forms for itself before the walk ([`own`]). A
//! goal the walk poses of neither fails the walk.

#[cfg(test)]
pub(crate) mod audit;
pub(crate) mod branches;
pub(crate) mod contracts;
pub(crate) mod contradiction;
pub(crate) mod derivation;
pub(crate) mod loops;
pub(crate) mod lost_facts;
pub(crate) mod measures;
pub(crate) mod obligations;
pub(crate) mod operations;
pub(crate) mod own;
pub(crate) mod payloads;
pub(crate) mod range_text;
pub(crate) mod separations;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use super::certificate;
use super::derive::search::Work;
use super::derive::{Outcome, Shortcuts, add};
use super::invariant;
use super::invariant::identity::Position;
use super::redundancy::{self, Repair};
use super::relation::{RangeClause, Read, ReadCheck, Relation};
use super::state::Types;
use super::state::facts::{ClauseRoots, Fact, Instance};
use super::state::values::ValueId;
use super::state::{EdgeId, Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConversionMode, IrFunction, IrInstruction, IrOperation,
    IrProof, IrRegionId, IrRegionKind, IrTerminator, IrValueId,
};
use crate::semantic::analysis_form::{AnalysisInputs, GenericNames, Taken};
use crate::semantic::model::{
    CheckedFunction, CheckedLoopId, CheckedType, CheckedValue, FunctionId,
};
use crate::semantic::obligations::ObligationSubject;
use contracts::ContractTable;
use derivation::{Derivation, One, Tested};
use obligations::{ObligationKey, OwnKind, RecordKind};
use operations::{IntegerStep, Mode};
use own::{Own, OwnKey, OwnRecord, OwnSlot};
use payloads::{Origin, Payload};

/// What a goal claims.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Claim {
    /// A relation over values [REL-1].
    Relation(Relation<ValueId>),
    /// One selection in a named argument must be defined at the
    /// entering point, before deriving the instance [REL-4, PRF-1].
    Defined(ReadCheck<Read>),
    /// A range clause whose reads are read at `at`, a root in `roots` read
    /// at a version standing for its value at that version, as
    /// [`Fact::Clause`] reads one.
    Clause {
        clause: RangeClause<Read>,
        at: Point,
        roots: ClauseRoots,
    },
    /// One instance of a range clause at written values, as a named
    /// certificate step states it [PRF-2].
    Instance(Instance),
    /// The places of the function's separation judgment of this number stand
    /// as it asks [EFF-5, REF-2, OP-11].
    Separation(u32),
}

impl Claim {
    /// The values the claim names; none for a range clause and a selection,
    /// whose reads name none yet.
    pub(crate) fn named(&self) -> Vec<ValueId> {
        match self {
            Self::Relation(relation) => {
                let mut values = Vec::new();
                super::state::facts::relation_keys(relation, &mut values);
                values
            }
            Self::Instance(instance) => instance.named(),
            Self::Clause { .. } | Self::Defined(_) | Self::Separation(_) => Vec::new(),
        }
    }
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
pub(crate) struct Answer {
    pub(crate) goal: Goal,
    pub(crate) outcome: Outcome,
    /// Whether a proved goal's state is contradictory, where the walk was
    /// asked ([`Vacuity::Asked`]); `None` where it was not asked, and
    /// `Some(false)` for a goal not proved.
    pub(crate) contradictory: Option<bool>,
    pub(crate) payload: Option<Payload>,
    pub(crate) order: usize,
}

/// The answer at one exit of a postcondition's record or of the record of a
/// subscript it reads [REL-6].
#[derive(Clone, Debug)]
pub(crate) enum ExitAnswer {
    /// `exit` is the statement that leaves by this exit.
    Judged {
        point: Point,
        exit: Option<NodePath>,
        answer: Box<Answer>,
    },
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
    One(Box<Answer>),
    /// A postcondition record's answers, one per exit, in source order.
    Exits(Vec<ExitAnswer>),
    /// A loop header invariant's answers, one per input of its header: the
    /// base input's first, then each next-header input's as the walk
    /// reaches it [STATE-5].
    Inputs(Vec<(Point, Answer)>),
    /// [OP-5] a condition judged at the end of its block: admitted, or
    /// decided, which makes its test redundant.
    Condition(Option<Box<DecidedCondition>>),
    /// A record the function's walk does not owe: one of the exchange's parameters' [REL-3, OP-11],
    /// or a condition judged at the function's template or by the walk of the whole function [FN-2,
    /// OP-5].
    Unowed,
}

impl Slot {
    /// Each answer the record has.
    #[cfg(test)]
    pub(crate) fn answers(&self) -> Vec<&Answer> {
        match self {
            Self::One(answer) => vec![answer.as_ref()],
            Self::Exits(exits) => exits
                .iter()
                .filter_map(|exit| match exit {
                    ExitAnswer::Judged { answer, .. } => Some(answer.as_ref()),
                    ExitAnswer::NotSelected { .. } => None,
                })
                .collect(),
            Self::Inputs(inputs) => inputs.iter().map(|(_, answer)| answer).collect(),
            Self::Unanswered | Self::Condition(_) | Self::Unowed => Vec::new(),
        }
    }
}

/// A condition the basis decides [OP-5].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DecidedCondition {
    /// The condition as written.
    pub(crate) condition: String,
    pub(crate) truth: bool,
    /// The facts that decide it, spelled as source [DIAG-1]: none where the
    /// types' ranges and constants alone do. Only the first decided condition
    /// of a function, the one a rejection can name, has them.
    pub(crate) facts: Vec<String>,
    /// Its repair, also needed for later conditions by the deletion request [DIAG-3].
    pub(crate) repair: Option<Repair<NodePath>>,
    /// Its place in the order the walk judged the function's goals in.
    pub(crate) order: usize,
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
    /// No reachable block holds the record's instruction.
    Unreached,
    /// A range goal or fact with a read the state names no value for.
    RangeClause,
    /// A local invariant with a written certificate the certificate checker
    /// does not judge, and why: a range clause's target, a certificate the
    /// unit's table does not hold, or a form the checker reports it cannot
    /// judge yet [PRF-1].
    Certificate(String),
    /// A place a judgment of places compares, at a point the walk reaches,
    /// that the state does not name [EFF-5, OP-11, REF-2]: at which node.
    UnresolvedPlace(NodePath),
}

/// A fact a source could not form, or a goal with no shared record that the
/// walk could not form or judge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Gap {
    pub(crate) why: Unsupported,
    /// The clause it is of, or the construct where no one clause is.
    pub(crate) at: Option<NodePath>,
    /// Whether the state is without a fact for it, so that a goal not proved
    /// may be one the fact proves.
    pub(crate) fact: bool,
}

/// The answer to one of the checker's own records: where its goal is posed
/// and how the derivation answered it.
#[derive(Clone, Debug)]
pub(crate) struct OwnGoal {
    pub(crate) kind: OwnKind,
    pub(crate) point: Point,
    /// Which obligation of its node a carried invariant's goal is; `None` for
    /// a goal of any other kind.
    pub(crate) carried: Option<CarriedAt>,
    pub(crate) answer: Answer,
    /// What owes the goal of a clause without a record, which its rejection
    /// names [REL-6].
    pub(crate) owed: Option<OwedBy>,
}

/// What owes the goal of a clause without a record.
#[derive(Clone, Debug)]
pub(crate) struct OwedBy {
    /// The construct that owes it, or the subscript whose bound it is.
    pub(crate) site: NodePath,
    /// The node the clause is formed from.
    pub(crate) clause: NodePath,
    /// The statement of the exit a postcondition's goal is owed at.
    pub(crate) exit: Option<NodePath>,
}

/// The identity of a carried invariant's goal [DIAG-2]: its key, and for one
/// owed at the function's exits or at the edges that leave an atomic block
/// the statement that leaves by this one, since the obligation is the
/// function's or the atomic statement's and each exit or edge answers it. An
/// edge at the end of the block is the atomic statement's own.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct CarriedAt {
    pub(crate) key: ObligationKey,
    /// The position of the value the invariant is read of [REL-3].
    pub(crate) position: Position,
    pub(crate) exit: Option<NodePath>,
}

/// Writes a carried goal's instance over the name its value has at its site,
/// for the rejection of a goal not proved.
type Stating<'a> =
    &'a dyn Fn(&Walk<'_>, &mut State<'_>) -> Result<Option<obligations::Stated>, StateFailure>;

/// One local invariant's written certificate, as the walk judged it at the
/// invariant's point [PRF-1].
#[derive(Clone, Debug)]
pub(crate) struct Certified {
    /// The local invariant's name.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the certificate tests find a certificate by its name"
        )
    )]
    pub(crate) name: String,
    /// The local invariant's statement.
    pub(crate) node: NodePath,
    pub(crate) verdict: certificate::Outcome,
}

/// What the walk gives of one function.
#[derive(Clone, Debug, Default)]
pub(crate) struct Sources {
    /// One slot per record of the function, in record order.
    pub(crate) answers: Vec<Slot>,
    /// One key per record, in record order.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "the corpus recording matches records by key")
    )]
    pub(crate) keys: Vec<ObligationKey>,
    /// Each record of this block's kinds left unanswered, or with an exit
    /// unanswered, with why.
    pub(crate) unanswered: Vec<(u32, Unsupported)>,
    /// Each carried record whose site owes no invariant of its identity: a
    /// defect of the record or of the carried set's list, never the program's.
    pub(crate) unmatched: Vec<u32>,
    /// The checker's own records of the function, and one slot for each.
    pub(crate) own: Arc<Own>,
    pub(crate) own_answers: Vec<OwnSlot>,
    /// Each record of a written postcondition or an unrouted type invariant
    /// postcondition no exit selects, where the entry state is not
    /// contradictory: condition 7 of [REL-5] fails for each.
    pub(crate) unselected: Vec<u32>,
    /// The clause of each postcondition without a record, and of each unrouted
    /// type invariant postcondition without one, that no exit selects, where
    /// the entry state is not contradictory, for which condition 7 fails too.
    pub(crate) unselected_clauses: Vec<NodePath>,
    /// Whether the state at the entry of the body, every requirement added,
    /// is contradictory: no call runs it [STATE-1].
    pub(crate) uninhabited: bool,
    /// Each fact a source could not form, a weaker state, and each goal
    /// owed with no record that the walk could not form or does not judge
    /// yet.
    pub(crate) unformed: Vec<Gap>,
    /// Each obligation with no record that the walk of a member judged
    /// alone could not form or judge: the point it is owed at, and why.
    pub(crate) unjudged: Vec<(Point, Unsupported)>,
    /// Each local invariant's certificate the walk judged, in the order it
    /// judged them: a record answered as not proved whose certificate is
    /// rejected has its rejection here.
    pub(crate) certificates: Vec<Certified>,
    /// Where each loop's separation certificate, which the walk does not judge,
    /// stands in the order the walk judges goals in: as the walk enters the
    /// loop's header, after the goals of its endpoints and before every goal of
    /// its body [PAR-3].
    pub(crate) certificate_orders: BTreeMap<CheckedLoopId, usize>,
    /// What each of the function's judgments of places came to, by its
    /// number.
    pub(crate) separations: separations::Judged,
    /// Each invariant of a loop inside a member judged alone that the
    /// walk added as a fact and did not derive at a next-header input
    /// [`Alone`].
    pub(crate) underived: Vec<NodePath>,
}

impl Sources {
    /// The answers to the checker's own records, in record order.
    pub(crate) fn own_goals(&self) -> impl Iterator<Item = &OwnGoal> {
        self.own_slots().filter_map(|(_, slot)| match slot {
            OwnSlot::Judged(own_goal) => Some(own_goal.as_ref()),
            OwnSlot::Missing | OwnSlot::Unanswered(_) | OwnSlot::NotSelected | OwnSlot::Unowed => {
                None
            }
        })
    }

    /// The checker's own records with what the walk gave of each.
    pub(crate) fn own_slots(&self) -> impl Iterator<Item = (&OwnRecord, &OwnSlot)> {
        let slots = self.own.records.iter().zip(&self.own_answers);
        #[cfg(test)]
        let slots = slots.map(|(record, slot)| {
            (
                record,
                if own::withheld::is(record.kind) {
                    &OwnSlot::Missing
                } else {
                    slot
                },
            )
        });
        slots
    }

    /// Each of the checker's own records the walk gave no answer, with why it
    /// could not; with no reason, the walk passed it over.
    pub(crate) fn unanswered_own(
        &self,
    ) -> impl Iterator<Item = (&OwnRecord, Option<&Unsupported>)> {
        self.own_slots().filter_map(|(record, slot)| match slot {
            OwnSlot::Missing => Some((record, None)),
            OwnSlot::Unanswered(why) => Some((record, Some(why))),
            OwnSlot::Judged(_) | OwnSlot::NotSelected | OwnSlot::Unowed => None,
        })
    }
}

/// The source text keys and payloads name things by, and what the walk
/// reads of the callees beside their rows and of the instance it goes over.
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
    /// The source text before each subscript and range a record guards, by
    /// the selection's node: the place it selects from [OP-4, REF-4].
    pub(crate) bases: HashMap<NodePath, String>,
    /// The callees whose definitions the build supplies [SCOPE-3], which
    /// give no postcondition a body proves [REL-3].
    pub(crate) supplied: HashSet<FunctionId>,
    /// Whether the judgments a rule makes of the written body are made at
    /// another instance of the function and not at this one [FN-2].
    pub(crate) judged_at_template: bool,
    /// The name each type and const generic of the unit is declared with.
    pub(crate) generics: GenericNames,
}

impl Names {
    /// The names `function`'s keys and payloads read: its module's and its
    /// own, each callee's, and each node's of its analysis phase `form`.
    pub(crate) fn of(
        function: &CheckedFunction,
        form: &IrFunction,
        inputs: &AnalysisInputs<'_>,
    ) -> Self {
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
                    IrInstruction::Analysis(
                        IrAnalysisInstruction::Call { call, .. }
                        | IrAnalysisInstruction::ContextStart { call, .. },
                    ) => Some(call.callee),
                    _ => None,
                }),
        );
        let supplied = callees
            .iter()
            .copied()
            .chain(std::iter::once(function.id))
            .filter(|callee| (inputs.names.supplied)(*callee))
            .collect();
        Self {
            module: (inputs.names.module)(function.module).unwrap_or_default(),
            function: function.name.clone(),
            functions: callees
                .into_iter()
                .filter_map(|callee| Some((callee, (inputs.names.function)(callee)?)))
                .collect(),
            nodes: form.analysis.nodes.iter().map(inputs.names.node).collect(),
            bases: function
                .obligations
                .iter()
                .filter(|record| {
                    matches!(
                        obligations::kind(function, record),
                        RecordKind::Bounds | RecordKind::RangeFormation(_)
                    )
                })
                .filter_map(|record| {
                    Some((
                        record.site.clone(),
                        selected_from(inputs.names.node, &record.site)?,
                    ))
                })
                .collect(),
            supplied,
            judged_at_template: (inputs.names.judged_at_template)(function.id),
            generics: inputs.names.generics.clone(),
        }
    }
}

/// The source text of the place the selection at `site` selects from: the
/// text of the place it is written in, up to the selection.
fn selected_from(
    node: &(dyn Fn(&NodePath) -> Option<String> + Sync),
    site: &NodePath,
) -> Option<String> {
    let (last, above) = site.components.split_last()?;
    let selection = |ordinal: u32| {
        let mut components = above.to_vec();
        components.push(ordinal);
        node(&NodePath { components })
    };
    let own = selection(*last)?;
    if let Some(formed) = own.strip_prefix('&') {
        return range_text::slice(formed).map(|(base, _)| base.to_owned());
    }
    if !own.starts_with('[') {
        return None;
    }
    let mut place = node(&NodePath {
        components: above.to_vec(),
    })?;
    // The selections written after this one in the same place come first off
    // its end.
    let after = (*last + 1..).map_while(selection).collect::<Vec<_>>();
    for selection in after.iter().rev().chain(std::iter::once(&own)) {
        place.truncate(place.strip_suffix(selection.as_str())?.trim_end().len());
    }
    (!place.is_empty()).then_some(place)
}

/// What the walk reads beside the state.
pub(crate) struct Context<'c> {
    pub(crate) function: &'c CheckedFunction,
    pub(crate) contracts: &'c ContractTable,
    pub(crate) names: &'c Names,
    /// What a contract restated into a function may not take. A walk whose
    /// rejections reach no one has none, and offers no restatement.
    pub(crate) taken: Option<&'c (dyn Fn(FunctionId) -> Taken + Sync)>,
    pub(crate) vacuity: Vacuity,
    /// The members judged alone, where some are [PAR-1].
    pub(crate) alone: Option<Alone>,
}

/// Members of overlapped execution that the walk judges by what each
/// establishes itself [PAR-1]: an iteration of each of some counted loops, and
/// statements a statement before is overlapped with. A fact that rests on an
/// obligation of a member holds only where the walk derives that obligation
/// too, since one it does not derive may rest on the members before.
#[derive(Clone, Debug, Default)]
pub(crate) struct Alone {
    /// The loops' headers, whose own invariants rest on the iterations before
    /// [PAR-2] and are no facts of their bodies.
    pub(crate) headers: Vec<IrBlockId>,
    /// The statements that a statement before is overlapped with. The state
    /// gives each the facts from before the first (`State::withhold`).
    pub(crate) later: Vec<IrRegionId>,
    /// The invariants of other loops inside them that an earlier walk did not
    /// derive at a next-header input, by the node each is written at: no
    /// facts.
    pub(crate) withheld: Vec<NodePath>,
    /// The headers' own invariants that hold once their loop has ended, when
    /// every iteration of it has completed.
    pub(crate) kept_after: Vec<NodePath>,
    /// The checker's own records of the whole function.
    pub(crate) own: Arc<Own>,
}

impl Context<'_> {
    /// Whether `point` belongs to a member judged alone.
    pub(crate) fn judged_alone(&self, state: &State<'_>, point: Point) -> bool {
        self.alone.as_ref().is_some_and(|alone| {
            alone
                .headers
                .iter()
                .any(|header| state.dominates(*header, point.block))
                || alone
                    .later
                    .iter()
                    .any(|region| state.in_region(*region, point))
        })
    }
}

/// Whether the walk asks the one derivation, of each goal it proves,
/// whether the state at the goal's point is contradictory [STATE-1]. No
/// verdict reads it: only the report of goals that succeed only in a
/// contradictory state, which the pinned repairs are checked against, and
/// the corpus test do, and each such question decides a whole state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Vacuity {
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "only a test build keeps the report of contradictory successes"
        )
    )]
    Asked,
    Unasked,
}

/// The fact sources of one function, judged under `derivation`.
pub(crate) fn form(
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    context: &Context<'_>,
) -> Result<Sources, StateFailure> {
    Walk::new(state, context)?.run(state, derivation)
}

/// The fact sources of one function over its state, judged by the one
/// derivation [DER-1] with the shortcut as `shortcuts` says, and the
/// derivation's work, its joins' included.
pub(crate) fn judge_state(
    state: &mut State<'_>,
    context: &Context<'_>,
    shortcuts: Shortcuts,
) -> Result<(Sources, Work), StateFailure> {
    let mut one = One::new(shortcuts);
    let sources = form(state, &mut one, context)?;
    let work = add(one.work, state.join_work());
    Ok((sources, work))
}

/// The fact sources of the function whose analysis phase is `form`, judged by the one derivation,
/// and the state they were formed over: the one path by which the checker answers a function's
/// records and in the corpus test alike. Each proved goal is asked whether its state is
/// contradictory as `vacuity` says.
pub(crate) fn judged<'f>(
    function: &CheckedFunction,
    form: &'f IrFunction,
    inputs: &AnalysisInputs<'f>,
    shortcuts: Shortcuts,
    vacuity: Vacuity,
) -> Result<(Sources, State<'f>), StateFailure> {
    let names = Names::of(function, form, inputs);
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    let mut state = State::new(form, function.id, inputs.callees, types)?;
    let context = Context {
        function,
        contracts: inputs.contracts,
        names: &names,
        taken: Some(inputs.names.taken),
        vacuity,
        alone: None,
    };
    let (sources, _) = judge_state(&mut state, &context, shortcuts)?;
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
        walk.block(state, derivation, block)?;
    }
    Ok(walk)
}

/// Each loop of `function` with a separation certificate, by its header.
fn certified_loops(
    state: &State<'_>,
    function: &CheckedFunction,
) -> Result<HashMap<IrBlockId, CheckedLoopId>, StateFailure> {
    let mut certified = HashMap::new();
    if function
        .range_facts
        .loops
        .values()
        .all(|counted| counted.apart.is_none())
    {
        return Ok(certified);
    }
    for (index, region) in state.form().analysis.regions.iter().enumerate() {
        if let IrRegionKind::CountedLoop(id) = region.kind
            && function
                .range_facts
                .loops
                .get(&id)
                .is_some_and(|counted| counted.apart.is_some())
            && let Some(region) = IrRegionId::from_index(index)
            && let Some(header) = state.counted_header(region)?
        {
            certified.insert(header, id);
        }
    }
    Ok(certified)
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
    /// How many reachable exits owe each postcondition record.
    exits: HashMap<u32, usize>,
    /// Why a record of this block's kinds stopped.
    stops: HashMap<u32, Unsupported>,
    /// Where each value a read or an operation gave comes from, in walk
    /// order.
    pub(crate) origins: HashMap<ValueId, Vec<Origin>>,
    /// The source spelling of a value no read of the body gave, at the one
    /// point where the construct that names it is judged: the length of a
    /// subscripted place, spelled from the subscript's read [OP-4].
    pub(crate) spelled: HashMap<(ValueId, Point), String>,
    /// The text by which a judged relation reads a value at a point
    /// ([`payloads::name_reads`]).
    pub(crate) named: HashMap<(ValueId, Point), String>,
    /// The carried records met and not answered yet, by the site whose
    /// judgment answers them.
    pub(crate) pending: HashMap<invariant::boundary::SiteKey, Vec<invariant::boundary::Pending>>,
    /// Each edge that leaves an atomic block of the function.
    pub(crate) edges: Vec<invariant::boundary::Edge>,
    /// Each hold of a shared object's state the walk has met.
    pub(crate) holds: Vec<invariant::boundary::Hold>,
    /// The node of each postcondition without a record some exit selects.
    pub(crate) selected_clauses: HashSet<NodePath>,
    /// What each of the function's separation judgments came to.
    pub(crate) separations: separations::Judged,
    /// Whether the walk reached an exit of the function.
    pub(crate) exited: bool,
    /// The record of the condition the present block ends with.
    condition: Option<u32>,
    /// Index the links once, only if the basis decides a test [OP-5].
    condition_links: Option<HashMap<u32, redundancy::Condition>>,
    /// Each loop with a separation certificate, by its header.
    certified: HashMap<IrBlockId, CheckedLoopId>,
    /// Pending batches keyed by the last input block the walk visits [STATE-5].
    pub(crate) batches: HashMap<usize, Vec<invariant::header::Batch<'c>>>,
}

impl<'c> Walk<'c> {
    fn run(
        mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
    ) -> Result<Sources, StateFailure> {
        for block in state.order().to_vec() {
            self.block(state, derivation, block)?;
        }
        self.finish(state, derivation)
    }

    fn new(state: &mut State<'_>, context: &'c Context<'c>) -> Result<Self, StateFailure> {
        state.note_sources();
        let function = context.function;
        let own = Own::of(state, context)?;
        let answers = function
            .obligations
            .iter()
            .map(|record| match obligations::kind(function, record) {
                // [FN-2] a generic body's conditions are judged once, at its
                // template.
                RecordKind::Condition if context.names.judged_at_template => Slot::Unowed,
                RecordKind::Postcondition | RecordKind::CarriedPostcondition => {
                    Slot::Exits(Vec::new())
                }
                _ => Slot::Unanswered,
            })
            .collect();
        Ok(Self {
            context,
            sources: Sources {
                answers,
                keys: obligations::keys(context)?,
                own_answers: vec![OwnSlot::Missing; own.records.len()],
                own,
                ..Sources::default()
            },
            guards: HashMap::new(),
            judged: 0,
            claimed: HashSet::new(),
            exits: obligations::exits_owed(state)?,
            stops: HashMap::new(),
            origins: HashMap::new(),
            spelled: HashMap::new(),
            named: HashMap::new(),
            pending: HashMap::new(),
            edges: invariant::boundary::edges(state, function)?,
            holds: Vec::new(),
            selected_clauses: HashSet::new(),
            separations: function.separations.iter().map(|_| None).collect(),
            exited: false,
            condition: None,
            condition_links: None,
            certified: certified_loops(state, function)?,
            batches: HashMap::new(),
        })
    }

    /// The walk of a part of the function, over a state the walk of what is
    /// before it went over: what it answers is read as it goes, so it has no
    /// keys and awaits no exit. What an atomic statement owes is left to the walk
    /// of the whole function: a member that holds one may wait, so it is never
    /// judged alone [PAR-1].
    pub(crate) fn partial(state: &mut State<'_>, context: &'c Context<'c>) -> Self {
        state.note_sources();
        let answers = context
            .function
            .obligations
            .iter()
            .map(|record| match obligations::kind(context.function, record) {
                // [OP-5] the whole function's walk judges the conditions.
                RecordKind::Condition => Slot::Unowed,
                _ => Slot::Unanswered,
            })
            .collect();
        let own = context
            .alone
            .as_ref()
            .map(|alone| Arc::clone(&alone.own))
            .unwrap_or_default();
        Self {
            context,
            sources: Sources {
                answers,
                own_answers: vec![OwnSlot::Missing; own.records.len()],
                own,
                ..Sources::default()
            },
            guards: HashMap::new(),
            judged: 0,
            claimed: HashSet::new(),
            exits: HashMap::new(),
            stops: HashMap::new(),
            origins: HashMap::new(),
            spelled: HashMap::new(),
            named: HashMap::new(),
            pending: HashMap::new(),
            edges: Vec::new(),
            holds: Vec::new(),
            selected_clauses: HashSet::new(),
            separations: context.function.separations.iter().map(|_| None).collect(),
            exited: false,
            condition: None,
            condition_links: None,
            certified: HashMap::new(),
            batches: HashMap::new(),
        }
    }

    /// Why `record` has no answer, once the walk went over where it is owed.
    pub(crate) fn unanswered(&self, record: usize) -> Option<&Unsupported> {
        u32::try_from(record)
            .ok()
            .and_then(|record| self.stops.get(&record))
    }

    fn block(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        block: usize,
    ) -> Result<(), StateFailure> {
        let end = state
            .form()
            .blocks
            .get(block)
            .map_or(0, |ir| ir.instructions.len());
        self.enter(state, derivation, block)?;
        self.steps(state, derivation, block, 0..end)?;
        self.leave(state, derivation, block)
    }

    /// The facts where `block` begins, and a loop's batch at its header.
    pub(crate) fn enter(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        block: usize,
    ) -> Result<(), StateFailure> {
        let id = IrBlockId::from_index(block)
            .ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
        // Every fact of the block's inputs is published by now, and no value
        // after the join has been asked for: the arms the join leaves out
        // decide which values it keeps [STATE-4].
        state.enter(block)?;
        if let Some(inputs) = state.form().analysis.loops.get(&id.0) {
            loops::header(state, derivation, block)?;
            invariant::header::base(self, state, derivation, id, inputs)?;
            if let Some(certified) = self.certified.get(&id).copied() {
                let order = self.next_order();
                self.sources.certificate_orders.insert(certified, order);
            }
        }
        Ok(())
    }

    /// What the walk adds at the function's first block `block` before some of
    /// its instructions: the carried requirements, which hold after the
    /// written ones, that the walk adds as it reaches their instructions, and
    /// the index of its entry facts; nothing at another block.
    fn entry(
        &self,
        state: &State<'_>,
        block: usize,
    ) -> (Vec<(usize, &'c contracts::Contract)>, Option<usize>) {
        match state.form().blocks.get(block) {
            Some(ir) if state.order().first() == Some(&block) => (
                contracts::unrecorded_requirements(self.context, state, ir),
                Some(invariant::boundary::entry_index(ir)),
            ),
            _ => (Vec::new(), None),
        }
    }

    /// The instructions of `block` at `indices`, in order.
    pub(crate) fn steps(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        block: usize,
        indices: std::ops::Range<usize>,
    ) -> Result<(), StateFailure> {
        let form = state.form();
        let Some(ir) = form.blocks.get(block) else {
            return Ok(());
        };
        let (requirements, entry) = self.entry(state, block);
        let mut requirements = requirements
            .into_iter()
            .filter(|(from, _)| *from >= indices.start)
            .peekable();
        for (index, instruction) in ir
            .instructions
            .iter()
            .enumerate()
            .take(indices.end)
            .skip(indices.start)
        {
            let point = Point::at(block, index)?;
            while let Some((_, contract)) = requirements.next_if(|(from, _)| *from == index) {
                contracts::unrecorded_requirement(self, state, derivation, point, contract)?;
            }
            if entry == Some(index) {
                invariant::boundary::entry(self, state, point)?;
            }
            invariant::boundary::atomic_exits(self, state, derivation, point)?;
            match instruction {
                IrInstruction::Define {
                    result, operation, ..
                } => {
                    // A literal's instruction carries its enclosing node.
                    if !matches!(operation, IrOperation::Constant(_)) {
                        self.note_origin(state, point, *result, None)?;
                    }
                    self.define(state, derivation, point, *result, operation)?;
                }
                IrInstruction::Analysis(instruction) => {
                    self.instruction(state, derivation, point, instruction)?
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The facts on the edges out of `block`, and what is owed at its end.
    pub(crate) fn leave(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        block: usize,
    ) -> Result<(), StateFailure> {
        let form = state.form();
        let Some(ir) = form.blocks.get(block) else {
            return Ok(());
        };
        let id = IrBlockId::from_index(block)
            .ok_or_else(|| StateFailure("too many blocks".to_owned()))?;
        let end = Point::at(block, ir.instructions.len())?;
        let (requirements, entry) = self.entry(state, block);
        for (_, contract) in requirements
            .into_iter()
            .filter(|(from, _)| *from >= end.index)
        {
            contracts::unrecorded_requirement(self, state, derivation, end, contract)?;
        }
        if entry == Some(end.index) {
            invariant::boundary::entry(self, state, end)?;
        }
        invariant::boundary::atomic_exits(self, state, derivation, end)?;
        if let Some(record) = self.condition.take() {
            self.test(state, derivation, end, record, &ir.terminator)?;
        }
        branches::terminator(state, end, &ir.terminator)?;
        invariant::header::next(self, state, derivation, id)?;
        if let IrTerminator::Return { value, .. } = &ir.terminator {
            contracts::unrecorded_exits(self, state, derivation, end, *value)?;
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
                contracts::entry_requirement(self, state, derivation, point, *ordinal)
            }
            IrAnalysisInstruction::Proof(IrProof::Obligation { record }) => {
                self.obligation(state, derivation, point, *record)
            }
            IrAnalysisInstruction::Proof(IrProof::Postcondition { record, value }) => {
                self.exit(state, derivation, point, *record, *value)
            }
            IrAnalysisInstruction::Proof(IrProof::Separation { judgment }) => {
                separations::judge(self, state, derivation, point, *judgment)
            }
            IrAnalysisInstruction::Read { result, place, .. } => {
                if payloads::has_own_node(state, *place) {
                    self.note_origin(state, point, *result, Some(*place))?;
                }
                measures::read(state, point, *result, *place)
            }
            IrAnalysisInstruction::Literal {
                result,
                value: literal,
            } => {
                let value = state.class(*result)?;
                // A const generic is a symbolic constant [MSR-6], which has
                // one value only where its interval does.
                if let CheckedValue::Integer { .. }
                | CheckedValue::Float { .. }
                | CheckedValue::NumericIdentity { .. } = literal
                {
                    state.note_constant(value, literal.clone());
                }
                Ok(())
            }
            IrAnalysisInstruction::Borrow { result, place, .. } => {
                measures::borrow(self, state, point, *result, *place)
            }
            IrAnalysisInstruction::Call { result, call } => {
                contracts::launch(self, state, derivation, point, call)?;
                contracts::deliver(self, state, derivation, (point, point), *result, call)
            }
            IrAnalysisInstruction::ContextStart { call, .. } => {
                contracts::launch(self, state, derivation, point, call)
            }
            IrAnalysisInstruction::ContextAwait { start, result, .. } => {
                let (before, call) = contracts::started(state, *start)
                    .ok_or_else(|| StateFailure("an await has no bound start".to_owned()))?;
                contracts::deliver(self, state, derivation, (before, point), *result, call)
            }
            IrAnalysisInstruction::Construct {
                result, nominal, ..
            } => {
                invariant::boundary::construction(self, state, derivation, point, *result, *nominal)
            }
            IrAnalysisInstruction::Hold {
                root,
                new_content,
                target,
                ..
            } => invariant::boundary::hold(self, state, point, (*root, *new_content), *target),
            // [STATE-2] the block is entered only where its guard is true.
            IrAnalysisInstruction::Await { guard } => {
                let value = state.class(*guard)?;
                let facts = super::truth::facts(state, value, true)?;
                let after = Point {
                    index: point.index + 1,
                    ..point
                };
                Self::publish(state, after, facts);
                Ok(())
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
            return Err(StateFailure(format!(
                "record {record} is not the function's"
            )));
        };
        let function = self.context.function;
        match function
            .obligations
            .get(record as usize)
            .map(|entry| obligations::kind(function, entry))
        {
            // The header's batch answers it as the walk enters the header.
            Some(RecordKind::HeaderInvariant) => return Ok(()),
            Some(RecordKind::Condition) => {
                if !matches!(slot, Slot::Unowed) {
                    self.condition = Some(record);
                }
                return Ok(());
            }
            // Its judgment is answered where the places met, and the record
            // takes the answer once the walk is over.
            Some(kind) if kind.separation() => return Ok(()),
            Some(RecordKind::LocalInvariant) => {
                return invariant::local::record(self, state, derivation, point, record);
            }
            // The carried set's judgment at the record's site answers it.
            Some(
                RecordKind::CarriedRequirement | RecordKind::Construction | RecordKind::AtomicExit,
            ) => {
                return invariant::boundary::meet(self, state, point, record);
            }
            _ => {}
        }
        match obligations::record_goal(self, state, point, record)? {
            Ok(formed) => {
                let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
                    self.stop(record, Unsupported::RangeClause);
                    return Ok(());
                };
                let payload = payloads::payload(self, state, point, &formed, &judged)?;
                let outcome = judged.outcome;
                let contradictory = self.vacuous(state, derivation, point, &outcome)?;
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
            }
            Err(unsupported) => self.stop(record, unsupported),
        }
        Ok(())
    }

    /// [OP-5] judges the condition of `record`, which the match that ends its
    /// block tests, after its own evaluation and before its edges' facts, by
    /// the basis there [DER-3].
    fn test(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        record: u32,
        terminator: &IrTerminator,
    ) -> Result<(), StateFailure> {
        let IrTerminator::Match { scrutinee, .. } = terminator else {
            self.stop(record, Unsupported::NoInstruction);
            return Ok(());
        };
        let value = state.class(*scrutinee)?;
        let decided = match derivation.condition(state, point, value)? {
            Tested::Admitted => None,
            Tested::Decided(truth) => {
                let function = self.context.function;
                let mut facts = Vec::new();
                if self.condition_links.is_none() {
                    // A requirement may be all that reads a value a fact names.
                    let contracts = self.context.contracts;
                    for requirement in contracts.requirements(function.id) {
                        payloads::name_reads(self, state, point, &requirement.reads)?;
                    }
                    for fact in derivation.deciding(state, point, value, truth)? {
                        facts.push(payloads::spell_fact(self, state, point, &fact)?);
                    }
                }
                let form = state.form();
                let links = self.condition_links.get_or_insert_with(|| {
                    redundancy::conditions(form, function)
                        .into_iter()
                        .map(|at| (at.record, at))
                        .collect()
                });
                let repair = links
                    .get(&record)
                    .map(|at| redundancy::repair(state, form, function, at, truth))
                    .transpose()?;
                let site = &function.obligations[record as usize].site;
                let condition = match payloads::node_text(self, state, site) {
                    Some(text) => text,
                    None => payloads::spell(self, state, point, value)?,
                };
                Some(Box::new(DecidedCondition {
                    condition,
                    truth,
                    facts,
                    repair,
                    order: self.next_order(),
                }))
            }
        };
        self.sources.answers[record as usize] = Slot::Condition(decided);
        Ok(())
    }

    /// The answer to the record `record`, whose goal is `formed` at `point`;
    /// `None`, the record listed with why, where the goal is not formed or
    /// the derivation declines it.
    pub(crate) fn answered(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        record: u32,
        formed: Result<obligations::Formed, Unsupported>,
    ) -> Result<Option<Answer>, StateFailure> {
        let formed = match formed {
            Ok(formed) => formed,
            Err(unsupported) => {
                self.stop(record, unsupported);
                return Ok(None);
            }
        };
        let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
            self.stop(record, Unsupported::RangeClause);
            return Ok(None);
        };
        let payload = payloads::payload(self, state, point, &formed, &judged)?;
        self.answer(
            state,
            derivation,
            point,
            formed.goal,
            judged.outcome,
            payload,
        )
        .map(Some)
    }

    /// The next place in the order the walk judges goals in.
    fn next_order(&mut self) -> usize {
        self.judged += 1;
        self.judged
    }

    /// Whether the obligation of `key` is one of the checker's own records.
    pub(crate) fn owes(&self, key: &OwnKey) -> bool {
        self.sources.own.find(key).is_some()
    }

    /// The place of the own record of `key`, which every goal the walk poses
    /// beside the shared records answers.
    fn own_record(&self, key: &OwnKey) -> Result<usize, StateFailure> {
        self.sources
            .own
            .find(key)
            .ok_or_else(|| StateFailure(format!("the walk poses a goal no record is of: {key:?}")))
    }

    /// Judges the goal of the own record of `key`; `None`, the record left
    /// unanswered with why, where the derivation declines it.
    pub(crate) fn judge_own(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        key: OwnKey,
        formed: obligations::Formed,
    ) -> Result<Option<Outcome>, StateFailure> {
        let answer = self.judged_as(state, derivation, &key, None, formed)?;
        if answer.is_none() {
            self.open_own(&key, Unsupported::RangeClause);
        }
        Ok(answer.map(|answer| answer.outcome))
    }

    /// Judges the bound `formed` of a read of a clause, the own record of
    /// `key`; whether it is proved, as one that owes no bound is: a map's key
    /// selects an entry [TYPE-12].
    pub(crate) fn own_bound(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        key: OwnKey,
        formed: Result<obligations::Formed, Unsupported>,
    ) -> Result<bool, StateFailure> {
        match formed {
            Ok(formed) => {
                let formed = obligations::Formed {
                    relation: Some(key.clause.clone()),
                    ..formed
                };
                Ok(self.judge_own(state, derivation, key, formed)? == Some(Outcome::Proved))
            }
            Err(Unsupported::NoInstruction) => {
                let record = self.own_record(&key)?;
                self.sources.own_answers[record] = OwnSlot::Unowed;
                Ok(true)
            }
            Err(unsupported) => {
                self.open_own(&key, unsupported);
                Ok(false)
            }
        }
    }

    /// Judges the goal of the carried invariant's own record of `key`, which
    /// is listed under its identity `carried`; `None`, nothing answered, where
    /// the derivation declines it.
    pub(crate) fn own_carried(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        key: &OwnKey,
        formed: obligations::Formed,
        carried: (CarriedAt, Stating<'_>),
    ) -> Result<Option<Answer>, StateFailure> {
        self.judged_as(state, derivation, key, Some(carried), formed)
    }

    fn judged_as(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        key: &OwnKey,
        carried: Option<(CarriedAt, Stating<'_>)>,
        mut formed: obligations::Formed,
    ) -> Result<Option<Answer>, StateFailure> {
        let record = self.own_record(key)?;
        let kind = self.sources.own.records[record].kind;
        let point = key.point;
        let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
            return Ok(None);
        };
        if let Some((_, stated)) = &carried
            && judged.outcome != Outcome::Proved
            // No writer reads a rejection of members judged alone.
            && self.context.alone.is_none()
        {
            formed.stated = stated(self, state)?;
        }
        let payload = payloads::payload(self, state, point, &formed, &judged)?;
        let answer = self.answer(
            state,
            derivation,
            point,
            formed.goal,
            judged.outcome,
            payload,
        )?;
        self.sources.own_answers[record] = OwnSlot::Judged(Box::new(OwnGoal {
            kind,
            point,
            carried: carried.map(|(carried, _)| carried),
            answer: answer.clone(),
            owed: formed
                .site
                .zip(formed.relation)
                .map(|(site, clause)| OwedBy {
                    site,
                    clause,
                    exit: kind
                        .at_exit()
                        .then(|| obligations::exit_statement(state, point))
                        .flatten()
                        .cloned(),
                }),
        }));
        Ok(Some(answer))
    }

    /// Leaves the own record of `key` unanswered for `why`.
    pub(crate) fn open_own(&mut self, key: &OwnKey, why: Unsupported) {
        if let Some(record) = self.sources.own.find(key) {
            self.sources.own_answers[record] = OwnSlot::Unanswered(why.clone());
        }
        self.open(key.point, Some(&key.clause), why);
    }

    /// Gives `slot` to each own record of the clause at `clause` owed at
    /// `point` that has no answer.
    pub(crate) fn settle(&mut self, point: Point, clause: &NodePath, slot: &OwnSlot) {
        let own = Arc::clone(&self.sources.own);
        for (record, _) in own
            .at(point)
            .filter(|(_, record)| record.key.clause == *clause)
        {
            self.settle_one(record, slot);
        }
    }

    /// Gives `slot` to each own record owed at `point` that has no answer.
    pub(crate) fn settle_at(&mut self, point: Point, slot: &OwnSlot) {
        let own = Arc::clone(&self.sources.own);
        for (record, _) in own.at(point) {
            self.settle_one(record, slot);
        }
    }

    /// Gives `slot` to each own record of the clause at `clause` that has no
    /// answer, wherever it is owed.
    pub(crate) fn settle_everywhere(&mut self, clause: &NodePath, slot: &OwnSlot) {
        let own = Arc::clone(&self.sources.own);
        for (record, _) in own
            .records
            .iter()
            .enumerate()
            .filter(|(_, record)| record.key.clause == *clause)
        {
            self.settle_one(record, slot);
        }
    }

    fn settle_one(&mut self, record: usize, slot: &OwnSlot) {
        let answer = &mut self.sources.own_answers[record];
        if matches!(answer, OwnSlot::Missing) {
            *answer = slot.clone();
        }
    }

    /// The answer `outcome` gives `goal` at `point`, with `payload`: whether
    /// it is proved only in a contradictory state, and its place in the
    /// order the walk judges goals in.
    pub(crate) fn answer(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        goal: Goal,
        outcome: Outcome,
        payload: Option<Payload>,
    ) -> Result<Answer, StateFailure> {
        let contradictory = self.vacuous(state, derivation, point, &outcome)?;
        Ok(Answer {
            goal,
            outcome,
            contradictory,
            payload,
            order: self.next_order(),
        })
    }

    /// Judges at one exit what a postcondition reads there and then its
    /// instance, whose answer is filed under its record [REL-4, REL-6].
    fn exit(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        record: u32,
        value: IrValueId,
    ) -> Result<(), StateFailure> {
        if !matches!(
            self.sources.answers.get(record as usize),
            Some(Slot::Exits(_))
        ) {
            return Ok(());
        }
        let function = self.context.function;
        if function
            .obligations
            .get(record as usize)
            .is_some_and(|entry| {
                obligations::kind(function, entry) == RecordKind::CarriedPostcondition
            })
        {
            return invariant::boundary::meet(self, state, point, record);
        }
        let clause = obligations::postcondition(function, record)
            .and_then(|written| {
                self.context
                    .contracts
                    .postcondition(function.id, &written.selector.block)
            })
            .map(|contract| &contract.node);
        match contracts::clause_at_exit(self, state, point, record, value)? {
            Err(unsupported) => {
                if let Some(clause) = clause {
                    self.settle(point, clause, &OwnSlot::Unanswered(unsupported.clone()));
                }
                self.stop(record, unsupported);
            }
            Ok(None) => {
                if let Some(clause) = clause {
                    self.settle(point, clause, &OwnSlot::NotSelected);
                }
                self.file(record, ExitAnswer::NotSelected { point });
            }
            Ok(Some(owed)) => {
                let clause = clause.ok_or_else(|| {
                    StateFailure("a selected postcondition has no clause".to_owned())
                })?;
                for (read, formed) in owed.reads {
                    self.own_bound(state, derivation, OwnKey::read(point, clause, read), formed)?;
                }
                match self.at_exit(state, derivation, point, owed.instance)? {
                    Ok(answer) => {
                        let exit = obligations::exit_statement(state, point).cloned();
                        self.file(
                            record,
                            ExitAnswer::Judged {
                                point,
                                exit,
                                answer: Box::new(answer),
                            },
                        );
                    }
                    Err(unsupported) => self.stop(record, unsupported),
                }
            }
        }
        Ok(())
    }

    /// Files one exit's answer under `record`.
    fn file(&mut self, record: u32, answer: ExitAnswer) {
        if let Some(Slot::Exits(exits)) = self.sources.answers.get_mut(record as usize) {
            exits.push(answer);
        }
    }

    /// The answer to one goal owed at the exit `point`; why it has none,
    /// where the goal is not formed or the derivation declines it.
    fn at_exit(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        formed: Result<obligations::Formed, Unsupported>,
    ) -> Result<Result<Answer, Unsupported>, StateFailure> {
        let formed = match formed {
            Ok(formed) => formed,
            Err(unsupported) => return Ok(Err(unsupported)),
        };
        let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
            return Ok(Err(Unsupported::RangeClause));
        };
        let payload = payloads::payload(self, state, point, &formed, &judged)?;
        self.answer(
            state,
            derivation,
            point,
            formed.goal,
            judged.outcome,
            payload,
        )
        .map(Ok)
    }

    /// Whether a goal with `outcome` at `point` is proved in a contradictory
    /// state [STATE-1], where every goal is proved, where the walk is asked
    /// ([`Vacuity`]); a goal not proved is not, and is not asked about.
    fn vacuous(
        &self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        outcome: &Outcome,
    ) -> Result<Option<bool>, StateFailure> {
        Ok(match (self.context.vacuity, outcome) {
            (Vacuity::Unasked, _) => None,
            (Vacuity::Asked, Outcome::Proved) => Some(derivation.contradictory(state, point)?),
            (Vacuity::Asked, _) => Some(false),
        })
    }

    /// Lists `record` as unanswered for `why`. A member judged alone has
    /// no other reader of its records, so there a record whose proof would
    /// add a fact also counts as a fact not formed; one that guards no
    /// instruction adds none.
    pub(crate) fn stop(&mut self, record: u32, why: Unsupported) {
        let function = self.context.function;
        if self.context.alone.is_some()
            && why != Unsupported::NoInstruction
            && function
                .obligations
                .get(record as usize)
                .is_some_and(|entry| obligations::kind(function, entry).adds_a_fact())
        {
            let at = function
                .obligations
                .get(record as usize)
                .map(|entry| entry.site.clone());
            self.sources.unformed.push(Gap {
                why: why.clone(),
                at,
                fact: true,
            });
        }
        self.stops.insert(record, why);
    }

    /// Lists a fact of the clause at `at` as not formed for `why`.
    pub(crate) fn unformed(&mut self, why: Unsupported, at: Option<&NodePath>) {
        self.sources.unformed.push(Gap {
            why,
            at: at.cloned(),
            fact: true,
        });
    }

    /// Lists an obligation of the clause at `at` with no record, owed at
    /// `point`, that the walk could not form or judge for `why`. What proves
    /// or takes the clause as a fact has it as it would with the goal judged.
    pub(crate) fn open(&mut self, point: Point, at: Option<&NodePath>, why: Unsupported) {
        if self.context.alone.is_some() {
            self.sources.unjudged.push((point, why.clone()));
        }
        self.sources.unformed.push(Gap {
            why,
            at: at.cloned(),
            fact: false,
        });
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

    /// Adds `facts` from `after` on [STATE-2]. Only an operation row asks
    /// whether its point is contradictory first ([`Self::define`]).
    pub(crate) fn publish(state: &mut State<'_>, after: Point, facts: Vec<Fact>) {
        for fact in facts {
            state.add(after, fact);
        }
    }

    /// Adds `facts` on `edge` [STATE-2].
    pub(crate) fn publish_on_edge(
        state: &mut State<'_>,
        edge: EdgeId,
        facts: Vec<Fact>,
    ) -> Result<(), StateFailure> {
        for fact in facts {
            state.add_on_edge(edge, fact)?;
        }
        Ok(())
    }

    /// Whether an operation row publishes nothing at `point`, whose facts the
    /// theory step finds contradictory with no case tried [OP-17, OP-18].
    fn row_silent(
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
    ) -> Result<bool, StateFailure> {
        derivation.contradictory_with_no_case(state, point)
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
                    // Its facts hold where its result is `Ok`.
                    return Self::publish_checked(state, derivation, point, result, arguments);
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
                    && !self.domain_proved(
                        state,
                        derivation,
                        point,
                        RecordKind::IntegerDomain,
                        || {
                            operations::integer_domain(
                                *operation,
                                CheckedType::Integer(ty),
                                &operands,
                            )
                        },
                    )?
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
                let (Some(source), Some(destination)) = (
                    state.checked(*source_type),
                    state.checked(*destination_type),
                ) else {
                    return Ok(());
                };
                let operand = state.class(*value)?;
                if !self.domain_proved(
                    state,
                    derivation,
                    point,
                    RecordKind::ConversionDomain,
                    || Some(operations::conversion_domain(source, destination, operand)),
                )? {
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
                let (Some(CheckedType::Integer(source)), Some(CheckedType::Integer(destination))) = (
                    state.checked(*source_type),
                    state.checked(*destination_type),
                ) else {
                    return Ok(());
                };
                let operand = state.class(*value)?;
                let interval = derivation.interval(state, point, operand)?;
                let result = state.class(result)?;
                operations::reinterpret_facts(source, destination, operand, result, interval)
            }
            IrOperation::NumericConversion {
                mode: IrConversionMode::Checked,
                value,
                ..
            } => {
                return Self::publish_checked(
                    state,
                    derivation,
                    point,
                    result,
                    std::slice::from_ref(value),
                );
            }
            // What it states is read where its truth is.
            IrOperation::ValueEquality { .. } => return Ok(()),
            IrOperation::NumericConversion {
                mode: IrConversionMode::Wrap,
                source_type,
                destination_type,
                value,
            } => {
                let (Some(CheckedType::Integer(_)), Some(CheckedType::Integer(destination))) = (
                    state.checked(*source_type),
                    state.checked(*destination_type),
                ) else {
                    return Ok(());
                };
                let operand = state.class(*value)?;
                let result = state.class(result)?;
                let Some(constant) = operations::one(derivation.interval(state, point, operand)?)
                else {
                    return Ok(());
                };
                operations::equal(
                    &operations::sum(&[(result, 1)], 0),
                    operations::wrapped(destination, constant),
                )
            }
            _ => return Ok(()),
        };
        if !facts.is_empty() && !Self::row_silent(state, derivation, point)? {
            Self::publish(state, after, facts);
        }
        Ok(())
    }

    /// Publishes what the checked row at `point` gives where its result holds
    /// `Ok`, under that condition [OP-17].
    fn publish_checked(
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
        if Self::row_silent(state, derivation, point)? {
            return Ok(());
        }
        let facts = branches::checked_facts(state, result, &intervals)?;
        Self::publish(
            state,
            Point {
                block: point.block,
                index: point.index + 1,
            },
            facts,
        );
        Ok(())
    }

    /// Whether the domain of the partial step at `point` is proved: by the
    /// outcome of the record that guards it, or, where the shared records have
    /// none, by the answer to the checker's own.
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
        // A record that guards the step and was not judged proves nothing.
        let Some(key) = state
            .site(point)
            .map(|site| OwnKey::clause(point, &site))
            .filter(|key| self.owes(key))
        else {
            return Ok(false);
        };
        let Some(atom) = atom() else {
            self.open_own(&key, Unsupported::NoInstruction);
            return Ok(false);
        };
        let outcome = self.judge_own(
            state,
            derivation,
            key,
            obligations::Formed {
                kind,
                goal: Goal::relation(atom),
                guarded: None,
                site: None,
                clause: None,
                relation: None,
                stated: None,
            },
        )?;
        Ok(outcome == Some(Outcome::Proved))
    }

    /// The sources, each record of this block's kinds answered or listed.
    fn finish(
        mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
    ) -> Result<Sources, StateFailure> {
        separations::answer_records(&mut self)?;
        self.collect(state)?;
        if !self.exited {
            let carried = invariant::boundary::unrouted_postconditions(&self, state)?;
            self.sources.unselected_clauses.extend(carried);
        }
        self.sources.uninhabited = Self::uninhabited(state, derivation)?;
        if self.sources.uninhabited {
            self.sources.unselected.clear();
            self.sources.unselected_clauses.clear();
        }
        Ok(self.sources)
    }

    /// Whether the state at the function's entry, with every requirement
    /// added, is contradictory [STATE-1].
    fn uninhabited(
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
    ) -> Result<bool, StateFailure> {
        let Some(entry) = state.order().first().copied() else {
            return Ok(false);
        };
        let Some(block) = state.form().blocks.get(entry) else {
            return Ok(false);
        };
        let entered = payloads::entry_point(state).map_or(0, |entry| entry.index);
        let point = Point::at(entry, invariant::boundary::entry_index(block).max(entered))?;
        derivation.contradictory(state, point)
    }

    /// Lists each record left unanswered, and each postcondition record no
    /// exit selects that condition 7 of [REL-5] asks an exit for: a routed
    /// postcondition of a type invariant [INV-2] may have none. Every return
    /// owes every postcondition, so one owed nowhere is that of a body no
    /// return of which is reachable, and no exit selects it either. The
    /// record of a subscript a postcondition reads belongs to one exit, and
    /// is answered where that exit selects another variant or is not reached.
    fn collect(&mut self, state: &State<'_>) -> Result<(), StateFailure> {
        let function = self.context.function;
        let needs_exit = |record: u32| {
            obligations::postcondition(function, record)
                .is_some_and(|postcondition| !postcondition.selector.vacuous_when_unselected())
        };
        let statement = |exit: &ExitAnswer| {
            obligations::exit_statement(state, exit.point()).map(NodePath::components)
        };
        for (record, slot) in self.sources.answers.iter_mut().enumerate() {
            let record =
                u32::try_from(record).map_err(|_| StateFailure("too many records".to_owned()))?;
            match slot {
                Slot::Unanswered => {
                    let why = self.stops.remove(&record).unwrap_or(Unsupported::Unreached);
                    self.sources.unanswered.push((record, why));
                }
                Slot::Exits(exits) => {
                    exits.sort_by(|left, right| statement(left).cmp(&statement(right)));
                    let owed = self.exits.get(&record).copied().unwrap_or(0);
                    if exits.len() < owed || self.stops.contains_key(&record) {
                        let why = self.stops.remove(&record).unwrap_or(Unsupported::Unreached);
                        self.sources.unanswered.push((record, why));
                    } else if needs_exit(record)
                        && exits
                            .iter()
                            .all(|exit| matches!(exit, ExitAnswer::NotSelected { .. }))
                    {
                        self.sources.unselected.push(record);
                    }
                }
                // An input whose goal was not formed or not judged leaves
                // the record unanswered, whatever its other inputs gave.
                Slot::Inputs(_) => {
                    if let Some(why) = self.stops.remove(&record) {
                        self.sources.unanswered.push((record, why));
                    }
                }
                Slot::One(_) | Slot::Condition(_) | Slot::Unowed => {}
            }
        }
        self.sources.unselected_clauses = self
            .context
            .contracts
            .postconditions(self.context.function.id)
            .iter()
            .filter(|contract| {
                !contract.recorded() && !self.selected_clauses.contains(&contract.node)
            })
            .map(|contract| contract.node.clone())
            .collect();
        Ok(())
    }
}
