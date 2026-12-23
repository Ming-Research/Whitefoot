//! A recorder of the state of each function the active checker builds an
//! analysis phase for, for the compiler's tests: the corpus test that the
//! state answers for every form, and the tests that read one function's
//! state.
//!
//! Recording is off unless a test starts it on its thread; `check_form` then
//! forms each function's state, asks it for every place, every value and the
//! facts at every block, checks that a relation's read of each place names
//! the value the place holds, checks the state, and changes no verdict. A
//! worker that [`crate::in_parallel`] starts records into the recording of
//! the thread that started it.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

use super::super::derive::recording::{Summary, exercise as derivation_of};
use super::super::relation::{DomainSide, Linear, Read, Root, Step as ReadStep, Version};
use super::accesses::{AccessKind, Accessed};
use super::super::sources::audit::Audit;
use super::super::sources::contracts::ContractTable;
use super::super::derive::search::Work;
use super::super::derive::{Outcome, Shortcuts};
use super::super::sources::derivation::{Derivation, TypeRanges};
use super::super::sources::obligations::{self, RecordKind};
use super::super::sources::{self, Context, Names, Sources, Vacuity};
use super::{Point, State, StateFailure, Types};
use crate::ir::{
    IrAnalysisInstruction, IrFunction, IrInstruction, IrPlaceId, IrRootId, IrRootKey, IrStep, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{BindingId, CheckedConstant, CheckedFunction, CheckedNominal, CheckedType, DerivedConst, FunctionId};

/// One function's state as the hook formed and checked it.
#[derive(Clone, Debug)]
pub(crate) struct StateRecord {
    pub(crate) function: String,
    pub(crate) outcome: Result<(), StateFailure>,
    /// What the one derivation found over the state [DER-1].
    pub(crate) derivation: Result<Summary, StateFailure>,
    /// The fact sources formed over the state, once under each corpus
    /// derivation and once judged by the one derivation, where the
    /// recording forms them.
    pub(crate) sources: Vec<SourcesRun>,
    /// The sources judged by the one derivation through the new checker's
    /// one path, where the recording forms them.
    pub(crate) judged: Option<Result<JudgedSources, StateFailure>>,
    /// What the active checker answered for each record, once its
    /// acceptance judged the function.
    pub(crate) active: Option<ActiveAnswers>,
}

/// One forming of a function's fact sources, the derivation it ran under
/// named, and its audit.
#[derive(Clone, Debug)]
pub(crate) struct SourcesRun {
    pub(crate) under: &'static str,
    pub(crate) audit: Result<Audit, StateFailure>,
}

/// The sources the one derivation judged, with each record's kind.
#[derive(Clone, Debug)]
pub(crate) struct JudgedSources {
    pub(crate) sources: Sources,
    pub(crate) kinds: Vec<RecordKind>,
    /// Each local invariant's name and the index of its answer.
    pub(crate) locals: Vec<(String, usize)>,
}

/// The active checker's answer to each record of one function.
#[derive(Clone, Debug)]
pub(crate) struct ActiveAnswers {
    /// For each record, whether the engine discharged it; `None` where it
    /// gave the record no answer.
    pub(crate) discharged: Vec<Option<bool>>,
    /// The record whose rejection the active checker reports for the
    /// function, with the rejection's kind as it reads.
    pub(crate) refused: Option<(usize, String)>,
}

/// One function a test asked to keep, with what its state is formed from.
#[derive(Clone, Debug)]
pub(crate) struct KeptForm {
    pub(crate) function: CheckedFunction,
    pub(crate) form: IrFunction,
    pub(crate) cancel_state: Option<CheckedType>,
    pub(crate) callees: Vec<EntailmentCallee>,
    pub(crate) nominals: Vec<CheckedNominal>,
    pub(crate) elements: Vec<CheckedType>,
    pub(crate) derived_consts: Vec<DerivedConst>,
    pub(crate) constants: Vec<CheckedConstant>,
    /// The program's contracts, as the relation formation formed them
    /// before this function was built.
    pub(crate) contracts: ContractTable,
    pub(crate) names: Names,
    pub(crate) locations: Vec<Option<(String, u64)>>,
}

impl KeptForm {
    /// What the function's fact sources read beside its state.
    pub(crate) fn context(&self) -> Context<'_> {
        Context {
            function: &self.function,
            contracts: &self.contracts,
            names: &self.names,
            vacuity: Vacuity::Unasked,
            alone: None,
        }
    }

    /// The function's fact sources over `state` under `derivation`.
    pub(crate) fn sources(
        &self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
    ) -> Result<Sources, StateFailure> {
        sources::form(state, derivation, &self.context())
    }

    /// The function's fact sources over `state`, judged by the one
    /// derivation with the shortcut as `shortcuts` says, and the
    /// derivation's work.
    pub(crate) fn judged(&self, state: &mut State<'_>, shortcuts: Shortcuts) -> Result<(Sources, Work), StateFailure> {
        sources::judge_state(state, &self.context(), shortcuts)
    }

    /// The function's state.
    pub(crate) fn state(&self) -> Result<State<'_>, StateFailure> {
        State::new(&self.form, self.function.id, &self.callees, self.types())
    }

    /// The program's type declarations.
    pub(crate) fn types(&self) -> Types<'_> {
        Types {
            nominals: &self.nominals,
            elements: &self.elements,
            derived_consts: &self.derived_consts,
            constants: &self.constants,
        }
    }
}

/// What a test does with each function the checker builds an analysis phase
/// for, instead of the recording's own judgments.
pub(crate) type Visitor = Arc<dyn for<'a> Fn(&CheckedFunction, &IrFunction, &AnalysisInputs<'a>) + Send + Sync>;

/// Whether a part, its index and the number of parts, holds the function of
/// a name.
type Share = fn(&str, (u64, u64)) -> bool;

#[derive(Default)]
struct Recorded {
    /// Where set, every built function is handed to it, and nothing else of
    /// the recording runs.
    visitor: Option<Visitor>,
    records: Vec<StateRecord>,
    keep: Vec<String>,
    /// Whether every function's form is kept.
    keep_all: bool,
    kept: Vec<KeptForm>,
    /// Whether each function's fact sources are formed as well.
    sources: bool,
    /// Whether the sources are only judged once through the new checker's one
    /// path, with no state exercise, no derivation summary and no audit.
    judged_only: bool,
    /// The functions a judged-only recording judges, by name: every one
    /// where unset. One left out keeps a record with no judgment.
    share: Option<Share>,
    part: (u64, u64),
    /// Where set, a judged-only recording judges the functions named alone,
    /// and asks of each goal it proves whether its state is contradictory.
    asked: Option<HashSet<String>>,
    wait_restoration: bool,
    wait_observations: Option<Vec<WaitObservation>>,
    wait_signatures: Vec<&'static str>,
}

/// Direct wait behavior read from the ordinary analysis form. The census
/// keeps this for a relay even when it needs no held-state queries there.
#[derive(Clone)]
pub(crate) struct WaitSummary {
    pub(crate) function: FunctionId,
    pub(crate) callable: String,
    pub(crate) guards: Vec<WaitGuard>,
    pub(crate) has_start: bool,
    pub(crate) callees: Vec<FunctionId>,
}

#[derive(Clone)]
pub(crate) struct WaitGuard {
    pub(crate) path: crate::NodePath,
    pub(crate) location: Option<(String, u64)>,
}

/// The guard inventory and prototype build from the same analysis of a body.
/// An empty prototype means this analysis had no restoration work to keep.
pub(crate) struct WaitObservation {
    pub(crate) summary: WaitSummary,
    pub(crate) prototype: Result<Option<Box<KeptForm>>, StateFailure>,
}

impl WaitObservation {
    pub(crate) fn form(&self) -> Option<&KeptForm> {
        self.prototype.as_ref().ok().and_then(|form| form.as_deref())
    }
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Recorded>>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Sink);

impl Recording {
    pub(crate) fn wait_restoration(names: &[&str]) -> Self {
        Self::restoration(names, None, &[])
    }

    pub(crate) fn wait_restoration_census(signatures: &[&'static str]) -> Self {
        Self::restoration(&[], Some(Vec::new()), signatures)
    }

    fn restoration(names: &[&str], wait_observations: Option<Vec<WaitObservation>>, signatures: &[&'static str]) -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            keep: names.iter().map(|name| (*name).to_owned()).collect(),
            keep_all: names.is_empty(),
            wait_restoration: true,
            wait_observations,
            wait_signatures: signatures.to_vec(),
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// A recording that also keeps the forms of the functions named `names`.
    pub(crate) fn keeping(names: &[&str]) -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            keep: names.iter().map(|name| (*name).to_owned()).collect(),
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// A recording that also keeps the form of every function.
    pub(crate) fn keeping_all() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            keep_all: true,
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// A recording that hands each built function to `visitor`, keeps no
    /// form and forms no state, fact sources or record of its own.
    pub(crate) fn visiting(
        visitor: impl for<'a> Fn(&CheckedFunction, &IrFunction, &AnalysisInputs<'a>) + Send + Sync + 'static,
    ) -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            visitor: Some(Arc::new(visitor)),
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// A recording that judges each function's fact sources once through the
    /// new checker's one path, and records what the active checker answers
    /// for each record, with no state exercise, summary or audit, no form
    /// kept and no question whether a proved goal's state is contradictory:
    /// what a comparison of the two checkers reads, at a fraction of what
    /// the corpus recording costs. [`Self::judging_asked`] asks that question
    /// where the comparison needs it.
    pub(crate) fn judging_sources() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            sources: true,
            judged_only: true,
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// [`Self::judging_sources`] over the functions `share` gives to `part`,
    /// an index and a count of parts.
    pub(crate) fn judging_part(share: Share, part: (u64, u64)) -> Self {
        let recording = Self::judging_sources();
        {
            let mut recorded = (recording.0).0.lock().unwrap_or_else(PoisonError::into_inner);
            recorded.share = Some(share);
            recorded.part = part;
        }
        recording
    }

    /// [`Self::judging_sources`] over the functions `names` holds alone, each
    /// goal it proves asked whether its state is contradictory.
    pub(crate) fn judging_asked(names: HashSet<String>) -> Self {
        let recording = Self::judging_sources();
        (recording.0).0.lock().unwrap_or_else(PoisonError::into_inner).asked = Some(names);
        recording
    }

    /// A recording that also forms each function's fact sources, once under
    /// each corpus derivation, and keeps the form of every function, for
    /// the corpus tests that judge the kept forms.
    pub(crate) fn with_sources_and_forms() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            sources: true,
            keep_all: true,
            ..Recorded::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn finish(self) -> (Vec<StateRecord>, Vec<KeptForm>) {
        let mut recorded = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        (
            std::mem::take(&mut recorded.records),
            std::mem::take(&mut recorded.kept),
        )
    }

    pub(crate) fn finish_wait_restoration(self) -> Vec<WaitObservation> {
        let mut recorded = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        recorded.wait_observations.take().expect("a census records each wait analysis")
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        join(None);
    }
}

/// The recording of this thread, for a worker it starts.
pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

/// Records on this thread into `sink` from now on.
pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

/// Forms and checks the state of one built function, where a test records,
/// and its fact sources where the recording forms them.
pub(crate) fn observe(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) {
    let Some(Sink(recorded)) = current() else {
        return;
    };
    let visitor = recorded.lock().unwrap_or_else(PoisonError::into_inner).visitor.clone();
    if let Some(visitor) = visitor {
        visitor(function, form, inputs);
        return;
    }
    let (judged_only, held, vacuity) = {
        let recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
        match &recorded.asked {
            Some(names) => (recorded.judged_only, names.contains(&function.name), Vacuity::Asked),
            None => (
                recorded.judged_only,
                recorded.share.is_none_or(|share| share(&function.name, recorded.part)),
                Vacuity::Unasked,
            ),
        }
    };
    if judged_only {
        let judged = held.then(|| {
            sources::judged(function, form, inputs, Shortcuts::On, vacuity).map(|(sources, _)| JudgedSources {
                kinds: function.obligations.iter().map(|record| obligations::kind(function, record)).collect(),
                sources,
                locals: Vec::new(),
            })
        });
        recorded.lock().unwrap_or_else(PoisonError::into_inner).records.push(StateRecord {
            function: function.name.clone(),
            outcome: Ok(()),
            derivation: Err(StateFailure("not exercised".to_owned())),
            sources: Vec::new(),
            judged,
            active: None,
        });
        return;
    }
    let (keep, with_sources, waits, census, annotated) = {
        let recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
        let annotated = !recorded.wait_signatures.is_empty() && (recorded.wait_signatures.contains(&function.name.as_str())
            || form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
                matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }
                    | IrAnalysisInstruction::ContextStart { call, .. })
                    if (inputs.names.function)(call.callee).is_some_and(|name| name.rsplit("::").next()
                        .is_some_and(|part| recorded.wait_signatures.contains(&part))))
            }));
        (recorded.keep_all || recorded.keep.contains(&function.name), recorded.sources, recorded.wait_restoration,
            recorded.wait_observations.is_some(), annotated)
    };
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
        derived_consts: inputs.derived_consts,
        constants: inputs.constants,
    };
    if waits {
        if census {
            let mut summary = wait_summary(function, form);
            for guard in &mut summary.guards {
                guard.location = (inputs.names.location)(&guard.path);
            }
            let shared_work = form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
                match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Hold { .. } | IrAnalysisInstruction::Await { .. }) => true,
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => (inputs.names.supplied)(call.callee)
                        && (inputs.names.function)(call.callee).is_some_and(|name| {
                            matches!(name.rsplit("::").next(), Some("shared_new" | "cancel_source" | "cancel_state" | "cancel_fire"))
                        }),
                    _ => false,
                }
            });
            let prototype = if keep && (shared_work || annotated) {
                build_wait_form(function, inputs).map(|form| Some(Box::new(form)))
            } else {
                Ok(None)
            };
            let mut kept = recorded.lock().unwrap_or_else(PoisonError::into_inner);
            kept.wait_observations.as_mut().expect("a census records each wait analysis")
                .push(WaitObservation { summary, prototype });
        } else if keep {
            let built = build_wait_form(function, inputs);
            let mut kept = recorded.lock().unwrap_or_else(PoisonError::into_inner);
            match built {
                Ok(form) => kept.kept.push(form),
                Err(error) => {
                    let outcome = Err(error);
                    kept.records.push(StateRecord {
                        function: function.name.clone(), outcome: outcome.clone(),
                        derivation: outcome.map(|()| unreachable!("an analysis failure")), sources: Vec::new(),
                        judged: None, active: None,
                    });
                }
            }
        }
        return;
    }
    let outcome = exercise(form, function.id, inputs.callees, types);
    let derivation = derivation_of(form, function, inputs.callees, types);
    let names = if keep || with_sources {
        Names::of(function, form, inputs)
    } else {
        Names::default()
    };
    let (runs, judged) = if with_sources {
        let mut runs = [
            ("the types' ranges, every goal proved", Outcome::Proved),
            ("the types' ranges, every goal open", Outcome::Open { undecided: Vec::new() }),
        ]
        .into_iter()
        .map(|(under, outcome)| SourcesRun {
            audit: audit_sources(function, form, inputs, &names, outcome),
            under,
        })
        .collect::<Vec<_>>();
        let judged = judge_twice(function, form, inputs);
        runs.push(SourcesRun {
            under: "the one derivation",
            audit: judged.as_ref().map(|(_, audit)| audit.clone()).map_err(Clone::clone),
        });
        (runs, Some(judged.map(|(judged, _)| judged)))
    } else {
        (Vec::new(), None)
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if keep {
        recorded.kept.push(KeptForm {
            function: function.clone(),
            form: form.clone(),
            cancel_state: inputs.cancel_state,
            callees: inputs.callees.to_vec(),
            nominals: types.nominals.to_vec(),
            elements: types.elements.to_vec(),
            derived_consts: types.derived_consts.to_vec(),
            constants: inputs.constants.to_vec(),
            contracts: inputs.contracts.clone(),
            names,
            locations: Vec::new(),
        });
    }
    recorded.records.push(StateRecord {
        function: function.name.clone(),
        outcome,
        derivation,
        sources: runs,
        judged,
        active: None,
    });
}

fn build_wait_form(function: &CheckedFunction, inputs: &AnalysisInputs<'_>) -> Result<KeptForm, StateFailure> {
    let form = crate::semantic::analysis_form::build_for_wait_restoration(function, inputs)
        .map_err(|failure| StateFailure(format!("{failure:?}")))?;
    let names = Names::of(function, &form, inputs);
    let locations = form.analysis.nodes.iter().map(inputs.names.location).collect();
    Ok(KeptForm {
        function: function.clone(), form, callees: inputs.callees.to_vec(), cancel_state: inputs.cancel_state,
        nominals: inputs.nominals.to_vec(), elements: inputs.elements.to_vec(), constants: inputs.constants.to_vec(),
        derived_consts: inputs.derived_consts.to_vec(),
        contracts: inputs.contracts.clone(), names, locations,
    })
}

pub(crate) fn wait_summary(function: &CheckedFunction, form: &IrFunction) -> WaitSummary {
    let mut summary = WaitSummary {
        function: function.id, callable: function.name.clone(), guards: Vec::new(),
        has_start: !function.waiting.context_starts.is_empty(), callees: Vec::new(),
    };
    for block in &form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => {
                    summary.guards.push(WaitGuard {
                        path: form.analysis.nodes[origin.node.index()].clone(), location: None,
                    });
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => summary.callees.push(call.callee),
                _ => {}
            }
        }
    }
    summary
}

/// The sources of the function judged by the one derivation through
/// [`sources::judged`], twice, the second time on a state formed again, and
/// audited: a difference between the two is a failure.
fn judge_twice(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
) -> Result<(JudgedSources, Audit), StateFailure> {
    let (first, mut state) = sources::judged(function, form, inputs, Shortcuts::On, Vacuity::Asked)?;
    let (second, _) = sources::judged(function, form, inputs, Shortcuts::On, Vacuity::Asked)?;
    let differs = |left: &dyn std::fmt::Debug, right: &dyn std::fmt::Debug| format!("{left:?}") != format!("{right:?}");
    if let Some(record) = (0..first.answers.len().max(second.answers.len()))
        .find(|index| differs(&first.answers.get(*index), &second.answers.get(*index)))
    {
        return Err(StateFailure(format!(
            "a second judgment of record {record} differs: {:?} against {:?}",
            first.answers.get(record),
            second.answers.get(record)
        )));
    }
    if differs(&first, &second) {
        return Err(StateFailure(format!(
            "a second judgment of the sources differs: {first:?} against {second:?}"
        )));
    }
    let audit = sources::audit::audit(&mut state, function, &first)?;
    let kinds = function
        .obligations
        .iter()
        .map(|record| obligations::kind(function, record))
        .collect();
    let mut locals = Vec::new();
    for instruction in form.blocks.iter().flat_map(|body| &body.instructions) {
        if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(crate::ir::IrProof::SourceProof(proof))) = instruction
            && let Some(index) = function.obligations.iter().position(|record| {
                record.site == proof.node_path && obligations::kind(function, record) == RecordKind::LocalInvariant
            })
        {
            locals.push((proof.name.clone(), index));
        }
    }
    Ok((JudgedSources { sources: first, kinds, locals }, audit))
}

/// Records what the active checker answered for each record of `function`
/// once its acceptance judged it, where a test records with the fact
/// sources, and the record whose rejection it reports, with that
/// rejection's kind as it reads.
pub(crate) fn answered(function: &CheckedFunction, refused: Option<(usize, String)>) {
    let Some(Sink(recorded)) = current() else {
        return;
    };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if !recorded.sources {
        return;
    }
    let entailment = &function.entailment;
    let discharged = entailment
        .answers
        .iter()
        .map(|answer| answer.map(|answer| answer.discharged(entailment)))
        .collect();
    if let Some(record) = recorded
        .records
        .iter_mut()
        .rev()
        .find(|record| record.function == function.name)
    {
        record.active = Some(ActiveAnswers { discharged, refused });
    }
}

/// Forms the function's fact sources under the corpus derivation whose
/// goals all have `outcome`, and audits them.
fn audit_sources(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
    names: &Names,
    outcome: Outcome,
) -> Result<Audit, StateFailure> {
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
        names,
        vacuity: Vacuity::Unasked,
        alone: None,
    };
    let formed = sources::form(&mut state, &mut TypeRanges { outcome }, &context)?;
    sources::audit::audit(&mut state, function, &formed)
}

/// Asks the state for the class of every value, the value at every place an
/// instruction reaches, each instruction's accesses, the value of each root a
/// relation could read at each proof instruction, and the facts where each
/// block begins, then checks it.
///
/// A proof instruction carries no formed relation, so the reads asked there
/// are each root's whole value at the point and each parameter's at entry.
/// The value a read with steps names is checked against the place an
/// instruction reaches: [`check_read`].
pub(crate) fn exercise(
    form: &IrFunction,
    function: FunctionId,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<(), StateFailure> {
    let mut state = State::new(form, function, callees, types)?;
    let reads = scope_reads(form);
    let read_places = form
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. }) => Some((*result, *place)),
            _ => None,
        })
        .collect::<HashMap<_, _>>();
    for (block, body) in form.blocks.iter().enumerate() {
        let entry = Point::at(block, 0)?;
        if !state.reachable(entry.block) {
            continue;
        }
        for (value, _) in &body.parameters {
            state.class(*value)?;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let point = Point::at(block, index)?;
            match instruction {
                IrInstruction::Define { result, .. } => {
                    state.class(*result)?;
                }
                IrInstruction::Analysis(analysis) => {
                    for result in analysis.results() {
                        state.class(result)?;
                    }
                    check_accesses(&mut state, form, point, analysis)?;
                    if let Some(place) = analysis.place() {
                        state.place_value(point, place)?;
                        check_read(&mut state, form, &read_places, point, place)?;
                    }
                    if analysis.is_proof() {
                        for read in &reads {
                            state.value_of(point, read)?;
                        }
                    }
                }
                IrInstruction::IndexedMark { .. }
                | IrInstruction::StoreSlice { .. }
                | IrInstruction::Store { .. }
                | IrInstruction::Drops(_) => {}
            }
        }
        state.facts(entry)?;
    }
    state.validate()
}

/// [GRAM-13] An instruction's accesses agree with what it does: every root a
/// write, a call, a rebinding or a hold gives a new content has a write or a
/// consumption that may lie in it, and a read's accesses are reads, at least
/// one, of roots its place may reach or, where it is an entry a key selects,
/// of what the key names.
fn check_accesses(
    state: &mut State<'_>,
    form: &IrFunction,
    point: Point,
    instruction: &IrAnalysisInstruction,
) -> Result<(), StateFailure> {
    let accesses = state.accesses(point)?;
    if !matches!(instruction, IrAnalysisInstruction::EntryContent { .. }) {
        for written in instruction.new_contents() {
            if !accesses
                .iter()
                .any(|access| access.kind.writes() && access.place.may_reach(written.root))
            {
                return Err(StateFailure(format!(
                    "root {} takes a new content at {point:?} with no write access: {accesses:?}",
                    written.root.0
                )));
            }
        }
    }
    if let IrAnalysisInstruction::Read { place, .. } = instruction {
        let ir_place = &form.analysis.places[place.index()];
        let reaches = |root: IrRootId| root == ir_place.base || ir_place.possible_roots.contains(&root);
        let keyed = ir_place
            .steps
            .iter()
            .any(|step| matches!(step, IrStep::Index { offset, .. } if state.is_key(*offset)));
        let reads = accesses.iter().any(|access| match &access.place {
            Accessed::Places { roots, .. } => roots.iter().copied().any(reaches),
            Accessed::Unresolved { .. } => true,
        }) && accesses.iter().all(|access| {
                access.kind == AccessKind::Read
                    && match &access.place {
                        Accessed::Places { roots, .. } => keyed || roots.iter().copied().all(reaches),
                        Accessed::Unresolved { .. } => true,
                    }
            });
        if !reads {
            return Err(StateFailure(format!(
                "the read of place {} at {point:?} has the accesses {accesses:?}",
                place.0
            )));
        }
    }
    Ok(())
}

/// The relation root of `binding`: its parameter position, or the local.
fn binding_root(state: &State<'_>, binding: BindingId) -> Root {
    (0..u32::MAX)
        .map_while(|position| state.parameter_binding(position).map(|found| (position, found)))
        .find(|(_, found)| *found == binding)
        .map_or(Root::Local(binding), |(position, _)| Root::Parameter(position))
}

/// The read of a whole binding that `value` was read from, where it was.
fn binding_read(
    state: &State<'_>,
    form: &IrFunction,
    read_places: &HashMap<IrValueId, IrPlaceId>,
    value: IrValueId,
) -> Option<Read> {
    let place = form.analysis.places.get(read_places.get(&value)?.index())?;
    let IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) = form.analysis.roots.get(place.base.index())?.key else {
        return None;
    };
    place.steps.is_empty().then(|| Read {
        root: binding_root(state, binding),
        steps: Vec::new(),
        version: Version::AtPoint,
        domain: DomainSide::ProvedBefore,
    })
}

/// Whether `root` holds its entry content at `point`.
fn at_entry(state: &State<'_>, root: IrRootId, point: Point) -> bool {
    state
        .entry_content(root)
        .is_some_and(|entry| state.content_at(root, point) == Some(entry))
}

/// [REL-1] A relation's read of a place names the value the place holds: for
/// a place rooted at a binding whose every step a read spells, each subscript
/// a binding's value, `value_of` at the point, and at entry while every root
/// it passes holds its entry content, gives the value `place_value` gives,
/// where both give one.
fn check_read(
    state: &mut State<'_>,
    form: &IrFunction,
    read_places: &HashMap<IrValueId, IrPlaceId>,
    point: Point,
    place: IrPlaceId,
) -> Result<(), StateFailure> {
    let Some(ir_place) = form.analysis.places.get(place.index()) else {
        return Ok(());
    };
    let Some(base) = form.analysis.roots.get(ir_place.base.index()) else {
        return Ok(());
    };
    let binding = match base.key {
        IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => binding,
        IrRootKey::Holder(binding) if matches!(ir_place.steps.first(), Some(IrStep::Referent)) => binding,
        _ => return Ok(()),
    };
    let mut steps = Vec::with_capacity(ir_place.steps.len());
    for step in &ir_place.steps {
        steps.push(match *step {
            IrStep::Referent => ReadStep::Referent,
            IrStep::Field(field) => ReadStep::Field(field),
            IrStep::Payload { variant, field } => ReadStep::Payload { variant, field },
            // A read keys a `Box`'s `inner` as its field 0.
            IrStep::Deref => ReadStep::Field(0),
            IrStep::Measure(measure) => ReadStep::Measure(measure),
            IrStep::Index { offset, .. } => {
                let Some(index) = binding_read(state, form, read_places, offset) else {
                    return Ok(());
                };
                // The read names the binding's value here: compare only where
                // it is the place's subscript.
                if state.value_of(point, &index)? != Some(state.class(offset)?) {
                    return Ok(());
                }
                ReadStep::Index(Linear::term(index))
            }
            IrStep::Page(_) | IrStep::Range { .. } | IrStep::All => return Ok(()),
        });
    }
    let Some(held) = state.place_value(point, place)? else {
        return Ok(());
    };
    let root = binding_root(state, binding);
    let storage = form
        .analysis
        .roots
        .iter()
        .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        .and_then(IrRootId::from_index);
    let mut versions = vec![Version::AtPoint];
    if at_entry(state, ir_place.base, point) && storage.is_some_and(|storage| at_entry(state, storage, point)) {
        versions.push(Version::Entry);
    }
    for version in versions {
        let read = Read {
            root: root.clone(),
            steps: steps.clone(),
            version,
            domain: DomainSide::ProvedBefore,
        };
        if let Some(named) = state.value_of(point, &read)?
            && named != held
        {
            return Err(StateFailure(format!(
                "the read {read:?} names {:?} where its place holds {:?}",
                state.node(named),
                state.node(held)
            )));
        }
    }
    Ok(())
}

/// The whole-value reads of every binding at the point, and of every
/// parameter at entry.
fn scope_reads(form: &IrFunction) -> Vec<Read> {
    let read = |root: Root, version: Version| Read {
        root,
        steps: Vec::new(),
        version,
        domain: DomainSide::ProvedBefore,
    };
    let mut reads = Vec::new();
    for root in &form.analysis.roots {
        if let IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) = root.key {
            reads.push(read(Root::Local(binding), Version::AtPoint));
        }
    }
    let entered = form.blocks.first().map_or(0, |block| {
        block
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::EntryContent { .. })
                )
            })
            .count()
    });
    for position in 0..u32::try_from(entered).unwrap_or(u32::MAX) {
        reads.push(read(Root::Parameter(position), Version::Entry));
    }
    reads
}
