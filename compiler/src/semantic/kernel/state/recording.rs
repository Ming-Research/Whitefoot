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
use std::collections::HashMap;
use std::sync::{Arc, Mutex, PoisonError};

use super::super::derive::recording::{Summary, exercise as derivation_of};
use super::super::relation::{DomainSide, Linear, Read, Root, Step as ReadStep, Version};
use super::accesses::{AccessKind, Accessed};
use super::super::sources::audit::Audit;
use super::super::sources::contracts::ContractTable;
use super::super::derive::Outcome;
use super::super::sources::derivation::{Derivation, TypeRanges};
use super::super::sources::{self, Context, Names, Sources};
use super::{Point, State, StateFailure, Types};
use crate::ir::{
    IrAnalysisInstruction, IrFunction, IrInstruction, IrPlaceId, IrRootId, IrRootKey, IrStep, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::analysis_form::AnalysisInputs;
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{BindingId, CheckedConstant, CheckedFunction, CheckedNominal, CheckedType, FunctionId};
use crate::semantic::obligations::ObligationSubject;

/// One function's state as the hook formed and checked it.
#[derive(Clone, Debug)]
pub(crate) struct StateRecord {
    pub(crate) function: String,
    pub(crate) outcome: Result<(), StateFailure>,
    /// What the one derivation found over the state [DER-1].
    pub(crate) derivation: Result<Summary, StateFailure>,
    /// The fact sources formed over the state, once under each corpus
    /// derivation, where the recording forms them.
    pub(crate) sources: Vec<SourcesRun>,
}

/// One forming of a function's fact sources under the corpus derivation
/// whose goals all have `outcome`, and its audit.
#[derive(Clone, Debug)]
pub(crate) struct SourcesRun {
    pub(crate) outcome: Outcome,
    pub(crate) audit: Result<Audit, StateFailure>,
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
    pub(crate) constants: Vec<CheckedConstant>,
    /// The program's contracts, as the relation formation recorded them
    /// before this function was built.
    pub(crate) contracts: ContractTable,
    pub(crate) names: Names,
    pub(crate) locations: Vec<Option<(String, u64)>>,
}

impl KeptForm {
    /// The function's fact sources over `state` under `derivation`.
    pub(crate) fn sources(
        &self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
    ) -> Result<Sources, StateFailure> {
        sources::form(
            state,
            derivation,
            &Context {
                function: &self.function,
                contracts: &self.contracts,
                constants: &self.constants,
                names: &self.names,
            },
        )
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
        }
    }
}

#[derive(Default)]
struct Recorded {
    records: Vec<StateRecord>,
    keep: Vec<String>,
    /// Whether every function's form is kept.
    keep_all: bool,
    kept: Vec<KeptForm>,
    /// Whether each function's fact sources are formed as well.
    sources: bool,
    wait_restoration: bool,
    wait_summaries: Option<Vec<WaitSummary>>,
    wait_signatures: Vec<&'static str>,
}

/// Direct wait behavior read from the ordinary analysis form. The census
/// keeps this for a relay even when it needs no held-state queries there.
#[derive(Clone)]
pub(crate) struct WaitSummary {
    pub(crate) function: FunctionId,
    pub(crate) guards: Vec<WaitGuard>,
    pub(crate) has_start: bool,
    pub(crate) callees: Vec<FunctionId>,
}

#[derive(Clone)]
pub(crate) struct WaitGuard {
    pub(crate) callable: String,
    pub(crate) path: crate::NodePath,
    pub(crate) location: Option<(String, u64)>,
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

    fn restoration(names: &[&str], wait_summaries: Option<Vec<WaitSummary>>, signatures: &[&'static str]) -> Self {
        let sink = Sink(Arc::new(Mutex::new(Recorded {
            keep: names.iter().map(|name| (*name).to_owned()).collect(),
            keep_all: names.is_empty(),
            wait_restoration: true,
            wait_summaries,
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

    pub(crate) fn finish_wait_restoration(self) -> (Vec<StateRecord>, Vec<KeptForm>, Vec<WaitSummary>) {
        let mut recorded = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        (
            std::mem::take(&mut recorded.records),
            std::mem::take(&mut recorded.kept),
            recorded.wait_summaries.take().expect("a census records callable summaries"),
        )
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
    let (keep, with_sources, waits, census, annotated) = {
        let recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
        let annotated = !recorded.wait_signatures.is_empty() && (recorded.wait_signatures.contains(&function.name.as_str())
            || form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
                matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                    if (inputs.names.function)(call.callee).is_some_and(|name| name.rsplit("::").next()
                        .is_some_and(|part| recorded.wait_signatures.contains(&part))))
            }));
        (recorded.keep_all || recorded.keep.contains(&function.name), recorded.sources, recorded.wait_restoration,
            recorded.wait_summaries.is_some(), annotated)
    };
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
    };
    if waits {
        let mut shared_work = false;
        if census {
            let mut summary = wait_summary(function, form);
            for guard in &mut summary.guards {
                guard.location = (inputs.names.location)(&guard.path);
            }
            shared_work = form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
                match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Hold { .. } | IrAnalysisInstruction::Await { .. }) => true,
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => (inputs.names.supplied)(call.callee)
                        && (inputs.names.function)(call.callee).is_some_and(|name| {
                            matches!(name.rsplit("::").next(), Some("shared_new" | "cancel_source" | "cancel_state" | "cancel_fire"))
                        }),
                    _ => false,
                }
            });
            let mut kept = recorded.lock().unwrap_or_else(PoisonError::into_inner);
            kept.wait_summaries.as_mut().expect("a census records callable summaries").push(summary);
        }
        if keep && (!census || shared_work || annotated) {
            let built = crate::semantic::analysis_form::build_for_wait_restoration(function, inputs);
            let mut kept = recorded.lock().unwrap_or_else(PoisonError::into_inner);
            match built {
                Ok(form) => {
                    let (contracts, names) = source_inputs(function, &form, inputs);
                    let locations = form.analysis.nodes.iter().map(inputs.names.location).collect();
                    kept.kept.push(KeptForm {
                        function: function.clone(), form, callees: inputs.callees.to_vec(),
                        cancel_state: inputs.cancel_state,
                        nominals: types.nominals.to_vec(), elements: types.elements.to_vec(),
                        constants: inputs.constants.to_vec(), contracts, names, locations,
                    });
                }
                Err(failure) => {
                    let outcome = Err(StateFailure(format!("{failure:?}")));
                    kept.records.push(StateRecord {
                        function: function.name.clone(), outcome: outcome.clone(),
                        derivation: outcome.map(|()| unreachable!("an analysis failure")), sources: Vec::new(),
                    });
                }
            }
        }
        return;
    }
    let outcome = exercise(form, function.id, inputs.callees, types);
    let derivation = derivation_of(form, function, inputs.callees, types);
    let (contracts, names) = if keep || with_sources {
        source_inputs(function, form, inputs)
    } else {
        (ContractTable::default(), Names::default())
    };
    let runs = if with_sources {
        [
            Outcome::Proved,
            Outcome::Open { undecided: Vec::new() },
        ]
        .into_iter()
        .map(|outcome| SourcesRun {
            audit: audit_sources(function, form, inputs, &contracts, &names, outcome.clone()),
            outcome,
        })
        .collect()
    } else {
        Vec::new()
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
            constants: inputs.constants.to_vec(),
            contracts,
            names,
            locations: Vec::new(),
        });
    }
    recorded.records.push(StateRecord {
        function: function.name.clone(),
        outcome,
        derivation,
        sources: runs,
    });
}

pub(crate) fn wait_summary(function: &CheckedFunction, form: &IrFunction) -> WaitSummary {
    let mut summary = WaitSummary { function: function.id, guards: Vec::new(), has_start: !function.waiting.context_starts.is_empty(), callees: Vec::new() };
    for block in &form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => {
                    summary.guards.push(WaitGuard {
                        callable: function.name.clone(), path: form.analysis.nodes[origin.node.index()].clone(), location: None,
                    });
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                    let start = form.analysis.regions[origin.statement.index()].node.is_some_and(|node| {
                        function.waiting.context_starts.contains(&form.analysis.nodes[node.index()])
                    });
                    if !start { summary.callees.push(call.callee); }
                }
                _ => {}
            }
        }
    }
    summary
}

/// Attaches the permission pass's join plan to forms recorded during proof
/// analysis, before that pass ran.
pub(crate) fn observe_waiting(functions: &[CheckedFunction]) {
    let Some(Sink(recorded)) = current() else { return };
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    for kept in &mut recorded.kept {
        if kept.function.waiting.context_starts.is_empty() {
            continue;
        }
        let Some(function) = functions.get(kept.function.id.0 as usize) else { continue };
        if function.declaration == kept.function.declaration
            && function.symbol == kept.function.symbol
            && function.waiting.context_starts == kept.function.waiting.context_starts
        {
            kept.function.waiting.context_awaits.clone_from(&function.waiting.context_awaits);
        }
    }
}

/// The contracts the relation formation recorded so far, and the source
/// text the function's keys and payloads name things by.
fn source_inputs(function: &CheckedFunction, form: &IrFunction, inputs: &AnalysisInputs<'_>) -> (ContractTable, Names) {
    let contracts = super::super::relation::recording::current()
        .map(|sink| sink.read(ContractTable::from_records))
        .unwrap_or_default();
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
    let supplied = callees
        .iter()
        .copied()
        .chain(std::iter::once(function.id))
        .filter(|callee| (inputs.names.supplied)(*callee))
        .collect();
    let names = Names {
        module: (inputs.names.module)(function.module).unwrap_or_default(),
        function: function.name.clone(),
        functions: callees
            .into_iter()
            .filter_map(|callee| Some((callee, (inputs.names.function)(callee)?)))
            .collect(),
        nodes: form.analysis.nodes.iter().map(inputs.names.node).collect(),
        supplied,
    };
    (contracts, names)
}

/// Forms the function's fact sources under the corpus derivation whose
/// goals all have `outcome`, and audits them.
fn audit_sources(
    function: &CheckedFunction,
    form: &IrFunction,
    inputs: &AnalysisInputs<'_>,
    contracts: &ContractTable,
    names: &Names,
    outcome: Outcome,
) -> Result<Audit, StateFailure> {
    let types = Types {
        nominals: inputs.nominals,
        elements: inputs.elements,
    };
    let mut state = State::new(form, function.id, inputs.callees, types)?;
    let context = Context {
        function,
        contracts,
        constants: inputs.constants,
        names,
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
/// one, of roots its place may reach.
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
        let reads = !accesses.is_empty()
            && accesses.iter().all(|access| {
                access.kind == AccessKind::Read
                    && match &access.place {
                        Accessed::Path { root, .. } => reaches(*root),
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
                ReadStep::Index(Linear {
                    terms: vec![(index, 1)],
                    constant: 0,
                })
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
