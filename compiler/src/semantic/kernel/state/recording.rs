//! A recorder of the state of each function the active checker builds an
//! analysis phase for, for the compiler's tests: the corpus test that the
//! state answers for every form, and the tests that read one function's
//! state.
//!
//! Recording is off unless a test starts it on its thread; `check_form` then
//! forms each function's state, asks it for every place, every value and the
//! facts at every block, checks it, and changes no verdict. A worker that
//! [`crate::in_parallel`] starts records into the recording of the thread
//! that started it.

use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use super::super::relation::{DomainSide, Read, Root, Version};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrFunction, IrInstruction, IrRootKey};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::CheckedFunction;

/// One function's state as the hook formed and checked it.
#[derive(Clone, Debug)]
pub(crate) struct StateRecord {
    pub(crate) function: String,
    pub(crate) outcome: Result<(), StateFailure>,
}

/// One function a test asked to keep, with what its state is formed from.
#[derive(Clone, Debug)]
pub(crate) struct KeptForm {
    pub(crate) function: CheckedFunction,
    pub(crate) form: IrFunction,
    pub(crate) callees: Vec<EntailmentCallee>,
}

#[derive(Default)]
struct Recorded {
    records: Vec<StateRecord>,
    keep: Vec<String>,
    kept: Vec<KeptForm>,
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
    pub(crate) fn start() -> Self {
        Self::keeping(&[])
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

    pub(crate) fn finish(self) -> (Vec<StateRecord>, Vec<KeptForm>) {
        let mut recorded = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        (
            std::mem::take(&mut recorded.records),
            std::mem::take(&mut recorded.kept),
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

/// Forms and checks the state of one built function, where a test records.
pub(crate) fn observe(function: &CheckedFunction, form: &IrFunction, callees: &[EntailmentCallee]) {
    let Some(Sink(recorded)) = current() else {
        return;
    };
    let outcome = exercise(form, callees);
    let mut recorded = recorded.lock().unwrap_or_else(PoisonError::into_inner);
    if recorded.keep.contains(&function.name) {
        recorded.kept.push(KeptForm {
            function: function.clone(),
            form: form.clone(),
            callees: callees.to_vec(),
        });
    }
    recorded.records.push(StateRecord {
        function: function.name.clone(),
        outcome,
    });
}

/// Asks the state for the class of every value, the value at every place an
/// instruction reaches, the value of each root a relation could read at each
/// proof instruction, and the facts where each block begins, then checks it.
///
/// A proof instruction carries no formed relation, so the reads asked there
/// are each root's whole value at the point and each parameter's at entry.
pub(crate) fn exercise(form: &IrFunction, callees: &[EntailmentCallee]) -> Result<(), StateFailure> {
    let mut state = State::new(form, callees)?;
    let reads = scope_reads(form);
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
                    if let Some(place) = analysis.place() {
                        state.place_value(point, place)?;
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
