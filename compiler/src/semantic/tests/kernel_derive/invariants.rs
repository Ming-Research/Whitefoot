//! The fact sources' walk over a kept function, judged by the one
//! derivation, as the derivation's tests read it: each local invariant
//! [REL-3] judged at its point, its outcome by its name, and the
//! derivation's work.

use std::collections::HashMap;

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof};
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::sources::Slot;
use crate::semantic::kernel::sources::obligations::{self, RecordKind};
use crate::semantic::kernel::state::State;
use crate::semantic::kernel::state::recording::KeptForm;

/// What one walk found.
pub(super) struct Walked {
    /// Each local invariant's outcome at its point, in the order the walk
    /// judged them.
    pub(super) invariants: Vec<(String, Outcome)>,
    /// The derivation's work over the walk, the joins' bounds included.
    pub(super) work: Work,
    /// The joins' share of it.
    pub(super) joins: Work,
}

/// The fact sources' walk over `kept`'s state `state`, judged by the one
/// derivation with the shortcut as `shortcuts` says; every local invariant
/// is answered.
pub(super) fn walk(kept: &KeptForm, state: &mut State<'_>, shortcuts: Shortcuts) -> Walked {
    let (sources, work) = kept.judged(state, shortcuts).unwrap_or_else(|failure| {
        panic!("the sources of {} form: {failure:?}", kept.function.name)
    });
    assert_eq!(
        sources.unanswered_own().count(),
        0,
        "each of the checker's own records is answered: {:?}",
        sources.own_answers
    );
    let names = kept
        .form
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                Some((&proof.node_path, proof.name.clone()))
            }
            _ => None,
        })
        .collect::<HashMap<_, _>>();
    let mut invariants = Vec::new();
    for (record, entry) in kept.function.obligations.iter().enumerate() {
        if obligations::kind(&kept.function, entry) != RecordKind::LocalInvariant {
            continue;
        }
        let name = names
            .get(&entry.site)
            .unwrap_or_else(|| panic!("record {record} is a local invariant's: {entry:?}"));
        let Some(Slot::One(answer)) = sources.answers.get(record) else {
            panic!(
                "the local invariant {name} is answered: {:?}, unanswered {:?}",
                sources.answers.get(record),
                sources.unanswered
            );
        };
        invariants.push((answer.order, name.clone(), answer.outcome.clone()));
    }
    invariants.sort_by_key(|(order, _, _)| *order);
    Walked {
        invariants: invariants
            .into_iter()
            .map(|(_, name, outcome)| (name, outcome))
            .collect(),
        work,
        joins: state.join_work(),
    }
}
