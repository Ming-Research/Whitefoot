//! C7's local invariants [INV-1] as the derivation's tests give them until
//! #474's own replace them: each judged at its point by the derivation the
//! fact sources' walk runs under, its relation, as the new formation formed
//! it, published after it where it is proved. Every other fact is the fact
//! sources' own, judged by the one derivation.

use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::relation::recording::{FormationRecord, Site};
use crate::semantic::kernel::sources::derivation::Derivation;
use crate::semantic::kernel::sources::{Goal, LocalInvariants};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::CheckedSourceProof;

use super::{formed, over_values};

/// Each local invariant judged where the walk reaches it, with its outcome
/// kept in program order.
struct Invariants<'r> {
    records: &'r [FormationRecord],
    outcomes: Vec<(String, Outcome)>,
}

impl LocalInvariants for Invariants<'_> {
    fn invariant(
        &mut self,
        state: &mut State<'_>,
        derivation: &mut dyn Derivation,
        point: Point,
        proof: &CheckedSourceProof,
    ) -> Result<(), StateFailure> {
        let goal = over_values(state, point, formed(self.records, Site::LocalInvariant, &proof.node_path));
        let outcome = derivation
            .judge(state, point, &Goal::relation(goal.clone()))?
            .map_or(Outcome::Open { undecided: Vec::new() }, |judged| judged.outcome);
        if outcome == Outcome::Proved {
            let after = Point {
                block: point.block,
                index: point.index + 1,
            };
            state.add(after, Fact::Relation(goal));
        }
        self.outcomes.push((proof.name.clone(), outcome));
        Ok(())
    }
}

/// What one walk found.
pub(super) struct Walked {
    /// Each local invariant's outcome at its point, in program order.
    pub(super) invariants: Vec<(String, Outcome)>,
    /// The derivation's work over the walk, the joins' bounds included.
    pub(super) work: Work,
    /// The joins' share of it.
    pub(super) joins: Work,
}

/// The fact sources' walk over `kept`'s state `state`, judged by the one
/// derivation with the shortcut as `shortcuts` says, each local invariant
/// judged at its point.
pub(super) fn walk(kept: &KeptForm, records: &[FormationRecord], state: &mut State<'_>, shortcuts: Shortcuts) -> Walked {
    let mut invariants = Invariants {
        records,
        outcomes: Vec::new(),
    };
    let (sources, work) = kept
        .judged(state, shortcuts, &mut invariants)
        .unwrap_or_else(|failure| panic!("the sources of {} form: {failure:?}", kept.function.name));
    assert!(
        sources.unrecorded.is_empty(),
        "every goal the walk reaches has a record: {:?}",
        sources.unrecorded
    );
    Walked {
        invariants: invariants.outcomes,
        work,
        joins: state.join_work(),
    }
}
