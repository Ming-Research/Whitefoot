//! [RANGE-5] what one iteration of a certified loop establishes by itself.
//!
//! The certificate's walks start at the loop's entry, where a header
//! invariant of the loop need not hold: it holds at an iteration because the
//! iterations before it completed. An invariant the body states may rest on
//! one, and so may an operand interval ordinary entailment read. In a loop
//! with a header invariant, each is therefore proved again in the iteration's
//! own state before the walk assumes it.

use super::super::super::model::CheckedLoopInvariant;
use super::*;

/// Whether the walk runs one iteration by itself.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Alone {
    /// Every invariant holds where it is stated.
    No,
    /// Only what this walk proves holds.
    Proved,
    /// A dry walk that learns what a loop inside writes assumes nothing, so
    /// it reaches every write.
    Nothing,
}

/// A loop inside the iteration.
pub(super) struct Inner<'loop_> {
    pub(super) entry: &'loop_ State,
    pub(super) modified: &'loop_ Modified,
    pub(super) id: CheckedLoopId,
    /// A counted loop's binder and its endpoints.
    pub(super) counted: Option<(BindingId, &'loop_ Linear, &'loop_ Linear)>,
    pub(super) body: &'loop_ [CheckedStatement],
}

impl Walker<'_> {
    pub(super) fn proves(
        &mut self,
        state: &State,
        goals: &[Literal],
        written: &[(FactId, Vec<Linear>, Vec<Linear>)],
    ) -> bool {
        goals.iter().all(|goal| {
            let (units, choices) = state.premises(&self.world);
            let mut query = Query {
                units,
                choices,
                ..Query::default()
            };
            query.units.push(negated(goal));
            matches!(
                facts::judge(
                    &mut self.world,
                    &self.facts,
                    &state.facts,
                    &state.guarded,
                    written,
                    query,
                ),
                Ok(Verdict::Refuted)
            )
        })
    }

    fn affine_holds(&mut self, state: &State, invariant: &CheckedLoopInvariant) -> bool {
        let mut scratch = state.clone();
        self.affine_relation(&mut scratch, &invariant.relation)
            .is_ok_and(|goals| self.proves(&scratch, &goals, &[]))
    }

    fn clause_holds(&mut self, state: &State, clause: &CheckedRangeClause) -> bool {
        let prior = self.issues.len();
        let mut scratch = state.clone();
        let frame = self.binding_frame(&mut scratch, clause, state);
        let held = matches!(self.holds(state, clause, &frame), Ok(None));
        self.issues.truncate(prior);
        held
    }

    /// The invariants of a loop inside that hold at its header in an
    /// iteration run by itself: the largest set whose members each hold at
    /// the entry and, assuming the set, on every backedge.
    pub(super) fn alone_invariants(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: &[CheckedRangeClause],
    ) -> (Vec<CheckedLoopInvariant>, Vec<CheckedRangeClause>) {
        if self.alone == Alone::Nothing {
            return (Vec::new(), Vec::new());
        }
        let mut first = inner.entry.clone();
        if let Some((binder, low, _)) = inner.counted {
            first.values.insert(binder, Value::Int(low.clone()));
        }
        let mut affine = affine.to_vec();
        affine.retain(|invariant| self.affine_holds(&first, invariant));
        let mut invariants = invariants.to_vec();
        invariants.retain(|clause| self.clause_holds(&first, clause));
        while !affine.is_empty() || !invariants.is_empty() {
            let before = affine.len() + invariants.len();
            let ends = self.alone_backedges(inner, &affine, &invariants);
            affine.retain(|invariant| ends.iter().all(|end| self.affine_holds(end, invariant)));
            invariants.retain(|clause| ends.iter().all(|end| self.clause_holds(end, clause)));
            if affine.len() + invariants.len() == before {
                break;
            }
        }
        (affine, invariants)
    }

    /// The states on the backedges of a loop inside, walked from a header
    /// that assumes `affine` and `invariants`.
    fn alone_backedges(
        &mut self,
        inner: &Inner<'_>,
        affine: &[CheckedLoopInvariant],
        invariants: &[CheckedRangeClause],
    ) -> Vec<State> {
        let saved_log = self.world.log.take();
        let saved_recording = self.recording.take();
        let saved_breaks = std::mem::take(&mut self.breaks);
        let saved_continues = std::mem::take(&mut self.continues);
        let cite = self.cite.clone();
        let mut header = self.header(inner.entry, inner.modified);
        let index = self.world.opaque(None);
        if let Some((binder, low, high)) = inner.counted {
            header.values.insert(binder, Value::Int(index.clone()));
            header.conds.push(literal(
                index.clone(),
                Relation::GreaterEqual,
                low.clone(),
            ));
            header
                .conds
                .push(literal(index.clone(), Relation::Less, high.clone()));
        }
        self.assume_affine(&mut header, affine);
        for clause in invariants {
            let mut scratch = header.clone();
            let frame = self.binding_frame(&mut scratch, clause, &header);
            let fact = self.add_fact(clause.clone(), frame);
            header.facts.push(fact);
        }
        self.gives.push(Vec::new());
        let end = self.block(header, inner.body);
        self.gives.pop();
        let mut ends = self.continues.remove(&inner.id.0).unwrap_or_default();
        ends.extend(end);
        if let Some((binder, ..)) = inner.counted {
            for end in &mut ends {
                let next = index
                    .plus_constant(1)
                    .unwrap_or_else(|| self.world.opaque(None));
                end.values.insert(binder, Value::Int(next));
            }
        }
        self.world.log = saved_log;
        self.recording = saved_recording;
        self.breaks = saved_breaks;
        self.continues = saved_continues;
        self.cite = cite;
        ends
    }
}
