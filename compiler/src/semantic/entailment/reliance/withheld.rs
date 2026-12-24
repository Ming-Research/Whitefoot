//! [PAR-1] The facts a pair's separation is proved without, where it can be:
//! those of the layers the pair lies in.
//!
//! These are what the statements before the pair establish in its own block,
//! what those before each match around it establish in theirs, up to the
//! first other form around the pair, and what may rest on a written invariant
//! of a loop around it. The walk asks this while it stands at the pair, from
//! the marks it has set so far.

use std::collections::HashMap;
use std::ops::Range;

use super::super::super::model::CheckedFunction;
use super::super::state::{DerivationId, DerivationLedger, FlowEventId};
use super::super::{JoinedSourceProofProvenance, SourceAffineFactRef, SourceProofOutcome};
use super::{Body, InvariantSource, Item, Position, Sources, StatementMark};
use crate::NodePath;

/// What the walk has recorded when it reaches a pair.
pub(in crate::semantic::entailment) struct WalkSoFar<'a> {
    pub(in crate::semantic::entailment) marks: &'a [StatementMark],
    pub(in crate::semantic::entailment) source_proofs: &'a [SourceProofOutcome],
    pub(in crate::semantic::entailment) source_proof_derivations: &'a [Vec<DerivationId>],
    pub(in crate::semantic::entailment) joined_source_proofs: &'a [JoinedSourceProofProvenance],
}

pub(in crate::semantic::entailment) struct Withheld<'a> {
    marks: &'a [StatementMark],
    positions: HashMap<&'a [u32], Position>,
    invariants: HashMap<FlowEventId, InvariantSource>,
    /// Each local invariant's position and AUTO proofs, by source ordinal.
    source_proofs: Vec<(Position, &'a [DerivationId])>,
    joined: &'a [JoinedSourceProofProvenance],
    loops: HashMap<super::CheckedLoopId, Position>,
    /// The walks of the statements before the pair, and of those before each
    /// match around it.
    earlier: Vec<Range<Position>>,
    /// The first position whose facts may be withheld. What the walk cannot
    /// look into from here on may rest on one of them.
    first: Position,
    /// The nodes that existed there, none of which rests on such a fact.
    nodes: usize,
    /// Whether each node looked at rests on a withheld fact.
    rests: HashMap<u32, bool>,
}

impl<'a> Withheld<'a> {
    /// None where no layer around the pair `site` begins can bar its
    /// separation: no match around it follows a statement, and no loop around
    /// it has a written invariant.
    pub(in crate::semantic::entailment) fn around(
        site: &NodePath,
        function: &CheckedFunction,
        walk: &WalkSoFar<'a>,
        invariant_events: &[(FlowEventId, InvariantSource)],
    ) -> Option<Self> {
        let body = Body::of(
            function.body.as_deref().unwrap_or_default(),
            &function.range_facts.loops,
        );
        let around = body.around(site);
        let carrying = body
            .loops
            .iter()
            .filter(|entry| entry.carries && site.components().starts_with(entry.path.components()))
            .collect::<Vec<_>>();
        if around.is_empty() && carrying.is_empty() {
            return None;
        }
        let mut positions = HashMap::new();
        for (ordinal, mark) in walk.marks.iter().enumerate() {
            let position = Position::try_from(ordinal + 1).ok()?;
            if positions.insert(mark.path.components(), position).is_some() {
                return None;
            }
        }
        let position = |path: &NodePath| positions.get(path.components()).copied();
        let own = body
            .sites
            .get(site)
            .and_then(|statement| body.index.get(statement.statement_path().components()))
            .copied()
            .filter(|(_, index)| *index > 0);
        let earlier = around
            .into_iter()
            .chain(own)
            .map(|(block, index)| {
                let statements = &body.blocks[block];
                Some(
                    position(statements[0].statement_path())?
                        ..position(statements[index].statement_path())?,
                )
            })
            .collect::<Option<Vec<_>>>()?;
        let first = earlier
            .iter()
            .map(|walked| Some(walked.start))
            .chain(carrying.iter().map(|entry| position(entry.path)))
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .min()?;
        let loops = body
            .loops
            .iter()
            .filter_map(|entry| Some((entry.id, position(entry.path)?)))
            .collect();
        let source_proofs = walk
            .source_proofs
            .iter()
            .zip(walk.source_proof_derivations)
            .map(|(proof, derivations)| {
                (
                    position(&proof.node_path).unwrap_or(Position::MAX),
                    derivations.as_slice(),
                )
            })
            .collect();
        Some(Self {
            nodes: walk.marks[first as usize - 1].nodes,
            marks: walk.marks,
            positions,
            invariants: invariant_events.iter().copied().collect(),
            source_proofs,
            joined: walk.joined_source_proofs,
            loops,
            earlier,
            first,
            rests: HashMap::new(),
        })
    }

    /// Whether the proof `root` rests on a withheld fact.
    pub(in crate::semantic::entailment) fn reached_by(
        &mut self,
        ledger: &DerivationLedger,
        root: DerivationId,
    ) -> bool {
        self.any_reached(ledger, vec![root])
    }

    /// Whether the invariant conclusion `source` rests on a withheld fact.
    pub(in crate::semantic::entailment) fn stated_by(
        &mut self,
        ledger: &DerivationLedger,
        source: SourceAffineFactRef,
    ) -> bool {
        let mut proofs = Vec::new();
        self.premise(source, &mut proofs) || self.any_reached(ledger, proofs)
    }

    fn any_reached(&mut self, ledger: &DerivationLedger, roots: Vec<DerivationId>) -> bool {
        // The nodes being looked at, each with the proofs of it still to
        // look at.
        let mut open = vec![(None, roots)];
        while let Some((node, pending)) = open.last_mut() {
            let node: Option<u32> = *node;
            let Some(parent) = pending.pop() else {
                if let Some(node) = node {
                    self.rests.insert(node, false);
                }
                open.pop();
                continue;
            };
            if (parent.0 as usize) < self.nodes {
                continue;
            }
            // A proof the walk cannot follow rests on everything.
            let mut reached = node.is_some_and(|node| parent.0 >= node);
            if !reached {
                match self.rests.get(&parent.0) {
                    Some(rests) => reached = *rests,
                    None => {
                        let mut parents = Vec::new();
                        reached = self.states(ledger, parent, &mut parents);
                        if reached {
                            self.rests.insert(parent.0, true);
                        } else {
                            open.push((Some(parent.0), parents));
                        }
                    }
                }
            }
            if reached {
                self.rests
                    .extend(open.iter().filter_map(|(node, _)| Some(((*node)?, true))));
                return true;
            }
        }
        false
    }

    /// Whether the node `id` itself states a withheld fact, adding the proofs
    /// it stands for to `proofs`.
    fn states(
        &self,
        ledger: &DerivationLedger,
        id: DerivationId,
        proofs: &mut Vec<DerivationId>,
    ) -> bool {
        let (items, references) = Sources {
            ledger,
            invariants: &self.invariants,
        }
        .items_of(id);
        proofs.extend(references);
        items.into_iter().any(|item| match item {
            Item::Event(event) => {
                let created = event.0 as usize;
                let walked = self.marks.partition_point(|mark| mark.events <= created);
                let stated = ledger
                    .events
                    .get(created)
                    .and_then(|recorded| recorded.node_path.as_ref())
                    .map_or(0, |path| self.path_position(path));
                self.holds(Position::try_from(walked).map_or(Position::MAX, |at| at.max(stated)))
            }
            Item::Path(path) => self.holds(self.path_position(path)),
            Item::Invariant(Some(InvariantSource::SourceProof(ordinal)), _) => {
                self.source_proof(ordinal, proofs)
            }
            Item::Invariant(Some(InvariantSource::Loop(id)), _) => self.loop_invariant(id),
            Item::Invariant(None, _) => true,
            Item::Premise(source) => self.premise(source, proofs),
        })
    }

    fn holds(&self, position: Position) -> bool {
        self.earlier.iter().any(|walked| walked.contains(&position))
    }

    /// The position of the innermost walked statement holding `path`, or 0.
    fn path_position(&self, path: &NodePath) -> Position {
        let components = path.components();
        (1..=components.len())
            .rev()
            .find_map(|length| self.positions.get(&components[..length]).copied())
            .unwrap_or(0)
    }

    fn premise(&self, source: SourceAffineFactRef, proofs: &mut Vec<DerivationId>) -> bool {
        match source {
            SourceAffineFactRef::LoopInvariant(invariant) => self.loop_invariant(invariant.loop_id),
            SourceAffineFactRef::SourceProof { source_ordinal } => {
                self.source_proof(source_ordinal, proofs)
            }
            SourceAffineFactRef::JoinedSourceProof { join_ordinal } => {
                self.joined.get(join_ordinal as usize).is_none_or(|joined| {
                    joined
                        .predecessors
                        .iter()
                        .any(|predecessor| self.premise(*predecessor, proofs))
                })
            }
        }
    }

    /// A loop's written invariant may rest on everything before the loop.
    fn loop_invariant(&self, id: super::CheckedLoopId) -> bool {
        self.loops.get(&id).is_none_or(|at| *at >= self.first)
    }

    /// A local invariant rests on its AUTO proofs, or, where the walk has
    /// none, may rest on everything before it.
    fn source_proof(&self, ordinal: u32, proofs: &mut Vec<DerivationId>) -> bool {
        match self.source_proofs.get(ordinal as usize) {
            Some((_, derivations)) if !derivations.is_empty() => {
                proofs.extend_from_slice(derivations);
                false
            }
            Some((at, _)) => *at >= self.first,
            None => true,
        }
    }
}
