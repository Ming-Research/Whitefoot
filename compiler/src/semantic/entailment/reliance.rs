//! [PAR-1, PAR-2] Which earlier statement of its block, or which other
//! iteration of its counted loop, a member's proofs rest on.
//!
//! The walk marks where each statement began: how many flow events and
//! derivation nodes existed then, so every event belongs to the statement
//! whose walk created it. A proof rests on an earlier statement when its
//! derivation reaches an event that statement's walk created, or a node that
//! names a source node inside it. A join or a snapshot restates its parents'
//! facts and is walked through; a local invariant's conclusion is walked to
//! the AUTO proof of its target. What the walk cannot look into rests on
//! everything walked before it: a written certificate, a proof the range
//! judgment gives later, an undischarged outcome, and a loop's written
//! invariant.
//!
//! The walk visits a loop's body once and keeps at its header only what holds
//! before the loop, the binder's range and the loop's written invariants, so
//! a written invariant is the one fact an iteration's state holds because the
//! iterations before it completed. A body obligation rests on another
//! iteration when its proof uses the loop's written invariant, or when the
//! loop has one and the proof uses what may rest on it: the invariant of a
//! loop inside, or a proof inside the loop the walk cannot look into.

use std::collections::{BTreeMap, HashMap};

use super::super::model::{CheckedExpression, CheckedFunction, CheckedLoopId, CheckedStatement};
use super::super::obligations::{ObligationRecord, RecordAnswer};
use super::super::range_facts::CheckedRangeLoop;
use super::state::{DerivationId, DerivationLedger, DerivationNode, FlowEventId, FlowEventKind};
use super::{
    CallGoalDisposition, FunctionEntailment, IterationReliance, Reliance, SourceAffineFactRef,
};
use crate::NodePath;

mod withheld;

pub(super) use withheld::{WalkSoFar, Withheld};

/// Where one statement's walk began.
pub(super) struct StatementMark {
    pub(super) path: NodePath,
    pub(super) events: usize,
    pub(super) nodes: usize,
}

/// The invariant whose proved conclusion one S16 event publishes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum InvariantSource {
    /// A local invariant, by source ordinal.
    SourceProof(u32),
    /// A written invariant of a loop.
    Loop(CheckedLoopId),
}

/// What one function's walk leaves for this judgment.
pub(super) struct Walk {
    pub(super) marks: Vec<StatementMark>,
    pub(super) invariant_events: Vec<(FlowEventId, InvariantSource)>,
    /// For each local invariant by source ordinal, its AUTO target proofs,
    /// or none.
    pub(super) source_proof_derivations: Vec<Vec<DerivationId>>,
    /// Calls whose callee's range requirements the range judgment proves
    /// after the walk [RANGE-3].
    pub(super) range_calls: Vec<NodePath>,
    /// Constructions whose range type invariants it proves then [TYPE-11].
    pub(super) range_constructions: Vec<NodePath>,
}

/// The node [PAR-1]'s planned separation queries name a statement by, where
/// the statement can be a member.
pub(super) fn permission_site(statement: &CheckedStatement) -> Option<&NodePath> {
    match statement {
        CheckedStatement::Proof(proof) => Some(&proof.node_path),
        CheckedStatement::Let { node_path, .. }
        | CheckedStatement::Set { node_path, .. }
        | CheckedStatement::Evaluate { node_path, .. }
        | CheckedStatement::DropExpression { node_path, .. } => Some(node_path),
        CheckedStatement::Match {
            scrutinee: CheckedExpression::UserCall { call, .. },
            ..
        } => Some(call),
        // A conditional member is named by its inner call, but PAR-1 needs
        // the state before the entire statement, not the arm's stronger
        // condition. The inner Evaluate has a different site.
        CheckedStatement::Match { .. } => super::super::permission::conditional_call(statement)
            .map(|conditional| conditional.site),
        _ => None,
    }
}

type Members = BTreeMap<NodePath, Reliance>;
type Iterations = BTreeMap<NodePath, IterationReliance>;
/// The members' reliance, each separation's in its pair's block and in the
/// blocks around it, each loop's, and each separation's by loop.
type Evidence = (
    Members,
    Vec<Option<Reliance>>,
    Vec<Vec<Reliance>>,
    Iterations,
    Vec<Iterations>,
);

/// Records in `entailment`'s permission evidence what each member's
/// obligations, each planned separation and each counted loop's body rest on.
pub(super) fn record(function: &CheckedFunction, walk: &Walk, entailment: &mut FunctionEntailment) {
    let body = Body::of(
        function.body.as_deref().unwrap_or_default(),
        &function.range_facts.loops,
    );
    let judged =
        Judgment::new(walk, entailment, &function.obligations, &body).map(|mut judgment| {
            let roots = judgment.roots(walk);
            let members = judgment.members(&roots);
            let separations = judgment.separations();
            let enclosing = judgment.separations_enclosing();
            let (iterations, separation_iterations) = judgment.iterations(&roots);
            (
                members,
                separations,
                enclosing,
                iterations,
                separation_iterations,
            )
        });
    let (members, separations, enclosing, iterations, separation_iterations) =
        judged.unwrap_or_else(|| body.refuse_all(&entailment.permission_separations));
    entailment.permission_evidence.members = members;
    entailment.permission_evidence.separation_reliance = separations;
    entailment.permission_evidence.separation_enclosing = enclosing;
    entailment.permission_evidence.iterations = iterations;
    entailment.permission_evidence.separation_iterations = separation_iterations;
}

/// The body's blocks, each statement found by its node.
struct Body<'f> {
    blocks: Vec<Vec<&'f CheckedStatement>>,
    /// Block and index of each statement, by its node's components.
    index: HashMap<&'f [u32], (usize, usize)>,
    /// The statement each permission site names.
    sites: HashMap<&'f NodePath, &'f CheckedStatement>,
    loops: Vec<LoopEntry<'f>>,
}

/// One loop of the body.
#[derive(Clone, Copy)]
struct LoopEntry<'f> {
    id: CheckedLoopId,
    path: &'f NodePath,
    /// A counted loop, whose iterations [PAR-2] judges.
    counted: bool,
    /// The loop has a written invariant, affine or range: the only fact
    /// either judgment carries from one iteration to the next, since each
    /// walks the body once and keeps at its header only what holds before
    /// the loop, the binder's range and the written invariants.
    carries: bool,
    /// The loop's certificate [RANGE-5], a proof this walk cannot look into.
    certificate: Option<&'f NodePath>,
}

impl<'f> Body<'f> {
    fn of(
        statements: &'f [CheckedStatement],
        ranges: &'f BTreeMap<CheckedLoopId, CheckedRangeLoop>,
    ) -> Self {
        let carries = |id: &CheckedLoopId, affine: bool| {
            affine
                || ranges
                    .get(id)
                    .is_some_and(|range| !range.invariants.is_empty())
        };
        let mut body = Self {
            blocks: Vec::new(),
            index: HashMap::new(),
            sites: HashMap::new(),
            loops: Vec::new(),
        };
        let mut pending = vec![statements];
        while let Some(block) = pending.pop() {
            let id = body.blocks.len();
            for (position, statement) in block.iter().enumerate() {
                body.index
                    .insert(statement.statement_path().components(), (id, position));
                if let Some(site) = permission_site(statement) {
                    body.sites.insert(site, statement);
                }
                match statement {
                    CheckedStatement::CountedRange {
                        id,
                        node_path,
                        invariants,
                        ..
                    } => body.loops.push(LoopEntry {
                        id: *id,
                        path: node_path,
                        counted: true,
                        carries: carries(id, !invariants.is_empty()),
                        certificate: ranges
                            .get(id)
                            .and_then(|range| range.apart.as_ref())
                            .map(|apart| &apart.node),
                    }),
                    CheckedStatement::Loop {
                        id,
                        node_path,
                        invariants,
                        ..
                    } => body.loops.push(LoopEntry {
                        id: *id,
                        path: node_path,
                        counted: false,
                        carries: carries(id, !invariants.is_empty()),
                        certificate: None,
                    }),
                    _ => {}
                }
                nested_blocks(statement, &mut pending);
            }
            body.blocks.push(block.iter().collect());
        }
        body
    }

    /// Every statement enclosing `node`, by block and index, outermost first.
    fn enclosing(&self, node: &NodePath) -> Vec<(usize, usize)> {
        let components = node.components();
        (1..=components.len())
            .filter_map(|length| self.index.get(&components[..length]).copied())
            .collect()
    }

    /// Fail closed: every statement rests on the one before it, no planned
    /// separation is usable inside a run, and no counted loop is permitted.
    fn refuse_all(
        &self,
        separations: &[super::super::permission::PermissionSeparationProof],
    ) -> Evidence {
        let mut members = BTreeMap::new();
        for block in &self.blocks {
            for pair in block.windows(2) {
                let [before, statement] = pair else {
                    continue;
                };
                members.insert(
                    statement.statement_path().clone(),
                    Reliance {
                        statement: before.statement_path().clone(),
                        obligation: statement.statement_path().clone(),
                        fact: None,
                    },
                );
            }
        }
        let iterations = self
            .loops
            .iter()
            .filter(|entry| entry.counted)
            .map(|entry| {
                (
                    entry.path.clone(),
                    IterationReliance {
                        obligation: entry.path.clone(),
                        fact: None,
                    },
                )
            })
            .collect();
        let separation_iterations = vec![Iterations::new(); separations.len()];
        let enclosing = separations
            .iter()
            .map(|proof| {
                self.around(&proof.query.first)
                    .into_iter()
                    .map(|(block, index)| Reliance {
                        statement: self.blocks[block][index - 1].statement_path().clone(),
                        obligation: proof.query.second.clone(),
                        fact: None,
                    })
                    .collect()
            })
            .collect();
        // Each separation rests on everything before its pair.
        let separations = separations
            .iter()
            .map(|proof| {
                Some(Reliance {
                    statement: proof.query.first.clone(),
                    obligation: proof.query.second.clone(),
                    fact: None,
                })
            })
            .collect();
        (
            members,
            separations,
            enclosing,
            iterations,
            separation_iterations,
        )
    }

    /// The statements around the pair whose first statement `site` names that
    /// can be members of a run [PAR-1] with one before them, by block and
    /// index. Only a match holds a block and can overlap another statement, so
    /// they end at the first other form around the pair.
    fn around(&self, site: &NodePath) -> Vec<(usize, usize)> {
        let enclosing = self.enclosing(site);
        let pair = self
            .sites
            .get(site)
            .copied()
            .or_else(|| {
                let (block, index) = *enclosing.last()?;
                Some(self.blocks[block][index])
            })
            .map(|statement| statement.statement_path().components());
        enclosing
            .into_iter()
            .rev()
            .map(|(block, index)| (block, index, self.blocks[block][index]))
            .skip_while(|(.., statement)| {
                pair.is_some_and(|pair| statement.statement_path().components().len() >= pair.len())
            })
            .take_while(|(.., statement)| matches!(statement, CheckedStatement::Match { .. }))
            .filter(|(_, index, _)| *index > 0)
            .map(|(block, index, _)| (block, index))
            .collect()
    }
}

/// The blocks one statement holds directly. The match is exhaustive, so a
/// new form with a block cannot hide its statements from this judgment.
fn nested_blocks<'f>(statement: &'f CheckedStatement, pending: &mut Vec<&'f [CheckedStatement]>) {
    match statement {
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            pending.extend(arms.iter().map(|arm| arm.body.as_slice()));
        }
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => pending.push(body.as_slice()),
        CheckedStatement::Let { .. }
        | CheckedStatement::DestructuringLet { .. }
        | CheckedStatement::PropagateLet { .. }
        | CheckedStatement::Set { .. }
        | CheckedStatement::Proof(_)
        | CheckedStatement::DropExpression { .. }
        | CheckedStatement::Evaluate { .. }
        | CheckedStatement::Return { .. }
        | CheckedStatement::Give { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. } => {}
    }
}

/// A place in walk order: 0 before every statement, and the ordinal of a
/// statement's walk plus one for everything that walk created.
type Position = u32;

/// One counted loop whose iterations [PAR-2] judges.
#[derive(Clone, Copy)]
struct Iterated {
    id: CheckedLoopId,
    position: Position,
    /// See [`LoopEntry::carries`].
    carries: bool,
}

/// Where a fact the walk reached stands.
#[derive(Clone, Copy, Debug)]
enum Origin {
    Event(FlowEventId),
    /// The statement at this position, or a proof the walk does not look
    /// into that stands there.
    Statement(Position),
    /// A reference the walk cannot follow.
    Unattributed,
}

/// The latest fact a proof reaches.
#[derive(Clone, Copy, Debug)]
struct Hit {
    position: Position,
    /// The proof may rest on anything walked up to `position`, not on one
    /// fact there.
    opaque: bool,
    origin: Origin,
}

impl Hit {
    const UNATTRIBUTED: Self = Self {
        position: Position::MAX,
        opaque: true,
        origin: Origin::Unattributed,
    };

    /// This hit as a proof that begins at `threshold` reads it: an opaque
    /// hit at or after the threshold rests on everything before it, and a
    /// fact the threshold's own statement established is its own.
    fn before(self, threshold: Position) -> Option<Self> {
        if self.position < threshold {
            Some(self)
        } else if self.opaque {
            Some(Self {
                position: threshold.saturating_sub(1),
                ..self
            })
        } else {
            None
        }
    }

    /// This hit, reached from a node created before the statement at
    /// `threshold` began, as that statement's proof reads it. Such a node
    /// reaches only facts walked before; one that seems to stand later is
    /// read as resting on everything before the statement.
    fn created_before(self, threshold: Position) -> Self {
        if self.position < threshold {
            self
        } else {
            Self {
                position: threshold.saturating_sub(1),
                opaque: true,
                ..self
            }
        }
    }
}

fn later(left: Option<Hit>, right: Option<Hit>) -> Option<Hit> {
    match (left, right) {
        (Some(left), Some(right)) => Some(if right.position > left.position {
            right
        } else {
            left
        }),
        (left, None) => left,
        (None, right) => right,
    }
}

/// One thing a derivation node holds besides its parents.
enum Item<'l> {
    /// A fact the walk of the statement creating this event established.
    Event(FlowEventId),
    /// A fact stated at this source node.
    Path(&'l NodePath),
    /// A proved invariant's conclusion, and the event that published it.
    Invariant(Option<InvariantSource>, FlowEventId),
    /// A source-affine premise.
    Premise(SourceAffineFactRef),
}

/// One proof a statement needs, or a proof it needs that the walk cannot
/// look into.
struct Root<'e> {
    site: &'e NodePath,
    proofs: Option<Vec<DerivationId>>,
}

struct Judgment<'a> {
    body: &'a Body<'a>,
    marks: &'a [StatementMark],
    ledger: &'a DerivationLedger,
    entailment: &'a FunctionEntailment,
    records: &'a [ObligationRecord],
    positions: HashMap<&'a [u32], Position>,
    invariants: HashMap<FlowEventId, InvariantSource>,
    /// Each local invariant's position and AUTO proofs, by source ordinal.
    source_proofs: Vec<(Position, &'a [DerivationId])>,
    loops: HashMap<CheckedLoopId, Position>,
    /// The latest fact each node reaches, with no threshold.
    reached: HashMap<u32, Option<Hit>>,
}

impl<'a> Judgment<'a> {
    /// None when a statement was walked twice, so that its walk is not one
    /// span of the event order.
    fn new(
        walk: &'a Walk,
        entailment: &'a FunctionEntailment,
        records: &'a [ObligationRecord],
        body: &'a Body<'a>,
    ) -> Option<Self> {
        let mut positions = HashMap::new();
        for (ordinal, mark) in walk.marks.iter().enumerate() {
            let position = Position::try_from(ordinal + 1).ok()?;
            if positions.insert(mark.path.components(), position).is_some() {
                return None;
            }
        }
        let source_proofs = entailment
            .source_proofs
            .iter()
            .enumerate()
            .map(|(ordinal, proof)| {
                (
                    positions
                        .get(proof.node_path.components())
                        .copied()
                        .unwrap_or(Position::MAX),
                    walk.source_proof_derivations
                        .get(ordinal)
                        .map_or(&[][..], Vec::as_slice),
                )
            })
            .collect();
        let loops = body
            .loops
            .iter()
            .filter_map(|entry| Some((entry.id, *positions.get(entry.path.components())?)))
            .collect();
        Some(Self {
            body,
            marks: &walk.marks,
            ledger: &entailment.derivations,
            entailment,
            records,
            positions,
            invariants: walk.invariant_events.iter().copied().collect(),
            source_proofs,
            loops,
            reached: HashMap::new(),
        })
    }

    /// Every proof a statement of the body needs: each discharged outcome's
    /// derivation with the range partition proofs it retains and each
    /// discharged call requirement's, and, standing for proofs the walk
    /// cannot look into, each record no derivation of this walk discharged,
    /// each call whose callee's range requirements are proved later and each
    /// construction whose range type invariants are.
    fn roots(&self, walk: &'a Walk) -> Vec<Root<'a>> {
        let entailment = self.entailment;
        let mut roots = Vec::new();
        for outcome in entailment
            .obligations
            .iter()
            .filter(|outcome| outcome.discharged)
        {
            roots.push(Root {
                site: &outcome.node_path,
                proofs: outcome.derivation.map(|derivation| {
                    std::iter::once(derivation)
                        .chain(outcome.range_partitions.iter().flat_map(|partition| {
                            [partition.stride_nonnegative, partition.base_nonnegative]
                        }))
                        .collect()
                }),
            });
        }
        for outcome in &entailment.call_goals {
            if outcome.disposition == CallGoalDisposition::Discharged {
                roots.push(Root {
                    site: &outcome.node_path,
                    proofs: outcome.derivation.map(|derivation| vec![derivation]),
                });
            }
        }
        for (record, answer) in self.records.iter().zip(&entailment.answers) {
            let proved = match answer {
                // A discharged outcome is a root above.
                Some(answer @ (RecordAnswer::Obligation(_) | RecordAnswer::CallGoal(_))) => {
                    answer.discharged(entailment)
                }
                // An erased proof runs nothing; a use of its conclusion
                // reaches it through the event that published it.
                Some(
                    RecordAnswer::Condition(_)
                    | RecordAnswer::LoopInvariant(_)
                    | RecordAnswer::SourceProof(_)
                    | RecordAnswer::Postcondition(_)
                    | RecordAnswer::Uninhabited,
                ) => true,
                None => false,
            };
            if !proved {
                roots.push(Root {
                    site: &record.site,
                    proofs: None,
                });
            }
        }
        for site in walk.range_calls.iter().chain(&walk.range_constructions) {
            roots.push(Root { site, proofs: None });
        }
        roots
    }

    /// [PAR-1] for each statement, the latest earlier statement of its block
    /// whose fact one of its proofs uses.
    fn members(&mut self, roots: &[Root<'a>]) -> Members {
        let mut members = Members::new();
        let mut memos: HashMap<(usize, usize), HashMap<u32, Option<Hit>>> = HashMap::new();
        for root in roots {
            for at in self.body.enclosing(root.site) {
                if at.1 == 0 {
                    continue;
                }
                let found = self.rests_on(at, root.proofs.as_deref(), memos.entry(at).or_default());
                if let Some((earlier, fact)) = found {
                    self.note(&mut members, at, earlier, root.site, fact);
                }
            }
        }
        // A statement the walk never reached follows one that does not
        // continue; its proofs are vacuous there, so it rests on that one.
        for (block, statements) in self.body.blocks.iter().enumerate() {
            for (index, statement) in statements.iter().enumerate().skip(1) {
                if !self
                    .positions
                    .contains_key(statement.statement_path().components())
                {
                    self.note(
                        &mut members,
                        (block, index),
                        index - 1,
                        statement.statement_path(),
                        None,
                    );
                }
            }
        }
        members
    }

    fn note(
        &self,
        members: &mut Members,
        (block, index): (usize, usize),
        earlier: usize,
        obligation: &NodePath,
        fact: Option<NodePath>,
    ) {
        let statements = &self.body.blocks[block];
        let reliance = Reliance {
            statement: statements[earlier].statement_path().clone(),
            obligation: obligation.clone(),
            fact,
        };
        let held = members
            .entry(statements[index].statement_path().clone())
            .or_insert_with(|| reliance.clone());
        let held_index = statements
            .iter()
            .position(|statement| statement.statement_path() == &held.statement)
            .unwrap_or(0);
        if earlier > held_index {
            *held = reliance;
        }
    }

    /// The latest statement before the one at `at` in its block whose fact
    /// `proofs` use, and the node inside it that establishes that fact. No
    /// proofs stands for a proof the walk cannot look into.
    fn rests_on(
        &mut self,
        at: (usize, usize),
        proofs: Option<&[DerivationId]>,
        memo: &mut HashMap<u32, Option<Hit>>,
    ) -> Option<(usize, Option<NodePath>)> {
        let (block, index) = at;
        let body = self.body;
        let statements = &body.blocks[block];
        let Some(threshold) = self.position_of(statements[index]) else {
            return Some((index - 1, None));
        };
        let Some(proofs) = proofs else {
            return Some((index - 1, None));
        };
        let floor = self.marks[threshold as usize - 1].nodes;
        let mut hit = None;
        for proof in proofs {
            hit = later(hit, self.reach_before(*proof, threshold, floor, memo));
        }
        let hit = hit?;
        // The block's statements before `index` were all walked, in order.
        let earlier = statements[..index]
            .iter()
            .map(|statement| self.position_of(statement).unwrap_or(Position::MAX))
            .take_while(|position| *position <= hit.position)
            .count()
            .checked_sub(1)?;
        let inside = statements[earlier].statement_path();
        let fact = self
            .origin_path(hit.origin)
            .filter(|path| path.components().starts_with(inside.components()))
            .cloned();
        Some((earlier, fact))
    }

    fn position_of(&self, statement: &CheckedStatement) -> Option<Position> {
        self.positions
            .get(statement.statement_path().components())
            .copied()
    }

    /// [PAR-1] for each planned separation query the flow proved, the latest
    /// statement before its first whose fact the proof uses.
    fn separations(&mut self) -> Vec<Option<Reliance>> {
        let entailment = self.entailment;
        let mut found = Vec::with_capacity(entailment.permission_separations.len());
        for proof in &entailment.permission_separations {
            if !proof.discharged {
                found.push(None);
                continue;
            }
            let body = self.body;
            let at = body.sites.get(&proof.query.first).and_then(|statement| {
                body.index
                    .get(statement.statement_path().components())
                    .copied()
            });
            let Some(at) = at else {
                // A query this body does not place is never usable in a run.
                found.push(Some(Reliance {
                    statement: proof.query.first.clone(),
                    obligation: proof.query.second.clone(),
                    fact: None,
                }));
                continue;
            };
            if at.1 == 0 {
                found.push(None);
                continue;
            }
            let proofs = (!proof.derivations.is_empty()).then_some(proof.derivations.as_slice());
            let mut memo = HashMap::new();
            let reliance = self
                .rests_on(at, proofs, &mut memo)
                .map(|(earlier, fact)| Reliance {
                    statement: body.blocks[at.0][earlier].statement_path().clone(),
                    obligation: proof.query.second.clone(),
                    fact,
                });
            found.push(reliance);
        }
        found
    }

    /// [PAR-1] for each planned separation query the flow proved, what its
    /// proof uses in each block around the pair's: a match member overlaps
    /// what comes before it together with the pairs its arms hold.
    fn separations_enclosing(&mut self) -> Vec<Vec<Reliance>> {
        let entailment = self.entailment;
        let body = self.body;
        let mut memos: HashMap<(usize, usize), HashMap<u32, Option<Hit>>> = HashMap::new();
        entailment
            .permission_separations
            .iter()
            .map(|proof| {
                if !proof.discharged {
                    return Vec::new();
                }
                let proofs =
                    (!proof.derivations.is_empty()).then_some(proof.derivations.as_slice());
                body.around(&proof.query.first)
                    .into_iter()
                    .filter_map(|at| {
                        let (earlier, fact) =
                            self.rests_on(at, proofs, memos.entry(at).or_default())?;
                        Some(Reliance {
                            statement: body.blocks[at.0][earlier].statement_path().clone(),
                            obligation: proof.query.second.clone(),
                            fact,
                        })
                    })
                    .collect()
            })
            .collect()
    }

    /// [PAR-2] for each counted loop, the first body obligation or
    /// certificate of a loop inside [RANGE-5] whose proof uses a fact another
    /// iteration establishes; and, for each planned separation the flow
    /// proved, the counted loops around its pair whose other iterations its
    /// proof rests on, which matter where the pair may overlap [PAR-1].
    fn iterations(&self, roots: &[Root<'a>]) -> (Iterations, Vec<Iterations>) {
        let mut iterations = Iterations::new();
        let entailment = self.entailment;
        let mut separations = vec![Iterations::new(); entailment.permission_separations.len()];
        let body = self.body;
        let certificates = body
            .loops
            .iter()
            .filter_map(|inner| {
                Some(Root {
                    site: inner.certificate?,
                    proofs: None,
                })
            })
            .collect::<Vec<_>>();
        for entry in body.loops.iter().filter(|entry| entry.counted) {
            // A loop the walk never reached follows a statement that does
            // not continue, and no iteration of it runs.
            let Some(&position) = self.loops.get(&entry.id) else {
                continue;
            };
            let judged = Iterated {
                id: entry.id,
                position,
                carries: entry.carries,
            };
            let path = entry.path;
            let inside = |node: &NodePath| node.components().starts_with(path.components());
            let mut memo = HashMap::new();
            let mut sorted = roots
                .iter()
                .chain(
                    certificates
                        .iter()
                        .filter(|root| entry.certificate != Some(root.site)),
                )
                .filter(|root| inside(root.site))
                .collect::<Vec<_>>();
            sorted.sort_by(|left, right| left.site.components().cmp(right.site.components()));
            let first = sorted.into_iter().find_map(|root| {
                self.iteration_reliance(root.site, root.proofs.as_deref(), path, judged, &mut memo)
            });
            if let Some(first) = first {
                iterations.insert(path.clone(), first);
            }
            for (proof, found) in entailment
                .permission_separations
                .iter()
                .zip(&mut separations)
            {
                if !proof.discharged || !inside(&proof.query.second) {
                    continue;
                }
                let proofs =
                    (!proof.derivations.is_empty()).then_some(proof.derivations.as_slice());
                let rests =
                    self.iteration_reliance(&proof.query.second, proofs, path, judged, &mut memo);
                if let Some(rests) = rests {
                    found.insert(path.clone(), rests);
                }
            }
        }
        (iterations, separations)
    }

    /// What the proof at `site` rests on that another iteration of the loop
    /// at `path` establishes. No proofs stands for a proof the walk cannot
    /// look into, which may use anything the state holds at its site; that
    /// holds a fact of another iteration only through the loop's written
    /// invariant.
    fn iteration_reliance(
        &self,
        site: &NodePath,
        proofs: Option<&[DerivationId]>,
        path: &NodePath,
        judged: Iterated,
        memo: &mut HashMap<u32, Option<Option<NodePath>>>,
    ) -> Option<IterationReliance> {
        let floor = self.marks[judged.position as usize - 1].nodes;
        let fact = match proofs {
            None => judged.carries.then_some(None),
            Some(proofs) => proofs
                .iter()
                .find_map(|proof| self.another_iteration(*proof, judged, floor, memo)),
        }?;
        Some(IterationReliance {
            obligation: site.clone(),
            fact: fact.filter(|fact| fact.components().starts_with(path.components())),
        })
    }

    /// Whether the proof `root` of an obligation in the body of the loop
    /// `judged` uses a fact only another iteration establishes: a written
    /// invariant of the loop, or what may rest on one. The answer names the
    /// fact's node where it lies inside the loop.
    fn another_iteration(
        &self,
        root: DerivationId,
        judged: Iterated,
        floor: usize,
        memo: &mut HashMap<u32, Option<Option<NodePath>>>,
    ) -> Option<Option<NodePath>> {
        let mut stack = vec![(root, false)];
        while let Some((node, expanded)) = stack.pop() {
            if memo.contains_key(&node.0) || (node.0 as usize) < floor {
                continue;
            }
            let (items, mut references) = self.items_of(node);
            let mut found: Option<Option<NodePath>> = None;
            for item in items {
                if found.is_none() {
                    found = self.carried(item, judged, &mut references);
                }
            }
            if found.is_none() && !expanded {
                stack.push((node, true));
                for &reference in &references {
                    if reference.0 >= node.0 {
                        found = Some(None);
                        break;
                    }
                    if !memo.contains_key(&reference.0) {
                        stack.push((reference, false));
                    }
                }
                if found.is_none() {
                    continue;
                }
            }
            if found.is_none() {
                found = references
                    .iter()
                    .filter(|reference| reference.0 < node.0)
                    .find_map(|reference| memo.get(&reference.0).cloned().flatten());
            }
            memo.insert(node.0, found);
        }
        memo.get(&root.0).cloned().flatten()
    }

    /// [PAR-2] what one item of a node in the body of the loop `judged`
    /// carries from another iteration, adding the proofs it stands for to
    /// `references`.
    fn carried(
        &self,
        item: Item<'_>,
        judged: Iterated,
        references: &mut Vec<DerivationId>,
    ) -> Option<Option<NodePath>> {
        let event_path = |event: FlowEventId| {
            self.ledger
                .events
                .get(event.0 as usize)
                .and_then(|event| event.node_path.clone())
        };
        match item {
            Item::Event(_) | Item::Path(_) => None,
            Item::Invariant(Some(InvariantSource::Loop(invariant)), event) => self
                .loop_carried(invariant, judged)
                .then(|| event_path(event)),
            Item::Invariant(Some(InvariantSource::SourceProof(ordinal)), event) => self
                .source_proof_carried(ordinal, judged, references)
                .then(|| event_path(event)),
            Item::Invariant(None, event) => (judged.carries
                && self.event_position(event) >= judged.position)
                .then(|| event_path(event)),
            Item::Premise(source) => self
                .premise_carried(source, judged, references)
                .then_some(None),
        }
    }

    /// Whether the written invariant of the loop `invariant` holds at an
    /// iteration of `judged` only because another iteration completed: it is
    /// `judged`'s own, or that of a loop inside it, which may rest on
    /// `judged`'s own.
    fn loop_carried(&self, invariant: CheckedLoopId, judged: Iterated) -> bool {
        invariant == judged.id
            || (judged.carries
                && self
                    .loops
                    .get(&invariant)
                    .is_none_or(|at| *at >= judged.position))
    }

    /// Whether a local invariant's conclusion carries a fact of another
    /// iteration of `judged`. One with AUTO proofs adds them to `references`
    /// and carries what they carry; one the walk cannot look into, inside the
    /// loop, may use anything the state there holds.
    fn source_proof_carried(
        &self,
        ordinal: u32,
        judged: Iterated,
        references: &mut Vec<DerivationId>,
    ) -> bool {
        match self.source_proofs.get(ordinal as usize) {
            Some((_, proofs)) if !proofs.is_empty() => {
                references.extend_from_slice(proofs);
                false
            }
            Some((at, _)) => judged.carries && *at >= judged.position,
            None => judged.carries,
        }
    }

    fn premise_carried(
        &self,
        source: SourceAffineFactRef,
        judged: Iterated,
        references: &mut Vec<DerivationId>,
    ) -> bool {
        match source {
            SourceAffineFactRef::LoopInvariant(invariant) => {
                self.loop_carried(invariant.loop_id, judged)
            }
            SourceAffineFactRef::SourceProof { source_ordinal } => {
                self.source_proof_carried(source_ordinal, judged, references)
            }
            SourceAffineFactRef::JoinedSourceProof { join_ordinal } => {
                match self.entailment.joined_source_proofs.get(join_ordinal as usize) {
                    Some(joined) => joined.predecessors.iter().any(|predecessor| {
                        self.premise_carried(*predecessor, judged, references)
                    }),
                    None => judged.carries,
                }
            }
        }
    }

    /// The latest fact `root` reaches that stands before `threshold`, the
    /// position of the statement whose proof it is. Nodes created before
    /// that statement began, below `floor`, reach only facts before it.
    fn reach_before(
        &mut self,
        root: DerivationId,
        threshold: Position,
        floor: usize,
        memo: &mut HashMap<u32, Option<Hit>>,
    ) -> Option<Hit> {
        if (root.0 as usize) < floor {
            return self.reach(root).map(|hit| hit.created_before(threshold));
        }
        let mut stack = vec![(root, false)];
        while let Some((node, expanded)) = stack.pop() {
            if memo.contains_key(&node.0) {
                continue;
            }
            let (items, mut references) = self.items_of(node);
            // Each item is read against the threshold on its own: a fact
            // of this statement's own walk does not hide an earlier one.
            let mut combined = None;
            for item in items {
                let hit = self.hit(item, &mut references);
                combined = later(combined, hit.and_then(|hit| hit.before(threshold)));
            }
            if !expanded {
                stack.push((node, true));
                for reference in &references {
                    if reference.0 < node.0
                        && (reference.0 as usize) >= floor
                        && !memo.contains_key(&reference.0)
                    {
                        stack.push((*reference, false));
                    }
                }
                continue;
            }
            for reference in references {
                let reached = if reference.0 >= node.0 {
                    Hit::UNATTRIBUTED.before(threshold)
                } else if (reference.0 as usize) < floor {
                    self.reach(reference)
                        .map(|hit| hit.created_before(threshold))
                } else {
                    memo.get(&reference.0).copied().flatten()
                };
                combined = later(combined, reached);
            }
            memo.insert(node.0, combined);
        }
        memo.get(&root.0).copied().flatten()
    }

    /// The latest fact `root` reaches, at any position.
    fn reach(&mut self, root: DerivationId) -> Option<Hit> {
        if let Some(hit) = self.reached.get(&root.0) {
            return *hit;
        }
        let mut stack = vec![(root, false)];
        while let Some((node, expanded)) = stack.pop() {
            if self.reached.contains_key(&node.0) {
                continue;
            }
            let (items, mut references) = self.items_of(node);
            let mut hit = None;
            for item in items {
                hit = later(hit, self.hit(item, &mut references));
            }
            if !expanded {
                stack.push((node, true));
                for reference in &references {
                    if reference.0 < node.0 && !self.reached.contains_key(&reference.0) {
                        stack.push((*reference, false));
                    }
                }
                continue;
            }
            for reference in references {
                let reached = if reference.0 < node.0 {
                    self.reached.get(&reference.0).copied().flatten()
                } else {
                    Some(Hit::UNATTRIBUTED)
                };
                hit = later(hit, reached);
            }
            self.reached.insert(node.0, hit);
        }
        self.reached.get(&root.0).copied().flatten()
    }

    /// [PAR-1] where one item of a node stands, adding the proofs it stands
    /// for to `references`.
    fn hit(&self, item: Item<'_>, references: &mut Vec<DerivationId>) -> Option<Hit> {
        match item {
            Item::Event(event) => {
                let mut position = self.event_position(event);
                if let Some(path) = self
                    .ledger
                    .events
                    .get(event.0 as usize)
                    .and_then(|recorded| recorded.node_path.as_ref())
                {
                    position = position.max(self.path_position(path));
                }
                Some(Hit {
                    position,
                    opaque: false,
                    origin: Origin::Event(event),
                })
            }
            Item::Path(path) => {
                let position = self.path_position(path);
                (position > 0).then_some(Hit {
                    position,
                    opaque: false,
                    origin: Origin::Statement(position),
                })
            }
            Item::Invariant(Some(InvariantSource::SourceProof(ordinal)), _) => {
                self.source_proof(ordinal, references)
            }
            Item::Invariant(Some(InvariantSource::Loop(id)), _) => Some(self.loop_invariant(id)),
            // An invariant conclusion the walk did not record rests on
            // everything up to the event that published it.
            Item::Invariant(None, event) => Some(Hit {
                position: self.event_position(event),
                opaque: true,
                origin: Origin::Event(event),
            }),
            Item::Premise(source) => self.premise(source, references),
        }
    }

    fn premise(
        &self,
        source: SourceAffineFactRef,
        references: &mut Vec<DerivationId>,
    ) -> Option<Hit> {
        match source {
            SourceAffineFactRef::LoopInvariant(invariant) => {
                Some(self.loop_invariant(invariant.loop_id))
            }
            SourceAffineFactRef::SourceProof { source_ordinal } => {
                self.source_proof(source_ordinal, references)
            }
            SourceAffineFactRef::JoinedSourceProof { join_ordinal } => {
                match self
                    .entailment
                    .joined_source_proofs
                    .get(join_ordinal as usize)
                {
                    Some(joined) => joined.predecessors.iter().fold(None, |hit, predecessor| {
                        later(hit, self.premise(*predecessor, references))
                    }),
                    None => Some(Hit::UNATTRIBUTED),
                }
            }
        }
    }

    /// A local invariant's conclusion rests on its AUTO proofs, or on
    /// everything before its statement.
    fn source_proof(&self, ordinal: u32, references: &mut Vec<DerivationId>) -> Option<Hit> {
        match self.source_proofs.get(ordinal as usize) {
            Some((_, proofs)) if !proofs.is_empty() => {
                references.extend_from_slice(proofs);
                None
            }
            Some((position, _)) if *position != Position::MAX => Some(Hit {
                position: position - 1,
                opaque: true,
                origin: Origin::Statement(*position),
            }),
            _ => Some(Hit::UNATTRIBUTED),
        }
    }

    /// A loop's written invariant rests on everything before the loop.
    fn loop_invariant(&self, id: CheckedLoopId) -> Hit {
        match self.loops.get(&id) {
            Some(position) => Hit {
                position: position - 1,
                opaque: true,
                origin: Origin::Statement(*position),
            },
            None => Hit::UNATTRIBUTED,
        }
    }

    /// The position of the statement whose walk created `event`.
    fn event_position(&self, event: FlowEventId) -> Position {
        let created = event.0 as usize;
        let started = self.marks.partition_point(|mark| mark.events <= created);
        Position::try_from(started).unwrap_or(Position::MAX)
    }

    /// The position of the innermost walked statement holding `path`, or 0.
    fn path_position(&self, path: &NodePath) -> Position {
        let components = path.components();
        (1..=components.len())
            .rev()
            .find_map(|length| self.positions.get(&components[..length]).copied())
            .unwrap_or(0)
    }

    fn origin_path(&self, origin: Origin) -> Option<&'a NodePath> {
        let (ledger, marks) = (self.ledger, self.marks);
        match origin {
            Origin::Event(event) => ledger
                .events
                .get(event.0 as usize)
                .and_then(|recorded| recorded.node_path.as_ref()),
            Origin::Statement(position) => position
                .checked_sub(1)
                .and_then(|index| marks.get(index as usize))
                .map(|mark| &mark.path),
            Origin::Unattributed => None,
        }
    }

    fn items_of(&self, id: DerivationId) -> (Vec<Item<'a>>, Vec<DerivationId>) {
        Sources {
            ledger: self.ledger,
            invariants: &self.invariants,
        }
        .items_of(id)
    }
}

/// What a derivation node says of where its facts come from.
struct Sources<'l, 'i> {
    ledger: &'l DerivationLedger,
    invariants: &'i HashMap<FlowEventId, InvariantSource>,
}

impl<'l> Sources<'l, '_> {
    fn items_of(&self, id: DerivationId) -> (Vec<Item<'l>>, Vec<DerivationId>) {
        let mut items = Vec::new();
        let mut references = Vec::new();
        self.node_items(id, &mut |item| items.push(item), &mut |reference| {
            references.push(reference);
        });
        (items, references)
    }

    /// Every item and reference of one node. The match is exhaustive: a new
    /// kind of node must say where its facts come from before this judgment
    /// compiles.
    fn node_items(
        &self,
        id: DerivationId,
        item: &mut dyn FnMut(Item<'l>),
        reference: &mut dyn FnMut(DerivationId),
    ) {
        let ledger = self.ledger;
        let Some(node) = ledger.nodes.get(id.0 as usize) else {
            // A reference to no node: it is its own unfollowable reference.
            reference(id);
            return;
        };
        node.for_each_parent(&mut *reference);
        match node {
            DerivationNode::LetOrigin { event: at, .. }
            | DerivationNode::SourceBound { event: at, .. }
            | DerivationNode::SourceDistinct { event: at, .. }
            | DerivationNode::SourceGoal { event: at, .. }
            | DerivationNode::OperationFact { event: at, .. } => self.event_item(*at, item),
            // A join restates what every reaching predecessor proves, and a
            // snapshot restates its parent: their parents carry the facts.
            DerivationNode::JoinBound { event: at, .. }
            | DerivationNode::JoinDistinct { event: at, .. }
            | DerivationNode::JoinGoal { event: at, .. }
            | DerivationNode::JoinContradiction { event: at, .. } => {
                if self.event_kind(*at) != Some(FlowEventKind::Join) {
                    self.event_item(*at, item);
                }
            }
            DerivationNode::MaterializedBound { event: at, .. }
            | DerivationNode::MaterializedDistinct { event: at, .. }
            | DerivationNode::MaterializedGoal { event: at, .. }
            | DerivationNode::MaterializedContradiction { event: at, .. } => {
                if self.event_kind(*at) != Some(FlowEventKind::Snapshot) {
                    self.event_item(*at, item);
                }
            }
            DerivationNode::IntegerExclusion { detail } => {
                if let Some(at) = detail.event
                    && self.event_kind(at) != Some(FlowEventKind::Join)
                {
                    self.event_item(at, item);
                }
            }
            DerivationNode::PostconditionGive {
                statement,
                event: at,
                ..
            } => {
                self.event_item(*at, item);
                item(Item::Path(statement));
            }
            DerivationNode::PostconditionDirectReceiver {
                statement,
                target_event,
                ..
            } => {
                self.event_item(*target_event, item);
                item(Item::Path(statement));
            }
            DerivationNode::PostconditionDeliveryJoin { detail } => {
                self.event_item(detail.event, item);
                item(Item::Path(&detail.statement));
            }
            DerivationNode::PostconditionCall { detail } => {
                for at in &detail.transfer_events {
                    self.event_item(*at, item);
                }
                item(Item::Path(&detail.call));
            }
            DerivationNode::ContractCall { call, .. } => item(Item::Path(call)),
            DerivationNode::UnsignedDivisionProduct { product, .. } => item(Item::Path(product)),
            DerivationNode::PostconditionExit { statement, .. }
            | DerivationNode::PostconditionDirectResult { statement, .. }
            | DerivationNode::ResultTransport { statement, .. }
            | DerivationNode::ResultErr { statement } => item(Item::Path(statement)),
            DerivationNode::PostconditionAggregate { block, .. }
            | DerivationNode::SignatureContract { block, .. } => item(Item::Path(block)),
            DerivationNode::AffineConsequence { premises, .. } => {
                for premise in premises.iter() {
                    item(Item::Premise(premise.source));
                }
            }
            // Inferences: every fact they use is a parent.
            DerivationNode::OriginTransport { .. }
            | DerivationNode::OriginEquality { .. }
            | DerivationNode::OriginProjection { .. }
            | DerivationNode::TransportedHeaderRelation { .. }
            | DerivationNode::RequirementAffineImage { .. }
            | DerivationNode::BooleanLiteral { .. }
            | DerivationNode::ImplicitBound { .. }
            | DerivationNode::TransitiveBound { .. }
            | DerivationNode::StrengthenedBound { .. }
            | DerivationNode::SubsumedBound { .. }
            | DerivationNode::Equality { .. }
            | DerivationNode::DisequalityFromStrictBound { .. }
            | DerivationNode::GoalProjection { .. }
            | DerivationNode::L0Contradiction { .. }
            | DerivationNode::GoalContradiction { .. }
            | DerivationNode::IntegerDomain { .. }
            | DerivationNode::ConversionDomain { .. }
            | DerivationNode::GoalNormalization { .. }
            | DerivationNode::GoalAffineConsequence { .. }
            | DerivationNode::RangeSeparation { .. }
            | DerivationNode::IndexSeparation { .. }
            | DerivationNode::BooleanIntroduction { .. } => {}
        }
    }

    fn event_kind(&self, event: FlowEventId) -> Option<FlowEventKind> {
        self.ledger
            .events
            .get(event.0 as usize)
            .map(|recorded| recorded.kind)
    }

    /// The item one event stands for. The match is exhaustive over the
    /// event kinds.
    fn event_item(&self, event: FlowEventId, item: &mut dyn FnMut(Item<'l>)) {
        let Some(kind) = self.event_kind(event) else {
            item(Item::Invariant(None, event));
            return;
        };
        match kind {
            // [MSR-3] an entry datum is a fact of the body's entry state.
            FlowEventKind::Entry => {}
            FlowEventKind::S16 => {
                item(Item::Invariant(self.invariants.get(&event).copied(), event))
            }
            FlowEventKind::LetOrigin
            | FlowEventKind::S1
            | FlowEventKind::S4
            | FlowEventKind::S5
            | FlowEventKind::S6
            | FlowEventKind::S7
            | FlowEventKind::S9
            | FlowEventKind::S11
            | FlowEventKind::S13
            | FlowEventKind::S17
            | FlowEventKind::Join
            | FlowEventKind::Snapshot
            | FlowEventKind::PostconditionEntryImageInvalidation
            | FlowEventKind::PostconditionCallConsume
            | FlowEventKind::PostconditionCallWrite
            | FlowEventKind::PostconditionReceiverWrite
            | FlowEventKind::PostconditionGive
            | FlowEventKind::PostconditionDeliveryJoin => item(Item::Event(event)),
        }
    }
}
