//! The pair judgment of the overlap permission: every ordered pair of
//! adjacent statements [PAR-1] and every counted loop's two iterations
//! [PAR-2] of one function, and the obligation of a loop's separation
//! certificate [PAR-3].
//!
//! A pair or a loop whose accesses are apart still has no permission where an
//! obligation of a member, or the separation a permission around it rests on,
//! is derived only with what the members before establish (`layers`).
//!
//! Each pair of accesses of the two members of which one writes takes one
//! disposition. An access names one place or one of several, a node of the
//! state's graph of places, and two accesses are compared by the one walk of
//! that graph (`place_graph`): over every pair of their paths, position by
//! position [OWN-7]. Two places of different roots, or of a root one
//! iteration creates, are disjoint. At each position the one table of steps
//! separates the two steps, leaves them possibly overlapping, or gives the
//! condition under which they meet, which the one derivation decides on its
//! own [DER-1]: contradictory with the facts, the steps are apart; derived,
//! they surely meet; neither, or over a ceiling, they may meet. The accesses
//! are disjoint where some position separates every pair of paths, refuted
//! where some pair surely meets at every position, and open otherwise. Two
//! members' accesses are judged with the facts each member has at its own
//! access as well, its branch conditions among them. A loop whose
//! certificate holds needs no judgment of its pairs [PAR-3]. Two
//! iterations' values are named once per iteration, so a value of the loop
//! is never the same in both. Nor is a value of a loop inside one of two
//! adjacent statements that both name: that statement's accesses are every
//! iteration's, and the other statement reads the last one's.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use super::super::derive::instances::Ceiling;
use super::super::derive::{self, Outcome};
use super::super::state::compare::{Answer, position, stored};
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::values::{Condition, Step, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::super::state::accesses::Accessed;
use super::super::state::facts::Fact;
use super::accumulate::{Met, Summaries, Tags, accumulating};
use super::layers::Layers;
use super::members::Tree;
use super::{
    AccessSite, Body, Cell, Disposition, Exclusion, LoopPermission, Overlapping, PairPermission, Permissions, Program, Resting, Verdict,
};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrRegionId, IrRootId};
use crate::semantic::place_graph::{self, Judge, PlaceGraph, Position};

/// The permissions of one function of `program`.
///
/// What excludes a member and which accesses surely meet is found first, in a
/// state no source has added to. What is left is judged over the state of the fact
/// sources, each member alone (`layers`); where that state fails, none of it
/// is granted.
pub(crate) fn permissions(
    program: &Program<'_>,
    body: &Body,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Permissions, StateFailure> {
    let form = &body.form;
    let mut state = State::new(form, body.function.id, program.callees, program.types)?;
    let tree = Tree::new(form, &body.function, &state);
    let mut permissions = Permissions::default();
    let contradicted = OnceCell::new();
    let mut layers = Layers::new(program, body, &tree, &contradicted);
    for (first, second) in tree.adjacent() {
        let (Some(first_node), Some(second_node)) = (tree.node(first), tree.node(second)) else {
            return Err(StateFailure(format!(
                "the statements of regions {} and {} have no node",
                first.0, second.0
            )));
        };
        let mut excluded = [first, second]
            .into_iter()
            .find_map(|region| tree.exclusion(program, &body.function, tree.statement(region), &[region], None));
        for region in [first, second] {
            if excluded.is_none() && ends_handles(program, &mut state, tree.statement(region))? {
                excluded = Some(Exclusion::SharedHandle);
            }
        }
        let settled = match excluded {
            Some(exclusion) => Some(Verdict::Excluded(exclusion)),
            // A member with nothing to do is apart from any other.
            None if tree.begins(first).is_none() || tree.begins(second).is_none() => Some(Verdict::Granted),
            None => refuted(statements(&tree, &mut state, (first, second), Facts::BeforeFirst)?),
        };
        layers.pair((first, second), settled.is_none());
        permissions.pairs.push(PairPermission {
            first: first_node,
            second: second_node,
            verdict: settled.unwrap_or_else(unjudged),
        });
    }
    for (region, id) in tree.counted_loops() {
        let Some(node) = tree.node(region) else {
            return Err(StateFailure(format!("the counted loop of region {} has no node", region.0)));
        };
        let Some((verdict, cells)) = iterations(&tree, &mut state, region, summaries, Decide::Surely)? else {
            continue;
        };
        let points = tree.iteration(region);
        let excluded = match tree.exclusion(program, &body.function, &points, tree.body(region), Some(id)) {
            Some(exclusion) => Some(exclusion),
            None => ends_handles(program, &mut state, &points)?.then_some(Exclusion::SharedHandle),
        };
        let settled = excluded.map(Verdict::Excluded).or_else(|| refuted(verdict));
        layers.counted((region, id), settled.is_none());
        permissions.loops.push(LoopPermission {
            node,
            verdict: settled.unwrap_or_else(unjudged),
            cells,
            apart: None,
        });
    }
    layers.judge(summaries, &mut permissions);
    Ok(permissions)
}

/// The verdict where some pair of accesses surely meets, which no fact of a
/// member undoes.
fn refuted(verdict: Verdict) -> Option<Verdict> {
    matches!(&verdict, Verdict::NotGranted(overlapping) if overlapping.disposition == Disposition::Refuted).then_some(verdict)
}

fn unjudged() -> Verdict {
    Verdict::Rests(Resting::Unjudged("the walk of the function did not reach it".to_owned()))
}

/// The accesses of two iterations of the counted loop of `region`, each with
/// what its own iteration has at it, and the cells the iterations
/// accumulate; none where no path reaches its test.
pub(super) fn iterations(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    summaries: &mut Summaries<'_, '_>,
    decide: Decide<'_>,
) -> Result<Option<(Verdict, Vec<Cell>)>, StateFailure> {
    let Iterations::Counted(counted) = state.counted_loop(region)? else {
        return Ok(None);
    };
    let points = tree.iteration(region);
    let member = mets(state, &points)?;
    let own = iteration_roots(state, &points);
    let tags = accumulating(state, &[(points.as_slice(), member.as_slice())], Some(summaries))?;
    let cells = cells(tree, &member, &own, &tags);
    let members = Members::Iterations(&counted);
    let judged = pairs(state, tree, counted.entry, members, &own, (&member, &member), (&tags, decide))?;
    Ok(Some((judged.verdict, cells)))
}

/// The accesses of two statements, the first before the second in a block,
/// judged with the facts `facts` names [PAR-1]: with those before the first
/// alone, whether they surely meet. A call accumulates nothing for them: its
/// accesses are those its declared row states, and only [PAR-2] reads the
/// callee's body for the permission it gives [PAR-4].
pub(super) fn statements(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    (first, second): (IrRegionId, IrRegionId),
    facts: Facts,
) -> Result<Verdict, StateFailure> {
    let (first_points, second_points) = (tree.statement(first).to_vec(), tree.statement(second).to_vec());
    let members = [mets(state, &first_points)?, mets(state, &second_points)?];
    // Every access is an instruction's, so a first member with none has no
    // pair to judge; otherwise the pairs are judged before its first one.
    let Some(at) = first_points.first().copied() else {
        return Ok(Verdict::Granted);
    };
    let tags = accumulating(
        state,
        &[
            (first_points.as_slice(), members[0].as_slice()),
            (second_points.as_slice(), members[1].as_slice()),
        ],
        None,
    )?;
    let regions = &state.form().analysis.regions;
    let loops = [first, second]
        .into_iter()
        .flat_map(|region| state.loop_headers(regions[region.index()].blocks.clone()))
        .collect::<Vec<_>>();
    let pair = Members::Statements { loops: &loops, facts };
    let decide = match facts {
        Facts::BeforeFirst => Decide::Surely,
        Facts::AtEach => Decide::Standard,
    };
    Ok(pairs(state, tree, at, pair, &HashSet::new(), (&members[0], &members[1]), (&tags, decide))?.verdict)
}

/// Each access of each instruction at `points`, in order.
pub(super) fn mets(state: &mut State<'_>, points: &[Point]) -> Result<Vec<Met>, StateFailure> {
    let mut mets = Vec::new();
    for point in points {
        for (index, access) in state.accesses(*point)?.into_iter().enumerate() {
            mets.push(Met {
                point: *point,
                index,
                access,
            });
        }
    }
    Ok(mets)
}

/// Whether the member of `points` may end a handle of a shared object it does
/// not own [PAR-1]: it writes or consumes a place outside the roots it
/// creates, its own for this exclusion alone, whose type is or holds one. A
/// place moved out of consumes its whole owner [WIN-3]. Rebinding a reference
/// variable stores no value of its referent's type [REF-1]. A place that is
/// not typed may hold one.
fn ends_handles(
    program: &Program<'_>,
    state: &mut State<'_>,
    points: &[Point],
) -> Result<bool, StateFailure> {
    let member = mets(state, points)?;
    let own = iteration_roots(state, points);
    let form = state.form();
    let of_root = |root: IrRootId| {
        form.analysis
            .roots
            .get(root.index())
            .and_then(|root| form.analysis.types.get(root.ty.index()))
            .is_none_or(|ty| program.holds_handle(*ty))
    };
    for met in &member {
        if !met.access.kind.writes() {
            continue;
        }
        let instruction = &form.blocks[met.point.block.index()].instructions[met.point.index];
        if matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Rebind { .. })) {
            continue;
        }
        let holds = match &met.access.place {
            Accessed::Places { roots, .. } if roots.iter().all(|root| own.contains(root)) => false,
            Accessed::Places { node, .. } => match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Take { place, .. }) => {
                    of_root(form.analysis.places[place.index()].base)
                }
                _ => state.accessed_type(*node)?.is_none_or(|ty| program.holds_handle(ty)),
            },
            Accessed::Unresolved { within: Some(within) } => {
                within.iter().any(|root| !own.contains(root) && of_root(*root))
            }
            Accessed::Unresolved { within: None } => true,
        };
        if holds {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The roots an iteration creates: those its statements declare, each
/// iteration's own [PAR-2].
pub(super) fn iteration_roots(state: &State<'_>, points: &[Point]) -> HashSet<IrRootId> {
    let form = state.form();
    let mut roots = HashSet::new();
    for point in points {
        match &form.blocks[point.block.index()].instructions[point.index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Write {
                place, declares: true, ..
            }) => {
                roots.insert(form.analysis.places[place.index()].base);
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind { root, declares: true, .. }) => {
                roots.insert(*root);
            }
            _ => {}
        }
    }
    roots
}

/// The two members whose accesses are paired.
#[derive(Clone, Copy)]
pub(super) enum Members<'a> {
    /// Two statements, with the header of each loop inside one of them.
    Statements { loops: &'a [IrBlockId], facts: Facts },
    /// Two iterations of a counted loop.
    Iterations(&'a CountedLoop),
}

/// The facts the accesses of two statements are judged with.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Facts {
    /// Those before the first alone.
    BeforeFirst,
    /// Those and what each member has at its own access, in a state where the
    /// members are judged alone.
    AtEach,
}

/// Whether each value varies in a loop, by the loop's header where it is
/// inside a statement.
type Seen = HashMap<Option<IrBlockId>, HashMap<ValueId, bool>>;

/// A condition with the iterations its operand groups are of, and the points
/// of the two iterations' accesses.
type Posed = ((Condition, (u8, u8)), Vec<(u8, Point)>);

/// What the pairs of two members read, and what they have found.
struct Pairing<'s, 'f, 'a> {
    state: &'s mut State<'f>,
    at: Point,
    members: Members<'a>,
    own: &'a HashSet<IrRootId>,
    decide: Decide<'a>,
    seen: Seen,
    /// The point of each member's access of the pair being compared, whose
    /// facts that access is judged under [PAR-1], with the iteration it is
    /// of, 0 for a statement; none where only the facts before both hold.
    reached: Vec<(u8, Point)>,
    /// What each condition posed so far comes to, over the iterations its
    /// two operand groups are of, at the two iterations' accesses, with the
    /// ceiling a problem over one exceeds.
    answers: HashMap<Posed, (Answer, Option<Ceiling>)>,
    /// The ceiling a problem of the pair being compared exceeds, the atoms'
    /// where problems of it exceed both [DER-2].
    ceiling: Option<Ceiling>,
}

/// How the conditions under which two steps meet are decided.
#[derive(Clone, Copy)]
pub(super) enum Decide<'a> {
    /// By the one derivation over the facts of the state [DER-1].
    Standard,
    /// By the one derivation with the facts of the steps of a separation
    /// certificate holding as well [PRF-1].
    WithSteps(&'a [Fact]),
    /// By the one derivation over the facts connected to the condition, which
    /// says only whether it holds: a pair it does not refute is left open.
    Surely,
    /// By the basis alone [DER-3]: a pair it does not decide is left open.
    Basis,
}

/// What the pairs of two members' accesses give.
pub(super) struct Judged {
    /// The permission: not granted with the first refuted pair, or with the
    /// first pair left overlapping where none is refuted, so a refuted pair is
    /// never hidden behind an earlier open one.
    pub(super) verdict: Verdict,
    /// The first pair left overlapping in the order the pairs are judged,
    /// which a separation certificate's rejection names [PAR-3].
    pub(super) first: Option<Overlapping>,
}

/// The pairs of two members' accesses, judged at `at`. Two iterations of a
/// loop are one iteration's accesses twice, and each unordered pair is
/// judged once, each access with itself included. The pairs are judged in the
/// members' order, each access with every access after it. A pair of
/// accumulating accesses of one cell is not judged.
pub(super) fn pairs(
    state: &mut State<'_>,
    tree: &Tree<'_>,
    at: Point,
    members: Members<'_>,
    own: &HashSet<IrRootId>,
    (first, second): (&[Met], &[Met]),
    (tags, decide): (&Tags, Decide<'_>),
) -> Result<Judged, StateFailure> {
    let (mut first_found, mut refuted): (Option<Overlapping>, Option<Overlapping>) = (None, None);
    let mut pairing = Pairing {
        state,
        at,
        members,
        own,
        decide,
        seen: Seen::new(),
        reached: Vec::new(),
        answers: HashMap::new(),
        ceiling: None,
    };
    for (position, one) in first.iter().enumerate() {
        let others = if matches!(members, Members::Iterations(_)) { &second[position..] } else { second };
        for other in others {
            if !one.access.kind.writes() && !other.access.kind.writes() {
                continue;
            }
            let accumulating = match (tags.get(&(one.point, one.index)), tags.get(&(other.point, other.index))) {
                (Some(left), Some(right)) => left == right,
                _ => false,
            };
            if accumulating {
                continue;
            }
            let Some(disposition) = pairing.disposition(one, other)? else {
                continue;
            };
            let overlapping = Overlapping {
                first: site(tree, one),
                second: site(tree, other),
                disposition,
            };
            if refuted.is_none() && disposition == Disposition::Refuted {
                refuted = Some(overlapping.clone());
            }
            if first_found.is_none() {
                first_found = Some(overlapping);
            }
        }
    }
    Ok(Judged {
        verdict: refuted
            .or_else(|| first_found.clone())
            .map_or(Verdict::Granted, Verdict::NotGranted),
        first: first_found,
    })
}

fn site(tree: &Tree<'_>, met: &Met) -> AccessSite {
    AccessSite {
        node: tree.origin(met.point),
        kind: met.access.kind,
    }
}

impl Pairing<'_, '_, '_> {
    /// How two accesses stand: `None` where they are disjoint.
    fn disposition(&mut self, one: &Met, other: &Met) -> Result<Option<Disposition>, StateFailure> {
        let (left, right) = match (&one.access.place, &other.access.place) {
            (Accessed::Places { node: left, .. }, Accessed::Places { node: right, .. }) => (*left, *right),
            (left, right) => {
                let within = |place: &Accessed| match place {
                    Accessed::Places { roots, .. } => Some(roots.clone()),
                    Accessed::Unresolved { within } => within.clone(),
                };
                let shared = match (within(left), within(right)) {
                    (Some(left), Some(right)) => Some(left.into_iter().filter(|root| right.contains(root)).collect::<Vec<_>>()),
                    (Some(roots), None) | (None, Some(roots)) => Some(roots),
                    (None, None) => None,
                };
                let apart = shared.is_some_and(|roots| roots.iter().all(|root| self.own.contains(root)));
                return Ok((!apart).then_some(Disposition::Open));
            }
        };
        let places = self.state.places_mut();
        let (Some(left), Some(right)) = (stored(places, left), stored(places, right)) else {
            return Ok(None);
        };
        self.reached = match self.members {
            Members::Iterations(_) => vec![(1, one.point), (2, other.point)],
            Members::Statements { facts: Facts::AtEach, .. } => vec![(0, one.point), (0, other.point)],
            Members::Statements { facts: Facts::BeforeFirst, .. } => Vec::new(),
        };
        self.ceiling = None;
        let one_argument = one.point == other.point
            && one.access.argument == other.access.argument
            && one.access.kind == other.access.kind;
        let either_order = one_argument && matches!(self.members, Members::Iterations(_));
        let stands = place_graph::stands(&mut Walked { pairing: self, either_order }, left, right)?;
        Ok(if !stands.overlap {
            None
        } else if stands.surely {
            Some(Disposition::Refuted)
        } else if let (true, Some(ceiling)) = (stands.over, self.ceiling) {
            Some(Disposition::OverCeiling(ceiling))
        } else {
            Some(Disposition::Open)
        })
    }

    /// The values two steps at one position name that may be another in each
    /// member.
    fn varying(&mut self, left: Step, right: Step) -> HashSet<ValueId> {
        let (left, right) = (left.values(), right.values());
        let state = &*self.state;
        let mut varying = HashSet::new();
        match self.members {
            Members::Iterations(counted) => {
                let seen = self.seen.entry(None).or_default();
                varying.extend(left.into_iter().chain(right).filter(|value| state.varies(counted, *value, seen)));
            }
            Members::Statements { loops, .. } => {
                for header in loops {
                    let seen = self.seen.entry(Some(*header)).or_default();
                    let mut of_loop = |values: &[ValueId]| {
                        values
                            .iter()
                            .copied()
                            .filter(|value| state.varies_in_loop(*header, *value, seen))
                            .collect::<Vec<_>>()
                    };
                    let (one, other) = (of_loop(&left), of_loop(&right));
                    if !one.is_empty() && !other.is_empty() {
                        varying.extend(one.into_iter().chain(other));
                    }
                }
            }
        }
        varying
    }

    /// What `condition` comes to where its first operand group is of the
    /// left step if `left_first`, the left places being the first member's;
    /// `either_order` where the left places may as well be the second's.
    fn answer(&mut self, condition: Condition, left_first: bool, either_order: bool) -> Result<Answer, StateFailure> {
        if matches!(self.members, Members::Statements { .. }) {
            return self.decided(condition, (0, 0));
        }
        let (first, second) = if left_first { ((1, 2), (2, 1)) } else { ((2, 1), (1, 2)) };
        let answer = self.decided(condition.clone(), first)?;
        if either_order && answer != Answer::Fails && self.decided(condition, second)? == Answer::Fails {
            return Ok(Answer::Fails);
        }
        Ok(answer)
    }

    /// What the derivation finds of `condition` with its operand groups of
    /// the iterations `copies`, posed once.
    fn decided(&mut self, condition: Condition, copies: (u8, u8)) -> Result<Answer, StateFailure> {
        // The groups of these two relations trade places, so each is one
        // problem in both orders.
        let posed = match (condition, copies) {
            (Condition::Equal(left, right), (2, 1)) => (Condition::Equal(right, left), (1, 2)),
            (Condition::RangesMeet { left, right }, (2, 1)) => (Condition::RangesMeet { left: right, right: left }, (1, 2)),
            posed => posed,
        };
        let key = (posed, self.reached.clone());
        if let Some(&(answer, ceiling)) = self.answers.get(&key) {
            self.exceeded(ceiling);
            return Ok(answer);
        }
        let (posed, reached) = &key;
        #[cfg(test)]
        place_graph::counted::add(0, 1);
        let counted = match self.members {
            Members::Iterations(counted) => Some(counted),
            Members::Statements { .. } => None,
        };
        let outcome = match self.decide {
            Decide::Standard => Some(derive::meeting(self.state, self.at, counted, reached, posed)?.0),
            Decide::Surely => {
                derive::surely_meeting(self.state, self.at, counted, reached, posed)?.then_some(Outcome::Refuted)
            }
            Decide::WithSteps(steps) => Some(derive::meeting_with(self.state, self.at, counted, reached, steps, posed)?.0),
            Decide::Basis => derive::meeting_basis(self.state, self.at, counted, reached, posed)?.then_some(Outcome::Proved),
        };
        let (answer, ceiling) = match outcome {
            Some(Outcome::Proved) => (Answer::Fails, None),
            Some(Outcome::Refuted) => (Answer::Holds, None),
            Some(Outcome::OverCeiling(ceiling)) => (Answer::OverCeiling, Some(ceiling)),
            Some(Outcome::Open { .. }) | None => (Answer::Open, None),
        };
        self.answers.insert(key, (answer, ceiling));
        self.exceeded(ceiling);
        Ok(answer)
    }

    /// Notes the ceiling a problem of the pair exceeds.
    fn exceeded(&mut self, ceiling: Option<Ceiling>) {
        if self.ceiling != Some(Ceiling::Atoms) {
            self.ceiling = ceiling.or(self.ceiling);
        }
    }
}

/// One comparison of two accesses.
struct Walked<'p, 's, 'f, 'a> {
    pairing: &'p mut Pairing<'s, 'f, 'a>,
    /// Whether the two are accesses of one kind that one instruction makes in
    /// two iterations through one argument, or both through none: an access
    /// with itself, or two entries of the argument's row. Which iteration
    /// takes which place is then no matter: a certificate whose steps name
    /// the two in one order separates them in either.
    either_order: bool,
}

impl Judge for Walked<'_, '_, '_, '_> {
    type Root = IrRootId;
    type Step = Step;
    type Failure = StateFailure;

    fn graph(&self) -> &PlaceGraph<IrRootId, Step> {
        self.pairing.state.places()
    }

    fn shares(&self, left: IrRootId, right: IrRootId) -> bool {
        left == right && !self.pairing.own.contains(&left)
    }

    fn position(&mut self, left: Step, right: Step) -> Result<Position, StateFailure> {
        let varying = self.pairing.varying(left, right);
        position(left, right, &|value| !varying.contains(&value), |condition, left_first| {
            // A problem at one point names a value once, so it does not
            // decide a condition on a value that is another in each
            // statement.
            if matches!(self.pairing.members, Members::Statements { .. })
                && condition.operands().iter().any(|value| varying.contains(value))
            {
                return Ok(Answer::Open);
            }
            self.pairing.answer(condition, left_first, self.either_order)
        })
    }
}

/// Whether the accesses each call of `calls` makes through different arguments
/// are apart where one of them writes, in the state before the call [EFF-5,
/// OWN-7]. A call that makes none through two of them is not judged.
pub(super) fn arguments_apart(state: &mut State<'_>, calls: &HashSet<Point>) -> Result<bool, StateFailure> {
    let own = HashSet::new();
    for call in calls {
        let accesses = mets(state, &[*call])?;
        let mut pairing = Pairing {
            state: &mut *state,
            at: *call,
            members: Members::Statements { loops: &[], facts: Facts::BeforeFirst },
            own: &own,
            decide: Decide::Standard,
            seen: Seen::new(),
            reached: Vec::new(),
            answers: HashMap::new(),
            ceiling: None,
        };
        let mut compared = false;
        for (position, one) in accesses.iter().enumerate() {
            for other in &accesses[position + 1..] {
                if one.access.argument == other.access.argument || !(one.access.kind.writes() || other.access.kind.writes()) {
                    continue;
                }
                compared = true;
                if pairing.disposition(one, other)?.is_some() {
                    return Ok(false);
                }
            }
        }
        if !compared {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The cells `member` accumulates, by the first write of each [PAR-4]; a
/// root the member creates, one of `own`, is its own storage and no cell.
fn cells(tree: &Tree<'_>, member: &[Met], own: &HashSet<IrRootId>, tags: &Tags) -> Vec<Cell> {
    let mut cells: Vec<Cell> = Vec::new();
    for met in member {
        if !met.access.kind.writes() || matches!(&met.access.place, Accessed::Places { roots, .. } if roots.iter().all(|root| own.contains(root))) {
            continue;
        }
        let Some(accumulation) = tags.get(&(met.point, met.index)) else {
            continue;
        };
        let cell = Cell {
            node: tree.origin(met.point),
            accumulation: accumulation.clone(),
        };
        if !cells.contains(&cell) {
            cells.push(cell);
        }
    }
    cells
}
