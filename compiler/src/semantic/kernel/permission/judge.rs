//! The pair judgment of the overlap permission: every ordered pair of
//! adjacent statements [PAR-1] and every counted loop's two iterations
//! [PAR-2] of one function, and the obligation of a loop's separation
//! certificate [PAR-3].
//!
//! The counted loops are judged from the outside in. One whose accesses are
//! apart still has no permission where an obligation of its body, or the
//! separation a permission around it rests on, is derived only with what the
//! members before establish (`alone`).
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
//! iterations' accesses are judged with the facts each iteration has at its
//! own access as well, its branch conditions among them where the state holds
//! them; two adjacent statements' accesses are judged with the facts before
//! the first alone, which grants less than [PAR-1] allows. A loop whose
//! certificate holds needs no judgment of its pairs [PAR-3]. Two
//! iterations' values are named once per iteration, so a value of the loop
//! is never the same in both. Nor is a value of a loop inside one of two
//! adjacent statements that both name: that statement's accesses are every
//! iteration's, and the other statement reads the last one's.

use std::collections::{HashMap, HashSet};

use super::super::derive::instances::Ceiling;
use super::super::derive::{self, Outcome};
use super::super::meeting::Answers;
use super::super::state::compare::{Answer, FormedUnder, position, stored};
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::sides::{Pages, Through};
use super::super::state::values::{Condition, Step, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::super::state::accesses::Accessed;
use super::super::state::facts::Fact;
use super::accumulate::{Met, Summaries, Tags, accumulating};
use super::alone::{self, Loop};
use super::members::Tree;
use super::{
    AccessSite, Apart, Body, Cell, Disposition, Exclusion, LoopPermission, Overlapping, PairPermission, Permissions, Program, Verdict,
};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrRegionId, IrRootId};
use crate::semantic::place_graph::{self, Judge, PlaceGraph, PlaceId, Position};

/// The permissions of one function of `program`.
pub(crate) fn permissions(
    program: &Program<'_>,
    body: &Body,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Permissions, StateFailure> {
    let form = &body.form;
    let mut state = State::new(form, body.function.id, program.callees, program.types)?;
    let tree = Tree::new(form, &body.function, &state);
    let mut permissions = Permissions::default();
    for (first, second) in tree.adjacent() {
        let (Some(first_node), Some(second_node)) = (tree.node(first), tree.node(second)) else {
            return Err(StateFailure(format!(
                "the statements of regions {} and {} have no node",
                first.0, second.0
            )));
        };
        let verdict = statements(program, body, &tree, &mut state, (first, second), summaries)?;
        permissions.pairs.push(PairPermission {
            first: first_node,
            second: second_node,
            verdict,
        });
    }
    let mut granted: Vec<Loop> = Vec::new();
    for (region, id) in tree.counted_loops() {
        let Some(node) = tree.node(region) else {
            return Err(StateFailure(format!("the counted loop of region {} has no node", region.0)));
        };
        let Iterations::Counted(counted) = state.counted_loop(region)? else {
            continue;
        };
        let points = tree.iteration(region);
        let member = mets(&mut state, &points)?;
        let own = iteration_roots(&state, &points);
        let tags = accumulating(&mut state, &[(points.as_slice(), member.as_slice())], Some(&mut *summaries))?;
        let cells = cells(&tree, &member, &own, &tags);
        let apart = super::apart::judge(program, body, &tree, (region, id), (&[region], &[]));
        // A certificate that holds has established the disjointness [PAR-2]
        // asks for [PAR-3], so the loop's pairs are not judged again.
        let verdict = match tree.exclusion(program, &body.function, &points, tree.body(region), Some(id)) {
            Some(exclusion) => Verdict::Excluded(exclusion),
            None if ends_handles(program, &state, &member, &own)? => Verdict::Excluded(Exclusion::SharedHandle),
            None if apart == Some(Apart::Holds) => Verdict::Granted,
            None => pairs(&mut state, &tree, counted.entry, Members::Iterations(&counted), &own, (&member, &member), (&tags, Decide::Standard))?.verdict,
        };
        let candidate = Loop { id, region, certified: apart == Some(Apart::Holds) };
        let verdict = match verdict {
            Verdict::Granted => alone::resting(program, body, &tree, &granted, candidate).map_or(Verdict::Granted, Verdict::Rests),
            refused => refused,
        };
        if verdict == Verdict::Granted {
            granted.push(candidate);
        }
        permissions.loops.push(LoopPermission {
            node,
            verdict,
            cells,
            apart,
        });
    }
    Ok(permissions)
}

/// The verdict of two adjacent statements, judged in the state before the
/// first [PAR-1].
fn statements(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    state: &mut State<'_>,
    (first, second): (IrRegionId, IrRegionId),
    summaries: &mut Summaries<'_, '_>,
) -> Result<Verdict, StateFailure> {
    let (first_points, second_points) = (tree.statement(first).to_vec(), tree.statement(second).to_vec());
    for (points, region) in [(&first_points, first), (&second_points, second)] {
        if let Some(exclusion) = tree.exclusion(program, &body.function, points, &[region], None) {
            return Ok(Verdict::Excluded(exclusion));
        }
    }
    let members = [mets(state, &first_points)?, mets(state, &second_points)?];
    for (points, member) in [(&first_points, &members[0]), (&second_points, &members[1])] {
        // The roots a statement declares are its own for this exclusion
        // alone: another statement's access of one still meets it.
        if ends_handles(program, state, member, &iteration_roots(state, points))? {
            return Ok(Verdict::Excluded(Exclusion::SharedHandle));
        }
    }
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
        Some(summaries),
    )?;
    let regions = &state.form().analysis.regions;
    let loops = [first, second]
        .into_iter()
        .flat_map(|region| state.loop_headers(regions[region.index()].blocks.clone()))
        .collect::<Vec<_>>();
    Ok(pairs(state, tree, at, Members::Statements(&loops), &HashSet::new(), (&members[0], &members[1]), (&tags, Decide::Standard))?.verdict)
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

/// Whether a member may end a handle of a shared object it does not own
/// [PAR-1]: it writes or consumes a place outside `own`, the roots it
/// creates, whose type is or holds one. A place moved out of consumes its
/// whole owner [WIN-3]. Rebinding a reference variable stores no value of its
/// referent's type [REF-1]. A place that is not typed may hold one.
fn ends_handles(
    program: &Program<'_>,
    state: &State<'_>,
    member: &[Met],
    own: &HashSet<IrRootId>,
) -> Result<bool, StateFailure> {
    let form = state.form();
    let of_root = |root: IrRootId| {
        form.analysis
            .roots
            .get(root.index())
            .and_then(|root| form.analysis.types.get(root.ty.index()))
            .is_none_or(|ty| program.holds_handle(*ty))
    };
    for met in member {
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
    /// Two adjacent statements, with the header of each loop inside one of
    /// them.
    Statements(&'a [IrBlockId]),
    /// Two iterations of a counted loop.
    Iterations(&'a CountedLoop),
}

/// Whether each value varies in a loop, by the loop's header where it is
/// inside a statement.
type Seen = HashMap<Option<IrBlockId>, HashMap<ValueId, bool>>;

/// What the pairs of two members read, and what they have found.
struct Pairing<'s, 'f, 'a> {
    state: &'s mut State<'f>,
    at: Point,
    members: Members<'a>,
    own: &'a HashSet<IrRootId>,
    decide: Decide<'a>,
    seen: Seen,
    /// Each of two iterations with the point of its access of the pair being
    /// compared, whose facts that iteration's access is judged under [PAR-1];
    /// none for two statements.
    reached: Vec<(u8, Point)>,
    /// What each condition posed so far comes to, over the iterations its
    /// two operand groups are of, at the two iterations' accesses.
    answers: Answers,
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
        answers: Answers::default(),
        ceiling: None,
    };
    for (position, one) in first.iter().enumerate() {
        let others = if matches!(members, Members::Iterations(counted) if !counted.ordered) { &second[position..] } else { second };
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
            Members::Statements(_) => Vec::new(),
        };
        self.ceiling = None;
        let one_argument = one.point == other.point
            && one.access.argument == other.access.argument
            && one.access.kind == other.access.kind;
        let either_order = one_argument && matches!(self.members, Members::Iterations(_));
        let points = [one.point, other.point];
        let pages = [
            self.pages(left, right, one.access.through)?,
            self.pages(right, left, other.access.through)?,
        ];
        let walked = &mut Walked {
            pairing: self,
            points,
            pages,
            either_order,
        };
        let stands = place_graph::stands(walked, left, right)?;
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

    /// What the pages of the access of `node` through `through` were formed
    /// under, where a window part of `other` may lie beside one.
    fn pages(&mut self, node: PlaceId, other: PlaceId, through: Through) -> Result<Pages, StateFailure> {
        let places = self.state.places();
        let meets = |node, step: fn(&Step) -> bool| {
            places
                .along(node)
                .into_iter()
                .any(|node| places.last(node).is_some_and(|(_, last)| step(&last)))
        };
        if meets(node, |step| matches!(step, Step::Page(_))) && meets(other, |step| matches!(step, Step::Part { .. })) {
            self.state.pages(through)
        } else {
            Ok(Pages::default())
        }
    }

    /// The values two steps at one position name, or were formed under, that
    /// may be another in each member.
    fn varying(&mut self, steps: [Step; 2], formed: [FormedUnder<'_>; 2]) -> HashSet<ValueId> {
        let [left, right] = [0, 1].map(|side: usize| {
            let mut values = steps[side].values();
            values.extend(formed[side].unwrap_or_default());
            values
        });
        let state = &*self.state;
        let mut varying = HashSet::new();
        match self.members {
            Members::Iterations(counted) => {
                let seen = self.seen.entry(None).or_default();
                varying.extend(left.into_iter().chain(right).filter(|value| state.varies(counted, *value, seen)));
            }
            Members::Statements(loops) => {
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
        if matches!(self.members, Members::Statements(_)) {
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
        let Self {
            state,
            at,
            members,
            decide,
            reached,
            answers,
            ..
        } = self;
        let counted = match *members {
            Members::Iterations(counted) => Some(counted),
            Members::Statements(_) => None,
        };
        let (answer, ceiling) = answers.get((condition, copies), reached, |(posed, reached)| {
            Ok(match *decide {
                Decide::Standard => Some(derive::meeting(state, *at, counted, reached, posed)?.0),
                Decide::WithSteps(steps) => Some(derive::meeting_with(state, *at, counted, reached, steps, posed)?.0),
                Decide::Basis => derive::meeting_basis(state, *at, counted, reached, posed)?.then_some(Outcome::Proved),
            })
        })?;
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
    /// The points of the left and of the right access.
    points: [Point; 2],
    /// What the pages of the left and of the right places were formed under.
    pages: [Pages; 2],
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
        self.steps([left, right], [None, None])
    }

    /// A window part begins at the length its window has where its access is
    /// made [WIN-2].
    fn at(&mut self, (left, one): (PlaceId, Step), (right, other): (PlaceId, Step)) -> Result<Position, StateFailure> {
        let state = &mut *self.pairing.state;
        let above = [left, right].map(|node| state.places().last(node).map(|(above, _)| above));
        let one = state.part_at(one, above, self.points[0])?;
        let other = state.part_at(other, [above[1], above[0]], self.points[1])?;
        self.steps([one, other], [Some(left), Some(right)])
    }
}

impl Walked<'_, '_, '_, '_> {
    /// How two steps at one position stand, each the last of its node.
    fn steps(&mut self, steps: [Step; 2], nodes: [Option<PlaceId>; 2]) -> Result<Position, StateFailure> {
        let Self {
            pairing,
            pages,
            either_order,
            ..
        } = self;
        let formed = [0, 1].map(|side: usize| nodes[side].and_then(|node| pages[side].formed(node)));
        let varying = pairing.varying(steps, formed);
        position(steps[0], steps[1], formed, &|value| !varying.contains(&value), |condition, left_first| {
            // A problem at one point names a value once, so it does not
            // decide a condition on a value that is another in each
            // statement.
            if matches!(pairing.members, Members::Statements(_))
                && condition.operands().iter().any(|value| varying.contains(value))
            {
                return Ok(Answer::Open);
            }
            pairing.answer(condition, left_first, *either_order)
        })
    }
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
