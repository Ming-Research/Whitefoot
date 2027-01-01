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
//! access as well, its branch conditions among them. Contradictory facts
//! separate even identical places, since the two accesses cannot both
//! occur [DER-1]. A loop whose
//! certificate holds needs no judgment of its pairs [PAR-3]. Two
//! iterations' values are named once per iteration, so a value of the loop
//! is never the same in both. Nor is a value of a loop inside one of two
//! adjacent statements that both name: that statement's accesses are every
//! iteration's, and the other statement reads the last one's.

use std::collections::{HashMap, HashSet};

use super::super::derive::instances::Ceiling;
use super::super::derive::{self, Outcome};
use super::super::meeting::Answers;
use super::super::state::accesses::Accessed;
use super::super::state::compare::{Answer, FormedUnder, position, stored};
use super::super::state::facts::Fact;
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::sides::{Pages, Side, Through};
use super::super::state::values::{Condition, Step, ValueId};
use super::super::state::words::Word;
use super::super::state::{Point, State, StateFailure};
use super::accumulate::{Met, Summaries, Tags, accumulating};
use super::alone::Found;
use super::layers::Layers;
use super::members::Tree;
use super::{
    AccessSite, Cell, Disposition, Exclusion, LoopPermission, Overlapping, PairPermission,
    Permissions, Program, Read, Resting, Verdict,
};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrInstruction, IrPlaceId, IrRegionId, IrRootId, IrStep,
};
use crate::semantic::overlap::{AddedConflict, AddedRead, SharedWrite};
use crate::semantic::place_graph::{self, Judge, PlaceGraph, PlaceId, Position};

/// The permissions of the function of `program` that `read` is of.
///
/// What excludes a member is found first, in a state no source has added to,
/// and with it two adjacent statements that surely meet at accesses both made
/// in the block the first begins in. What is left, the accesses of every
/// counted loop's iterations included, is judged over the state of the fact
/// sources, each member alone (`layers`); where that state fails, none of it
/// is granted.
pub(crate) fn permissions(
    program: &Program<'_>,
    read: Read<'_>,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Permissions, StateFailure> {
    let (function, form) = (read.function, read.form);
    let mut state = read.state()?;
    let tree = Tree::new(form, function, &state);
    let mut permissions = Permissions::default();
    let found = Found::default();
    let mut layers = Layers::new(read, &tree, &found);
    for (first, second) in tree.adjacent() {
        let (Some(first_node), Some(second_node)) = (tree.node(first), tree.node(second)) else {
            return Err(StateFailure(format!(
                "the statements of regions {} and {} have no node",
                first.0, second.0
            )));
        };
        let mut excluded = [first, second].into_iter().find_map(|region| {
            tree.exclusion(program, function, tree.statement(region), &[region], None)
        });
        for region in [first, second] {
            if excluded.is_none() && ends_handles(program, &mut state, tree.statement(region))? {
                excluded = Some(Exclusion::SharedHandle);
            }
        }
        let settled = match excluded {
            Some(exclusion) => Some(Verdict::Excluded(exclusion)),
            // A member with nothing to do is apart from any other.
            None if tree.begins(first).is_none() || tree.begins(second).is_none() => {
                Some(Verdict::Granted)
            }
            None => refuted(statements(
                &tree,
                &mut state,
                (first, second),
                Facts::BeforeFirst,
            )?),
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
            return Err(StateFailure(format!(
                "the counted loop of region {} has no node",
                region.0
            )));
        };
        let Some(written) = outside(&tree, &mut state, region, summaries)? else {
            continue;
        };
        let points = tree.iteration(region);
        let excluded = match tree.exclusion(program, function, &points, tree.body(region), Some(id))
        {
            Some(exclusion) => Some(exclusion),
            None => ends_handles(program, &mut state, &points)?.then_some(Exclusion::SharedHandle),
        };
        let settled = excluded.map(Verdict::Excluded);
        layers.counted((region, id), settled.is_none());
        permissions.loops.push(LoopPermission {
            node,
            verdict: settled.unwrap_or_else(unjudged),
            cells: written.cells,
            shared: written.shared,
            outlives: written.outlives,
            entered: written.entered,
            added: Vec::new(),
            apart: None,
        });
    }
    layers.judge(program.rows, summaries, &mut permissions);
    Ok(permissions)
}

/// The verdict of two adjacent statements where some pair of accesses surely
/// meets, which no fact of a member undoes.
fn refuted(verdict: Verdict) -> Option<Verdict> {
    matches!(&verdict, Verdict::NotGranted(overlapping) if overlapping.disposition == Disposition::Refuted).then_some(verdict)
}

fn unjudged() -> Verdict {
    Verdict::Rests(Resting::Unjudged(
        "the walk of the function did not reach it".into(),
    ))
}

/// What the iterations of a loop write that is not each one's own.
pub(super) struct Written {
    /// The cells they accumulate.
    pub(super) cells: Vec<Cell>,
    /// The writes that accumulate them.
    pub(super) shared: Vec<SharedWrite>,
    /// Whether they write any such place.
    pub(super) outlives: bool,
    /// The references they form to entries of a map they do not create.
    pub(super) entered: Vec<NodePath>,
}

/// One iteration of a counted loop, which stands for any two.
struct Iteration {
    counted: CountedLoop,
    points: Vec<Point>,
    /// Its accesses.
    member: Vec<Met>,
    /// The roots it creates.
    own: HashSet<IrRootId>,
    /// Its accumulating accesses.
    tags: Tags,
}

/// An iteration of the counted loop of `region`; none where no path reaches
/// the loop's test.
fn iteration(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Option<Iteration>, StateFailure> {
    let Iterations::Counted(counted) = state.counted_loop(region)? else {
        return Ok(None);
    };
    let points = tree.iteration(region);
    let member = mets(state, &points)?;
    let own = iteration_roots(state, &points);
    let tags = accumulating(
        state,
        tree.uses(),
        &[(points.as_slice(), member.as_slice(), &own)],
        Some(summaries),
    )?;
    Ok(Some(Iteration {
        counted,
        points,
        member,
        own,
        tags,
    }))
}

/// What the iterations of the counted loop of `region` write outside
/// themselves; none where no path reaches its test.
fn outside(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Option<Written>, StateFailure> {
    let Some(Iteration {
        points,
        member,
        own,
        tags,
        ..
    }) = iteration(tree, state, region, summaries)?
    else {
        return Ok(None);
    };
    Ok(Some(Written {
        cells: cells(tree, &member, &own, &tags),
        shared: accumulating_writes(tree, &member, &own, &tags),
        outlives: member
            .iter()
            .any(|met| met.access.kind.writes() && !within(met, &own)),
        entered: entries_formed(state, &points, &own)
            .into_iter()
            .map(|(at, ..)| tree.origin(at))
            .collect(),
    }))
}

/// The accesses of two iterations of the counted loop of `region`, each with
/// what its own iteration has at it; none where no path reaches its test.
pub(super) fn iterations(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Option<Verdict>, StateFailure> {
    let Some(Iteration {
        counted,
        member,
        own,
        tags,
        ..
    }) = iteration(tree, state, region, summaries)?
    else {
        return Ok(None);
    };
    let members = Members::Iterations(&counted);
    let judged = pairs(
        state,
        tree,
        counted.entry,
        members,
        &own,
        (&member, &member),
        (&tags, Decide::Standard),
    )?;
    Ok(Some(judged.verdict))
}

/// The writes that accumulate a cell two iterations of the counted loop of
/// `region` may both access, which has no separation certificate.
pub(super) fn shared(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    summaries: &mut Summaries<'_, '_>,
) -> Result<Vec<SharedWrite>, StateFailure> {
    let Some(Iteration {
        counted,
        member,
        own,
        tags,
        ..
    }) = iteration(tree, state, region, summaries)?
    else {
        return Ok(Vec::new());
    };
    shared_cells(
        state,
        tree,
        &counted,
        &own,
        &member,
        (&tags, Decide::Standard),
    )
}

/// Each reference that may be written through which the instructions at
/// `points` form to entries of a map, with its place and how many of its steps
/// lead to the map; none of a map whose binding, one of `own`, they declare.
fn entries_formed(
    state: &State<'_>,
    points: &[Point],
    own: &HashSet<IrRootId>,
) -> Vec<(Point, IrPlaceId, usize)> {
    let form = state.form();
    let mut formed = Vec::new();
    for point in points {
        let IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
            place,
            writable: Some(true),
            ..
        }) = &form.blocks[point.block.index()].instructions[point.index]
        else {
            continue;
        };
        let named = &form.analysis.places[place.index()];
        // Of the bases a subscript has, only a map takes one that is no
        // integer [OP-4].
        if let Some((IrStep::Index { offset, .. }, above)) = named.steps.split_last()
            && state.is_key(*offset)
            && (!own.contains(&named.base) || matches!(named.steps.first(), Some(IrStep::Referent)))
        {
            formed.push((*point, *place, above.len()));
        }
    }
    formed
}

/// Every reference an iteration of the loop of `region` forms to entries of a
/// map it does not create.
pub(super) fn formed(tree: &Tree<'_>, state: &State<'_>, region: IrRegionId) -> Vec<NodePath> {
    let points = tree.iteration(region);
    let own = iteration_roots(state, &points);
    entries_formed(state, &points, &own)
        .into_iter()
        .map(|(at, ..)| tree.origin(at))
        .collect()
}

/// The references an iteration of the counted loop of `region` forms to
/// entries of a map that another iteration may access or form one in too: the
/// permission compares what is read and written, and lowering may move every
/// entry of a map to select one to write.
pub(super) fn entered(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
) -> Result<Vec<NodePath>, StateFailure> {
    let Iterations::Counted(counted) = state.counted_loop(region)? else {
        return Ok(Vec::new());
    };
    let points = tree.iteration(region);
    let own = iteration_roots(state, &points);
    let mut maps = Vec::new();
    for (at, place, above) in entries_formed(state, &points, &own) {
        maps.push((at, state.above_side(place, at, above)?));
    }
    if maps.is_empty() {
        return Ok(Vec::new());
    }
    let member = mets(state, &points)?;
    let mut pairing = Pairing::new(
        state,
        counted.entry,
        Members::Iterations(&counted),
        &own,
        Decide::Standard,
    );
    let mut entered = Vec::new();
    for (at, map) in &maps {
        let shared = match map {
            None => true,
            Some(map) => {
                let mut shared = false;
                let roots = pairing.state.places().roots(map.node);
                for (other, beside) in &maps {
                    shared = shared
                        || match beside {
                            None => true,
                            Some(beside) => pairing.sides_meet(
                                (*at, map),
                                (*other, beside.node, beside.pages.clone()),
                            )?,
                        };
                }
                for met in &member {
                    shared = shared
                        || match met.access.place {
                            Accessed::Unresolved { .. } => roots.iter().any(|root| {
                                !own.contains(root) && met.access.place.may_reach(*root)
                            }),
                            Accessed::Places { node, .. } => {
                                match stored(pairing.state.places_mut(), node) {
                                    None => false,
                                    Some(node) => {
                                        let pages =
                                            pairing.pages(node, map.node, met.access.through)?;
                                        pairing.sides_meet((*at, map), (met.point, node, pages))?
                                    }
                                }
                            }
                        };
                }
                shared
            }
        };
        if shared {
            entered.push(tree.origin(*at));
        }
    }
    Ok(entered)
}

/// The writes among the accesses `member` of one iteration of `counted` that
/// accumulate a cell another iteration may access too: those of the pairs that
/// the pair judgment leaves alone as accumulating one cell, where the two are
/// not disjoint. A write found once is not asked of again.
pub(super) fn shared_cells(
    state: &mut State<'_>,
    tree: &Tree<'_>,
    counted: &CountedLoop,
    own: &HashSet<IrRootId>,
    member: &[Met],
    (tags, decide): (&Tags, Decide<'_>),
) -> Result<Vec<SharedWrite>, StateFailure> {
    let members = Members::Iterations(counted);
    let mut pairing = Pairing::new(state, counted.entry, members, own, decide);
    let mut shared = Vec::new();
    for (position, one) in member.iter().enumerate() {
        for other in others(members, member, position) {
            if !accumulate_one_cell(tags, one, other) {
                continue;
            }
            let writes = [one, other]
                .into_iter()
                .filter(|met| met.access.kind.writes())
                .map(|met| written(tree, met))
                .filter(|write| !shared.contains(write))
                .collect::<Vec<_>>();
            if !writes.is_empty() && pairing.disposition(one, other)?.is_some() {
                shared.extend(writes);
                shared.dedup();
            }
        }
    }
    Ok(shared)
}

/// Whether the places `one` and `other`, of one of two statements of a run
/// each, the first before the second, are proved disjoint with the facts each
/// has at its own point [PAR-1, OWN-7].
pub(super) fn disjoint(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    (first, second): (IrRegionId, IrRegionId),
    (one, other): (&(Point, Side), &(Point, Side)),
) -> Result<bool, StateFailure> {
    let Some(at) = tree.statement(first).first().copied() else {
        return Ok(false);
    };
    let loops = loops_inside(state, [first, second]);
    let members = Members::Statements {
        loops: &loops,
        facts: Facts::AtEach,
    };
    let own = HashSet::new();
    let mut pairing = Pairing::new(state, at, members, &own, Decide::Standard);
    let points = [one.0, other.0];
    pairing.reached = points.map(|point| (0, point)).to_vec();
    let pages = [one.1.pages.clone(), other.1.pages.clone()];
    Ok(pairing
        .compared((one.1.node, other.1.node), points, pages, false)?
        .is_none())
}

/// A read an overlapped execution adds, with the words it is of; none where
/// one is not known.
pub(super) struct Early {
    pub(super) read: AddedRead,
    pub(super) at: Point,
    pub(super) words: Option<Vec<Word>>,
}

/// Each of `reads`, made by one iteration of the counted loop of `region`, that
/// is not shown apart from a write of another, with the first such write. A
/// write that accumulates leaves each word as it is: it gives a cell a number,
/// a truth value or a constant.
pub(super) fn early(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    region: IrRegionId,
    reads: &[Early],
    summaries: &mut Summaries<'_, '_>,
) -> Result<Vec<AddedConflict>, StateFailure> {
    let Some(Iteration {
        counted,
        member,
        own,
        tags,
        ..
    }) = iteration(tree, state, region, summaries)?
    else {
        return Ok(Vec::new());
    };
    early_reads(
        state,
        tree,
        (&counted, &own),
        reads,
        &member,
        (&tags, Decide::Standard),
    )
}

/// [`early`] of the accesses `member` of one iteration of `counted`.
pub(super) fn early_reads(
    state: &mut State<'_>,
    tree: &Tree<'_>,
    (counted, own): (&CountedLoop, &HashSet<IrRootId>),
    reads: &[Early],
    member: &[Met],
    (tags, decide): (&Tags, Decide<'_>),
) -> Result<Vec<AddedConflict>, StateFailure> {
    let members = Members::Iterations(counted);
    let mut pairing = Pairing::new(state, counted.entry, members, own, decide);
    let writes = member
        .iter()
        .filter(|met| {
            met.access.kind.writes()
                && !within(met, own)
                && !tags.contains_key(&(met.point, met.index))
        })
        .collect::<Vec<_>>();
    // Of two iterations in an order, either may be the one that reads.
    let orders: &[bool] = if counted.ordered {
        &[true, false]
    } else {
        &[true]
    };
    pairing.conflicts(tree, reads, &writes, orders)
}

/// The reads `reads` of the statement `reader`, one of two of a run, that are
/// not shown apart from a write of the other, with the first such write.
pub(super) fn early_beside(
    tree: &Tree<'_>,
    state: &mut State<'_>,
    (first, second): (IrRegionId, IrRegionId),
    reader: IrRegionId,
    reads: &[Early],
) -> Result<Vec<AddedConflict>, StateFailure> {
    let writer = if reader == first { second } else { first };
    let (Some(at), false) = (tree.statement(first).first().copied(), reads.is_empty()) else {
        return Ok(Vec::new());
    };
    let member = mets(state, tree.statement(writer))?;
    let writes = member
        .iter()
        .filter(|met| met.access.kind.writes())
        .collect::<Vec<_>>();
    let loops = loops_inside(state, [first, second]);
    let members = Members::Statements {
        loops: &loops,
        facts: Facts::AtEach,
    };
    let own = HashSet::new();
    Pairing::new(state, at, members, &own, Decide::Standard).conflicts(
        tree,
        reads,
        &writes,
        &[reader == first],
    )
}

/// The header of each loop inside one of two statements.
fn loops_inside(state: &State<'_>, statements: [IrRegionId; 2]) -> Vec<IrBlockId> {
    let regions = &state.form().analysis.regions;
    statements
        .into_iter()
        .flat_map(|region| state.loop_headers(regions[region.index()].blocks.clone()))
        .collect()
}

/// Whether every place of the access is of a root the member creates.
fn within(met: &Met, own: &HashSet<IrRootId>) -> bool {
    match &met.access.place {
        Accessed::Places { roots, .. }
        | Accessed::Unresolved {
            within: Some(roots),
        } => roots.iter().all(|root| own.contains(root)),
        Accessed::Unresolved { within: None } => false,
    }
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
    let (first_points, second_points) = (
        tree.statement(first).to_vec(),
        tree.statement(second).to_vec(),
    );
    let members = [mets(state, &first_points)?, mets(state, &second_points)?];
    // Every access is an instruction's, so a first member with none has no
    // pair to judge; otherwise the pairs are judged before its first one.
    let Some(at) = first_points.first().copied() else {
        return Ok(Verdict::Granted);
    };
    // A binding a statement declares itself outlives it; those its blocks
    // declare do not.
    let own = [first, second].map(|region| iteration_roots(state, &tree.iteration(region)));
    let tags = accumulating(
        state,
        tree.uses(),
        &[
            (first_points.as_slice(), members[0].as_slice(), &own[0]),
            (second_points.as_slice(), members[1].as_slice(), &own[1]),
        ],
        None,
    )?;
    let loops = loops_inside(state, [first, second]);
    let pair = Members::Statements {
        loops: &loops,
        facts,
    };
    let decide = match facts {
        Facts::BeforeFirst => Decide::Surely,
        Facts::AtEach => Decide::Standard,
    };
    Ok(pairs(
        state,
        tree,
        at,
        pair,
        &HashSet::new(),
        (&members[0], &members[1]),
        (&tags, decide),
    )?
    .verdict)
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
        if matches!(
            instruction,
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind { .. })
        ) {
            continue;
        }
        let holds = match &met.access.place {
            Accessed::Places { roots, .. } if roots.iter().all(|root| own.contains(root)) => false,
            Accessed::Places { node, .. } => match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Take { place, .. }) => {
                    of_root(form.analysis.places[place.index()].base)
                }
                _ => state
                    .accessed_type(*node)?
                    .is_none_or(|ty| program.holds_handle(ty)),
            },
            Accessed::Unresolved {
                within: Some(within),
            } => within
                .iter()
                .any(|root| !own.contains(root) && of_root(*root)),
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
                place,
                declares: true,
                ..
            }) => {
                roots.insert(form.analysis.places[place.index()].base);
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind {
                root,
                declares: true,
                ..
            }) => {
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
    Statements {
        loops: &'a [IrBlockId],
        facts: Facts,
    },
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

/// The iteration and program point of each access in a pair.
type AccessPoints = Vec<(u8, Point)>;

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
    reached: AccessPoints,
    /// What each condition posed so far comes to, over the iterations its
    /// two operand groups are of, at the two iterations' accesses.
    answers: Answers,
    /// Whether some condition of the pair being compared was not found to
    /// fail, which its facts would all do were they contradictory.
    met: bool,
    /// Whether the two accesses at each `reached` asked of are ever both
    /// made, and the ceiling the facts that would say not exceed.
    together: HashMap<AccessPoints, (bool, Option<Ceiling>)>,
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
    /// For two adjacent statements before either is judged alone: by the one
    /// derivation over the facts before the first that are connected to the
    /// condition, which says only whether it holds. A pair it does not refute
    /// is left to the judgment of the members alone.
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
    let mut pairing = Pairing::new(state, at, members, own, decide);
    for (position, one) in first.iter().enumerate() {
        for other in others(members, second, position) {
            if !one.access.kind.writes() && !other.access.kind.writes() {
                continue;
            }
            // Of two statements judged before either is sourced, only the
            // accesses in the block the first begins in are both surely
            // made. A branch condition may separate any other two, even at
            // identical places.
            if matches!(decide, Decide::Surely)
                && (one.point.block != at.block || other.point.block != at.block)
            {
                continue;
            }
            if accumulate_one_cell(tags, one, other) {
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

/// The accesses of the second member that the first one's access at `position`
/// is paired with: of two iterations in no order, each pair once.
fn others<'m>(members: Members<'_>, second: &'m [Met], position: usize) -> &'m [Met] {
    match members {
        Members::Iterations(counted) if !counted.ordered => &second[position..],
        _ => second,
    }
}

/// Whether two accesses are a pair of accumulating accesses of one cell, if
/// they are not disjoint [PAR-4].
fn accumulate_one_cell(tags: &Tags, one: &Met, other: &Met) -> bool {
    match (
        tags.get(&(one.point, one.index)),
        tags.get(&(other.point, other.index)),
    ) {
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

fn site(tree: &Tree<'_>, met: &Met) -> AccessSite {
    AccessSite {
        node: tree.origin(met.point),
        kind: met.access.kind,
    }
}

impl<'s, 'f, 'a> Pairing<'s, 'f, 'a> {
    fn new(
        state: &'s mut State<'f>,
        at: Point,
        members: Members<'a>,
        own: &'a HashSet<IrRootId>,
        decide: Decide<'a>,
    ) -> Self {
        Self {
            state,
            at,
            members,
            own,
            decide,
            seen: Seen::new(),
            reached: Vec::new(),
            answers: Answers::default(),
            met: false,
            together: HashMap::new(),
            ceiling: None,
        }
    }

    /// How two accesses stand: `None` where they are disjoint, or where the
    /// two members cannot make both [PAR-1, DER-1].
    fn disposition(&mut self, one: &Met, other: &Met) -> Result<Option<Disposition>, StateFailure> {
        self.reached = match self.members {
            Members::Iterations(_) => vec![(1, one.point), (2, other.point)],
            Members::Statements {
                facts: Facts::AtEach,
                ..
            } => vec![(0, one.point), (0, other.point)],
            Members::Statements {
                facts: Facts::BeforeFirst,
                ..
            } => Vec::new(),
        };
        self.of_places(one, other)
    }

    /// Whether both accesses can occur, asked once per pair of points
    /// when no position has already tested the facts together.
    fn together(&mut self) -> Result<(bool, Option<Ceiling>), StateFailure> {
        let counted = match self.members {
            Members::Iterations(counted) => Some(counted),
            Members::Statements { .. } => None,
        };
        if let Some(together) = self.together.get(&self.reached) {
            return Ok(*together);
        }
        let steps = match self.decide {
            Decide::WithSteps(steps) => Some(steps),
            Decide::Standard => Some(&[][..]),
            Decide::Basis => None,
            Decide::Surely => return Ok((true, None)),
        };
        let (never, ceiling) =
            derive::never_together(self.state, self.at, counted, &self.reached, steps)?;
        let together = (!never, ceiling);
        self.together.insert(self.reached.clone(), together);
        Ok(together)
    }

    /// How the places of two accesses stand: `None` where they are disjoint.
    fn of_places(&mut self, one: &Met, other: &Met) -> Result<Option<Disposition>, StateFailure> {
        let (left, right) = match (&one.access.place, &other.access.place) {
            (Accessed::Places { node: left, .. }, Accessed::Places { node: right, .. }) => {
                (*left, *right)
            }
            (left, right) => {
                let within = |place: &Accessed| match place {
                    Accessed::Places { roots, .. } => Some(roots.clone()),
                    Accessed::Unresolved { within } => within.clone(),
                };
                let shared = match (within(left), within(right)) {
                    (Some(left), Some(right)) => Some(
                        left.into_iter()
                            .filter(|root| right.contains(root))
                            .collect::<Vec<_>>(),
                    ),
                    (Some(roots), None) | (None, Some(roots)) => Some(roots),
                    (None, None) => None,
                };
                let apart =
                    shared.is_some_and(|roots| roots.iter().all(|root| self.own.contains(root)));
                return Ok((!apart).then_some(Disposition::Open));
            }
        };
        let places = self.state.places_mut();
        let (Some(left), Some(right)) = (stored(places, left), stored(places, right)) else {
            return Ok(None);
        };
        let one_argument = one.point == other.point
            && one.access.argument == other.access.argument
            && one.access.kind == other.access.kind;
        let either_order = one_argument && matches!(self.members, Members::Iterations(_));
        let points = [one.point, other.point];
        let pages = [
            self.pages(left, right, one.access.through)?,
            self.pages(right, left, other.access.through)?,
        ];
        self.compared((left, right), points, pages, either_order)
    }

    /// Whether the storage `map` names at its point in one iteration may be, or
    /// hold or lie in, what the other names at its own.
    fn sides_meet(
        &mut self,
        (at, map): (Point, &Side),
        (other, node, pages): (Point, PlaceId, Pages),
    ) -> Result<bool, StateFailure> {
        self.reached = vec![(1, at), (2, other)];
        Ok(self
            .compared(
                (map.node, node),
                [at, other],
                [map.pages.clone(), pages],
                false,
            )?
            .is_some())
    }

    /// The reads `reads` of one member that are not shown apart from one of the
    /// writes `writes` of the other, each with the first such write; `orders`
    /// says whether the member that reads is the first, in each order asked of.
    fn conflicts(
        &mut self,
        tree: &Tree<'_>,
        reads: &[Early],
        writes: &[&Met],
        orders: &[bool],
    ) -> Result<Vec<AddedConflict>, StateFailure> {
        let mut found = Vec::new();
        for early in reads {
            for met in writes {
                let mut meets = early.words.is_none();
                for word in early.words.iter().flatten() {
                    for reads_first in orders {
                        meets = meets || self.word_met((early.at, word), met, *reads_first)?;
                    }
                }
                if meets {
                    found.push(AddedConflict {
                        read: early.read.clone(),
                        write: Some(tree.origin(met.point)),
                    });
                    break;
                }
            }
        }
        Ok(found)
    }

    /// Whether `word`, read at `at`, may be written by `met`, an access of the
    /// other member.
    fn word_met(
        &mut self,
        (at, word): (Point, &Word),
        met: &Met,
        reads_first: bool,
    ) -> Result<bool, StateFailure> {
        let named = word.side.node;
        let Accessed::Places { node, .. } = &met.access.place else {
            let roots = self.state.places().roots(named);
            return Ok(roots
                .iter()
                .any(|root| !self.own.contains(root) && met.access.place.may_reach(*root)));
        };
        let Some(node) = stored(self.state.places_mut(), *node) else {
            return Ok(false);
        };
        if word.pointer && self.state.behind(node, named) {
            return Ok(false);
        }
        let pages = self.pages(node, named, met.access.through)?;
        let (one, other) = match self.members {
            Members::Iterations(_) => (1, 2),
            Members::Statements { .. } => (0, 0),
        };
        let read = (named, at, word.side.pages.clone());
        let written = (node, met.point, pages);
        let [left, right] = if reads_first {
            [read, written]
        } else {
            [written, read]
        };
        self.reached = vec![(one, left.1), (other, right.1)];
        Ok(self
            .compared(
                (left.0, right.0),
                [left.1, right.1],
                [left.2, right.2],
                false,
            )?
            .is_some())
    }

    /// How two places stand, each named at its point by an instruction whose
    /// pages were formed as `pages` says: `None` where they are disjoint.
    fn compared(
        &mut self,
        (left, right): (PlaceId, PlaceId),
        points: [Point; 2],
        pages: [Pages; 2],
        either_order: bool,
    ) -> Result<Option<Disposition>, StateFailure> {
        self.met = false;
        self.ceiling = None;
        let walked = &mut Walked {
            pairing: self,
            points,
            pages,
            either_order,
        };
        let stands = place_graph::stands(walked, left, right)?;
        if !stands.overlap {
            return Ok(None);
        }
        if !self.met {
            match self.together()? {
                (false, _) => return Ok(None),
                (true, Some(ceiling)) => return Ok(Some(Disposition::OverCeiling(ceiling))),
                (true, None) => {}
            }
        }
        Ok(if stands.surely {
            Some(Disposition::Refuted)
        } else if let (true, Some(ceiling)) = (stands.over, self.ceiling) {
            Some(Disposition::OverCeiling(ceiling))
        } else {
            Some(Disposition::Open)
        })
    }

    /// What the pages of the access of `node` through `through` were formed
    /// under, where a window part of `other` may lie beside one.
    fn pages(
        &mut self,
        node: PlaceId,
        other: PlaceId,
        through: Through,
    ) -> Result<Pages, StateFailure> {
        let places = self.state.places();
        let meets = |node, step: fn(&Step) -> bool| {
            places
                .along(node)
                .into_iter()
                .any(|node| places.last(node).is_some_and(|(_, last)| step(&last)))
        };
        if meets(node, |step| matches!(step, Step::Page(_)))
            && meets(other, |step| matches!(step, Step::Part { .. }))
        {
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
                varying.extend(
                    left.into_iter()
                        .chain(right)
                        .filter(|value| state.varies(counted, *value, seen)),
                );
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
    fn answer(
        &mut self,
        condition: Condition,
        left_first: bool,
        either_order: bool,
    ) -> Result<Answer, StateFailure> {
        if matches!(self.members, Members::Statements { .. }) {
            return self.decided(condition, (0, 0));
        }
        let (first, second) = if left_first {
            ((1, 2), (2, 1))
        } else {
            ((2, 1), (1, 2))
        };
        let answer = self.decided(condition.clone(), first)?;
        if either_order
            && answer != Answer::Fails
            && self.decided(condition, second)? == Answer::Fails
        {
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
            Members::Statements { .. } => None,
        };
        let (answer, ceiling) = answers.get((condition, copies), reached, |(posed, reached)| {
            Ok(match *decide {
                Decide::Standard => Some(derive::meeting(state, *at, counted, reached, posed)?.0),
                Decide::Surely => {
                    derive::surely_meeting(state, *at, posed)?.then_some(Outcome::Refuted)
                }
                Decide::WithSteps(steps) => {
                    Some(derive::meeting_with(state, *at, counted, reached, steps, posed)?.0)
                }
                Decide::Basis => derive::meeting_basis(state, *at, counted, reached, posed)?
                    .then_some(Outcome::Proved),
            })
        })?;
        self.exceeded(ceiling);
        self.met |= answer != Answer::Fails;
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
    fn at(
        &mut self,
        (left, one): (PlaceId, Step),
        (right, other): (PlaceId, Step),
    ) -> Result<Position, StateFailure> {
        let state = &mut *self.pairing.state;
        let above = [left, right].map(|node| state.places().last(node).map(|(above, _)| above));
        let one = state.part_at(one, above, self.points[0])?;
        let other = state.part_at(other, [above[1], above[0]], self.points[1])?;
        self.steps([one, other], [Some(left), Some(right)])
    }
}

impl Walked<'_, '_, '_, '_> {
    /// How two steps at one position stand, each the last of its node.
    fn steps(
        &mut self,
        steps: [Step; 2],
        nodes: [Option<PlaceId>; 2],
    ) -> Result<Position, StateFailure> {
        let Self {
            pairing,
            pages,
            either_order,
            ..
        } = self;
        let formed =
            [0, 1].map(|side: usize| nodes[side].and_then(|node| pages[side].formed(node)));
        let varying = pairing.varying(steps, formed);
        position(
            steps[0],
            steps[1],
            formed,
            &|value| !varying.contains(&value),
            |condition, left_first| {
                // A problem at one point names a value once, so it does not
                // decide a condition on a value that is another in each
                // statement.
                if matches!(pairing.members, Members::Statements { .. })
                    && condition
                        .operands()
                        .iter()
                        .any(|value| varying.contains(value))
                {
                    return Ok(Answer::Open);
                }
                pairing.answer(condition, left_first, *either_order)
            },
        )
    }
}

/// The write `met` is.
fn written(tree: &Tree<'_>, met: &Met) -> SharedWrite {
    SharedWrite {
        node: tree.origin(met.point),
        argument: met.access.argument.map(|argument| argument as usize),
    }
}

/// Every write of `member` that accumulates a cell it does not create.
fn accumulating_writes(
    tree: &Tree<'_>,
    member: &[Met],
    own: &HashSet<IrRootId>,
    tags: &Tags,
) -> Vec<SharedWrite> {
    let mut writes = Vec::new();
    for met in member {
        if met.access.kind.writes()
            && !within(met, own)
            && tags.contains_key(&(met.point, met.index))
        {
            let write = written(tree, met);
            if !writes.contains(&write) {
                writes.push(write);
            }
        }
    }
    writes
}

/// The cells `member` accumulates, by the first write of each [PAR-4]; a
/// root the member creates, one of `own`, is its own storage and no cell.
fn cells(tree: &Tree<'_>, member: &[Met], own: &HashSet<IrRootId>, tags: &Tags) -> Vec<Cell> {
    let mut cells: Vec<Cell> = Vec::new();
    for met in member {
        if !met.access.kind.writes() || within(met, own) {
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
