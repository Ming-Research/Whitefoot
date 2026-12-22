//! The pair judgment of the overlap permission: every ordered pair of
//! adjacent statements [PAR-1] and every counted loop's two iterations
//! [PAR-2] of one function, and the obligation of a loop's separation
//! certificate [PAR-3].
//!
//! Each pair of accesses of the two members of which one writes takes one
//! disposition. Two places of different roots, or of a root one iteration
//! creates, are disjoint. The one comparison of paths separates two places,
//! leaves them possibly overlapping, or meets them under conditions on their
//! values; where it meets them with no condition they are refuted, and
//! otherwise the one derivation decides the conditions [DER-1]: contradictory
//! with the facts, the places are disjoint; derived, they meet, which refutes
//! the pair where the comparison's meeting shares storage; neither, or over
//! a ceiling, the pair is open. Two iterations' values are named once per
//! iteration, so a value of the loop is never the same in both. Nor is a
//! value of a loop inside one of two adjacent statements that both name: that
//! statement's accesses are every iteration's, and the other statement reads
//! the last one's.

use std::collections::{HashMap, HashSet};

use super::super::derive::{self, Outcome};
use super::super::state::compare::{SidedOverlap, compare_sides};
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::values::{Step, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::super::state::accesses::{Access, Accessed};
use super::super::state::facts::Fact;
use super::accumulate::{Met, Summaries, Tags, accumulating};
use super::apart::Loop;
use super::members::Tree;
use super::{
    AccessSite, Body, Cell, Disposition, LoopPermission, Overlapping, PairPermission, Permissions, Program, Verdict,
};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrRegionId, IrRootId};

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
    for (region, id) in tree.counted_loops() {
        let Some(node) = tree.node(region) else {
            return Err(StateFailure(format!("the counted loop of region {} has no node", region.0)));
        };
        // A loop no backedge returns to is judged in a state of its own that
        // frees its binder, so each iteration's binder is its own [PAR-2].
        let mut freed = None;
        let counted = match state.counted_loop(region)? {
            Iterations::Unreached => continue,
            Iterations::Counted(counted) => counted,
            Iterations::Once => {
                let mut free = State::new(form, body.function.id, program.callees, program.types)?;
                free.free_binder(region)?;
                let Iterations::Counted(counted) = free.counted_loop(region)? else {
                    return Err(StateFailure(format!(
                        "the counted loop of region {} has no two iterations with its binder freed",
                        region.0
                    )));
                };
                freed = Some(free);
                counted
            }
        };
        let was_freed = freed.is_some();
        let state = freed.as_mut().unwrap_or(&mut state);
        let points = tree.iteration(region);
        let member = mets(state, &points)?;
        let own = iteration_roots(state, &points);
        let tags = accumulating(state, program.constants, &[(points.as_slice(), member.as_slice())], Some(&mut *summaries))?;
        let verdict = match tree.exclusion(program, &body.function, &points, tree.body(region), Some(id)) {
            Some(exclusion) => Verdict::Excluded(exclusion),
            None => pairs(state, &tree, counted.entry, Members::Iterations(&counted), &own, (&member, &member), (&tags, Decide::Standard))?.verdict,
        };
        let cells = cells(&tree, &member, &own, &tags);
        let apart = super::apart::judge(
            program,
            body,
            &tree,
            state,
            Loop {
                id,
                region,
                counted: &counted,
                freed: was_freed,
            },
            (&points, &member, &own),
        )?;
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
    // Every access is an instruction's, so a first member with none has no
    // pair to judge; otherwise the pairs are judged before its first one.
    let Some(at) = first_points.first().copied() else {
        return Ok(Verdict::Granted);
    };
    let members = [mets(state, &first_points)?, mets(state, &second_points)?];
    let tags = accumulating(
        state,
        program.constants,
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

/// How a pair's conditions are decided where the comparison of paths leaves
/// them to the derivation.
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
    let mut seen = Seen::new();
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
            let Some(disposition) = disposition(state, at, members, own, (&one.access, &other.access), &mut seen, decide)?
            else {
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

/// How two accesses stand: `None` where they are disjoint.
fn disposition(
    state: &mut State<'_>,
    at: Point,
    members: Members<'_>,
    own: &HashSet<IrRootId>,
    (one, other): (&Access, &Access),
    seen: &mut Seen,
    decide: Decide<'_>,
) -> Result<Option<Disposition>, StateFailure> {
    let (left, right) = match (&one.place, &other.place) {
        (Accessed::Path { root, path }, Accessed::Path { root: other_root, path: other_path }) => {
            if root != other_root || own.contains(root) {
                return Ok(None);
            }
            (path, other_path)
        }
        (left, right) => {
            let within = |place: &Accessed| match place {
                Accessed::Path { root, .. } => Some(vec![*root]),
                Accessed::Unresolved { within } => within.clone(),
            };
            let shared = match (within(left), within(right)) {
                (Some(left), Some(right)) => Some(left.into_iter().filter(|root| right.contains(root)).collect::<Vec<_>>()),
                (Some(roots), None) | (None, Some(roots)) => Some(roots),
                (None, None) => None,
            };
            let apart = shared.is_some_and(|roots| roots.iter().all(|root| own.contains(root)));
            return Ok((!apart).then_some(Disposition::Open));
        }
    };
    let named = |path: &[Step]| path.iter().flat_map(|step| step.values()).collect::<Vec<_>>();
    let (left_values, right_values) = (named(left), named(right));
    let mut varying = HashSet::new();
    let counted = match members {
        Members::Iterations(counted) => {
            let seen = seen.entry(None).or_default();
            varying.extend(
                left_values
                    .into_iter()
                    .chain(right_values)
                    .filter(|value| state.varies(counted, *value, seen)),
            );
            Some(counted)
        }
        Members::Statements(loops) => {
            for header in loops {
                let seen = seen.entry(Some(*header)).or_default();
                let mut of_loop = |values: &[ValueId]| {
                    values
                        .iter()
                        .copied()
                        .filter(|value| state.varies_in_loop(*header, *value, seen))
                        .collect::<Vec<_>>()
                };
                let (one, other) = (of_loop(&left_values), of_loop(&right_values));
                if !one.is_empty() && !other.is_empty() {
                    varying.extend(one.into_iter().chain(other));
                }
            }
            None
        }
    };
    let overlap = compare_sides(left, right, &|value| !varying.contains(&value));
    let (mut conditions, mut certain) = match overlap {
        SidedOverlap::Disjoint => return Ok(None),
        SidedOverlap::Possible => return Ok(Some(Disposition::Open)),
        SidedOverlap::Meet { conditions, certain } => (conditions, certain),
    };
    if counted.is_none() {
        // A problem at one point names a value once, so it does not decide a
        // condition on a value that is another in each statement.
        let posed = conditions.len();
        conditions.retain(|sided| !sided.condition.operands().iter().any(|value| varying.contains(value)));
        certain &= conditions.len() == posed;
    }
    let met = if certain { Disposition::Refuted } else { Disposition::Open };
    if conditions.is_empty() {
        return Ok(Some(met));
    }
    let sided = conditions
        .into_iter()
        .map(|sided| {
            let copies = match (counted, sided.read_first) {
                (None, _) => (0, 0),
                (Some(_), true) => (1, 2),
                (Some(_), false) => (2, 1),
            };
            (sided.condition, copies)
        })
        .collect::<Vec<_>>();
    #[cfg(test)]
    {
        use crate::semantic::places::counts;
        if sided.len() > 1 {
            counts::add("k meeting of several positions", 1);
            let mut alone = false;
            for one in &sided {
                let one = std::slice::from_ref(one);
                alone |= match decide {
                    Decide::Standard => matches!(derive::meeting(state, at, counted, one)?.0, Outcome::Proved),
                    Decide::WithSteps(steps) => matches!(derive::meeting_with(state, at, counted, steps, one)?.0, Outcome::Proved),
                    Decide::Basis => derive::meeting_basis(state, at, counted, one)?,
                };
            }
            if alone {
                counts::add("k several positions, one alone proves", 1);
            } else {
                let joint = match decide {
                    Decide::Standard => matches!(derive::meeting(state, at, counted, &sided)?.0, Outcome::Proved),
                    Decide::WithSteps(steps) => matches!(derive::meeting_with(state, at, counted, steps, &sided)?.0, Outcome::Proved),
                    Decide::Basis => derive::meeting_basis(state, at, counted, &sided)?,
                };
                if joint {
                    counts::add("k several positions, only together", 1);
                    eprintln!("ONLY TOGETHER in function {:?} at {at:?}: {sided:?}", state.form().name);
                    if counts::per_position() {
                        return Ok(Some(Disposition::Open));
                    }
                }
            }
        }
    }
    let (outcome, _) = match decide {
        Decide::Standard => derive::meeting(state, at, counted, &sided)?,
        Decide::WithSteps(steps) => derive::meeting_with(state, at, counted, steps, &sided)?,
        Decide::Basis => {
            return Ok(if derive::meeting_basis(state, at, counted, &sided)? {
                None
            } else {
                Some(Disposition::Open)
            });
        }
    };
    Ok(match outcome {
        Outcome::Proved => None,
        Outcome::Refuted => Some(met),
        Outcome::Open { .. } => Some(Disposition::Open),
        Outcome::OverCeiling(_) => Some(Disposition::OverCeiling),
    })
}

/// The cells `member` accumulates, by the first write of each [PAR-4]; a
/// root the member creates, one of `own`, is its own storage and no cell.
fn cells(tree: &Tree<'_>, member: &[Met], own: &HashSet<IrRootId>, tags: &Tags) -> Vec<Cell> {
    let mut cells: Vec<Cell> = Vec::new();
    for met in member {
        if !met.access.kind.writes() || matches!(&met.access.place, Accessed::Path { root, .. } if own.contains(root)) {
            continue;
        }
        let Some(accumulation) = tags.get(&(met.point, met.index)) else {
            continue;
        };
        let cell = Cell {
            node: tree.origin(met.point),
            accumulation: *accumulation,
        };
        if !cells.contains(&cell) {
            cells.push(cell);
        }
    }
    cells
}
