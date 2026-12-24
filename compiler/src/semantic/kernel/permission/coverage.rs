//! Whether the new checker's access list holds what the active checker's
//! footprints hold, statement by statement, for the compiler's tests.
//!
//! The overlap permission is sound only where every place an instruction
//! touches is in the list (`state::accesses`), and a comparison of verdicts
//! shows a missing one only where it turns a verdict around. This one asks
//! every read and write the active checker's collectors give a statement to
//! be covered by an access of the same innermost statement, a write only by
//! a write. Roots and fields compare as written; a subscript, page, range,
//! window part or unknown step may be any other, and a path covers a path
//! above or below it. An access the state does not resolve covers the roots
//! it may reach. What an atomic target selects by a key or a key set is
//! storage of its own in the list and an element, or the set's entries, below
//! the target's binding in the active checker's paths, so there the first step
//! of such a path that selects elements names the storage itself.
//!
//! A reference variable of several places is the one form compared by its
//! variable and not by each place. The active checker gives every statement
//! all the places the variable names anywhere in the function, and the state
//! those it names there, which may be fewer [REF-1]. One covered place
//! therefore answers for the others, which are counted. The key sets such a
//! variable depends on [SHARE-2] are gathered alike: one covered set answers
//! for the others, and a place the variable does not name there for the sets
//! that would have selected it. That the state keeps
//! every place a join leaves is held by the tests of joined references in
//! `tests/kernel_state.rs` and `tests/kernel_permission.rs`.

use std::collections::{HashMap, HashSet};

use super::super::state::accesses::{Access, Accessed};
use super::super::state::values::Step;
use super::super::state::{Point, State, StateFailure};
use super::{Body, Program};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrRootId, IrRootKey};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::permission::own_footprints::{Held, OwnAccess, OwnFootprint};
use crate::semantic::place_graph::{PlaceGraph, PlaceId};
use crate::semantic::places::PlaceStep;

/// What a function's access list covers of the active checker's footprints.
#[derive(Debug, Default)]
pub(crate) struct Coverage {
    /// How many of the active checker's accesses it covers.
    pub(crate) covered: usize,
    /// How many it does not, of a variable of several places or a key set of
    /// one, where the variable names another of them there.
    pub(crate) other_places: usize,
    /// How many statements are not compared because the active checker does
    /// not resolve one of their accesses.
    pub(crate) unresolved: usize,
    /// How many are not because no reached instruction belongs to them.
    pub(crate) unreached: usize,
    pub(crate) missing: Vec<Missing>,
}

/// One access of the active checker the access list does not cover.
#[derive(Debug)]
pub(crate) struct Missing {
    pub(crate) statement: NodePath,
    pub(crate) access: String,
}

/// How `body`'s access list covers `footprints`, those of its statements.
/// A statement no reached instruction belongs to, or whose accesses the
/// active checker does not resolve, is only counted.
pub(crate) fn coverage(
    program: &Program<'_>,
    body: &Body,
    footprints: &[OwnFootprint],
) -> Result<Coverage, StateFailure> {
    let form = &body.form;
    let mut state = State::new(form, body.function.id, program.callees, program.types)?;
    let owners = footprints
        .iter()
        .enumerate()
        .flat_map(|(index, footprint)| footprint.nodes.iter().map(move |node| (node, index)))
        .collect::<HashMap<_, _>>();
    let mut accesses = vec![Vec::new(); footprints.len()];
    let mut reached = HashSet::new();
    for (block, content) in form.blocks.iter().enumerate() {
        let Some(block) = u32::try_from(block).ok().map(IrBlockId) else {
            continue;
        };
        if !state.reachable(block) {
            continue;
        }
        for (index, origin) in content.origins.iter().enumerate() {
            let mut region = Some(origin.statement);
            while let Some(current) = region {
                let current = &form.analysis.regions[current.index()];
                let owner = current
                    .node
                    .and_then(|node| form.analysis.nodes.get(node.index()))
                    .and_then(|node| owners.get(node));
                if let Some(owner) = owner {
                    reached.insert(*owner);
                    accesses[*owner].extend(state.every_access(Point { block, index })?);
                    break;
                }
                region = current.parent;
            }
        }
    }
    let mut coverage = Coverage::default();
    let keyed = keyed_roots(form);
    for (index, footprint) in footprints.iter().enumerate() {
        if !reached.contains(&index) {
            coverage.unreached += 1;
            continue;
        }
        let Some(owned) = &footprint.accesses else {
            coverage.unresolved += 1;
            continue;
        };
        let covered = owned
            .iter()
            .map(|own| accesses[index].iter().any(|access| covers(&state, &keyed, access, own)))
            .collect::<Vec<_>>();
        for (own, by_itself) in owned.iter().zip(&covered) {
            let another = || {
                own.through.is_some()
                    && owned.iter().zip(&covered).any(|(other, covered)| {
                        *covered && other.written == own.written && other.through == own.through
                    })
            };
            let another_set = || {
                own.key_set_of.is_some_and(|variable| {
                    owned.iter().zip(&covered).any(|(other, covered)| {
                        (*covered && other.key_set_of == Some(variable))
                            || (!covered && other.through.as_ref().is_some_and(|(through, _)| *through == variable))
                    })
                })
            };
            if *by_itself {
                coverage.covered += 1;
            } else if another() || another_set() {
                coverage.other_places += 1;
            } else {
                coverage.missing.push(Missing {
                    statement: footprint.nodes[0].clone(),
                    access: format!(
                        "{} {:?} {:?} {:?}",
                        if own.written { "write" } else { "read" },
                        own.held,
                        own.roots,
                        own.path
                    ),
                });
            }
        }
    }
    Ok(coverage)
}

/// The roots an atomic statement holds by a key: an entry of a shared map, or
/// the entries of a key set.
fn keyed_roots(form: &IrFunction) -> HashSet<IrRootId> {
    form.blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, key: Some(_), .. }) => Some(*root),
            _ => None,
        })
        .collect()
}

fn covers(state: &State<'_>, keyed: &HashSet<IrRootId>, access: &Access, own: &OwnAccess) -> bool {
    if own.written && !access.kind.writes() {
        return false;
    }
    let form = state.form();
    match &access.place {
        Accessed::Unresolved { within } => within
            .as_ref()
            .is_none_or(|roots| roots.iter().any(|root| names(form, *root, own))),
        Accessed::Places { node, .. } => !matched(form, state.places(), keyed, *node, own, &mut HashMap::new()).is_empty(),
    }
}

/// How far a path of the access list follows the active checker's.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Follows {
    /// Its steps so far are that many first steps of the other.
    Steps(usize),
    /// Whatever steps follow, one path may lie above the other.
    Whole,
}

/// How far each path of `node` that meets `own`'s follows it; none where
/// every one of them is apart from it.
fn matched(
    form: &IrFunction,
    places: &PlaceGraph<IrRootId, Step>,
    keyed: &HashSet<IrRootId>,
    node: PlaceId,
    own: &OwnAccess,
    known: &mut HashMap<PlaceId, HashSet<Follows>>,
) -> HashSet<Follows> {
    if let Some(known) = known.get(&node) {
        return known.clone();
    }
    let mut found = HashSet::new();
    for one in places.arms(node) {
        let Some((parent, step)) = places.last(one) else {
            for root in places.roots(one).into_iter().filter(|root| names(form, *root, own)) {
                found.insert(Follows::Steps(0));
                if keyed.contains(&root) && matches!(own.path.first(), Some(PlaceStep::Index(_) | PlaceStep::Entries(_))) {
                    found.insert(Follows::Steps(1));
                }
            }
            continue;
        };
        for above in matched(form, places, keyed, parent, own, known) {
            let Follows::Steps(steps) = above else {
                found.insert(above);
                continue;
            };
            match own.path.get(steps).map(|own| meets(*own, step)) {
                None | Some(Met::Below) => {
                    found.insert(Follows::Whole);
                }
                Some(Met::Same) => {
                    found.insert(Follows::Steps(steps + 1));
                }
                Some(Met::Apart) => {}
            }
        }
    }
    known.insert(node, found.clone());
    found
}

/// Whether the access's root is one the active checker's access names.
fn names(form: &IrFunction, root: IrRootId, own: &OwnAccess) -> bool {
    let Some(root) = form.analysis.roots.get(root.index()) else {
        return false;
    };
    match root.key {
        IrRootKey::Storage(root) => own.held != Held::Holder && own.roots.contains(&root),
        IrRootKey::Holder(binding) => {
            own.held != Held::Storage && own.roots.contains(&CheckedPlaceRoot::Binding(binding))
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Met {
    /// The two steps may select one storage.
    Same,
    /// One of them is of unknown steps, so the rest may be anything.
    Below,
    Apart,
}

/// How a step of the active checker's path compares with one of the new
/// checker's. Each names a subscript's value its own way, so any two steps
/// that select elements may select one.
fn meets(own: PlaceStep, new: Step) -> Met {
    let selects = matches!(
        own,
        PlaceStep::Index(_)
            | PlaceStep::Entries(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_)
    );
    let same = match (own, new) {
        (PlaceStep::Descendant(_), _) | (_, Step::Tail(_)) => return Met::Below,
        (PlaceStep::Field(own), Step::Field(new)) => own == new,
        (
            PlaceStep::Payload { variant, field },
            Step::Payload {
                variant: new_variant,
                field: new_field,
            },
        ) => variant == new_variant && field == new_field,
        (PlaceStep::Measure(own), Step::Measure(new)) => own == new,
        (PlaceStep::Deref, Step::Deref) => true,
        (
            _,
            Step::Index(_)
            | Step::Key(_)
            | Step::Entries(_)
            | Step::Page(_)
            | Step::Range { .. }
            | Step::All
            | Step::Part { .. },
        ) => selects,
        _ => false,
    };
    if same { Met::Same } else { Met::Apart }
}
