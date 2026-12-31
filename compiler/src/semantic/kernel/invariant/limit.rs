//! [INV-2] the set of invariants a type carries, and the limit on it: each
//! declared invariant lies on at most [`FACTOR`] nonempty paths for each
//! distinct step on a way from the type to the one that declares it.
//!
//! The paths can double at each level of a program's types, so the limit is
//! decided before the set is listed. The types a root reaches are numbered
//! once ([`Graph`]). A search backward from the declarations ([`Graph::search`])
//! then says of each step whether an invariant can still be reached through
//! it with no type of the path so far met again and no more than the
//! subscripts left. A step that reaches none is dropped, so each path kept is
//! the start of a carried one, and as no two paths of one length are the same,
//! the paths kept count toward the limit before they are complete. The
//! procedure is `proof/Whitefoot/CarriedLimit.lean`'s, whose theorems state
//! that it decides the rule, lists INV-2's set in its order and stays within a
//! polynomial of the graph's size.

use std::collections::HashMap;
use std::sync::{Arc, Mutex, PoisonError};

use super::super::relation::{Linear, Shared, Step};
use super::super::sources::contracts::ContractTable;
use super::super::state::Types;
use super::{BOUND_VARIABLES, Carried, OwnedStep, bound, own_bound_variables, owned_parts};
use crate::semantic::model::{CheckedType, NominalId};

/// The nonempty paths a declared invariant may lie on for each distinct
/// step on a way to its declaring type [INV-2].
pub(crate) const FACTOR: usize = 16;

/// The invariants one type carries [INV-2].
#[derive(Clone, Debug)]
pub(crate) enum CarriedSet {
    /// Ordered by path, a shorter path first and paths of one length in the
    /// declaration order of their steps, and within one path in the
    /// declaring type's order.
    Within(Vec<Carried>),
    /// The type carries some declared invariant on more paths than the limit
    /// allows.
    Over(Box<Excess>),
}

/// What a refusal of a type names [INV-2]: the first item of its carried set,
/// in the set's order, that has a nonempty path and whose invariant is over
/// its allowance, with that allowance's grounds.
#[derive(Clone, Debug)]
pub(crate) struct Excess {
    pub(crate) item: Carried,
    /// The distinct steps on a way to the item's declaring type.
    pub(crate) ways: usize,
}

impl Excess {
    /// The most nonempty paths the invariant may lie on.
    pub(crate) const fn allowance(&self) -> usize {
        FACTOR.saturating_mul(self.ways)
    }
}

/// The carried sets of one unit's types, each formed where it is first asked
/// for. A set depends only on the type, the program's types and their declared
/// invariants, so neither the order of the questions nor who asks shows in it.
#[derive(Debug, Default)]
pub(crate) struct CarriedSets(Mutex<HashMap<Owner, Arc<CarriedSet>>>);

/// A copy of a contract table may be given other invariants, so it starts
/// with no set formed.
impl Clone for CarriedSets {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl CarriedSets {
    /// Forgets every set, as a declared invariant is added.
    pub(crate) fn clear(&mut self) {
        self.0
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }

    /// The set of `owner`, whose types' declared invariants `table` holds.
    pub(crate) fn of(
        &self,
        owner: Owner,
        types: Types<'_>,
        table: &ContractTable,
    ) -> Arc<CarriedSet> {
        let kept = |set: &CarriedSets| {
            set.0
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .get(&owner)
                .cloned()
        };
        if let Some(set) = kept(self) {
            return set;
        }
        let set = Arc::new(form(owner, types, table));
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(owner, Arc::clone(&set));
        set
    }
}

/// What carries invariants: a type, or a run of elements of the type named,
/// which has no type of its own and whose subscript selects one of them. A run
/// is what a `&[T]` or a `&Run<T>` names [INV-2] and one segment of a
/// `Segments` [TYPE-12].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Owner {
    Value(CheckedType),
    Run(CheckedType),
}

impl From<CheckedType> for Owner {
    fn from(ty: CheckedType) -> Self {
        Self::Value(ty)
    }
}

impl Owner {
    const fn nominal(self) -> Option<NominalId> {
        match self {
            Self::Value(CheckedType::Nominal(nominal)) => Some(nominal),
            Self::Value(_) | Self::Run(_) => None,
        }
    }
}

/// One owned-part step of a type, as a path of the graph takes it.
struct Edge {
    step: OwnedStep,
    to: usize,
}

impl Edge {
    /// The subscripts the step adds to a path.
    const fn subscripts(&self) -> usize {
        match self.step {
            OwnedStep::Subscript => 1,
            OwnedStep::Field(_) | OwnedStep::Payload { .. } => 0,
        }
    }
}

/// A declared invariant: the node of its type and its ordinal among the
/// type's invariants.
type Declared = (usize, usize);

/// The types a root reaches, the root first, with their owned-part steps and
/// the bound variables of each of their declared invariants, both in
/// declaration order; an invariant inactive at the type [REL-3] has none and is
/// carried nowhere, and keeps its ordinal. Two steps of one type to one type stay two steps.
struct Graph {
    owners: Vec<Owner>,
    edges: Vec<Vec<Edge>>,
    declared: Vec<Vec<Option<usize>>>,
    /// For each node, the nodes with a step to it, each once for each step,
    /// and the step's subscripts.
    into: Vec<Vec<(usize, usize)>>,
}

/// For each node and each number of subscripts still allowed, the length of a
/// shortest walk to a declared invariant that fits.
struct Distances(Vec<[Option<usize>; BOUND_VARIABLES + 1]>);

impl Distances {
    fn at(&self, node: usize, left: usize) -> Option<usize> {
        self.0.get(node)?.get(left).copied().flatten()
    }

    /// The length of a shortest walk that begins with `edge`'s target, where
    /// `left` subscripts are allowed before the edge.
    fn through(&self, edge: &Edge, left: usize) -> Option<usize> {
        self.at(edge.to, left.checked_sub(edge.subscripts())?)
    }
}

/// A path from the root: the edge it takes at each node, by its place among
/// the node's; the nodes it passes, the root first; and the subscripts it may
/// still take.
#[derive(Clone)]
struct Path {
    places: Vec<usize>,
    nodes: Vec<usize>,
    left: usize,
}

impl Path {
    fn root() -> Self {
        Self {
            places: Vec::new(),
            nodes: vec![0],
            left: BOUND_VARIABLES,
        }
    }

    fn last(&self) -> usize {
        self.nodes.last().copied().unwrap_or_default()
    }

    fn take(&self, place: usize, edge: &Edge) -> Self {
        let mut path = self.clone();
        path.places.push(place);
        path.nodes.push(edge.to);
        path.left = path.left.saturating_sub(edge.subscripts());
        path
    }
}

/// An invariant found at the end of a path.
struct Found {
    path: Path,
    ordinal: usize,
}

impl Graph {
    /// The graph of the types `root` reaches.
    fn of(root: Owner, types: Types<'_>, table: &ContractTable) -> Self {
        let mut graph = Self {
            owners: vec![root],
            edges: Vec::new(),
            declared: Vec::new(),
            into: vec![Vec::new()],
        };
        let mut numbers = HashMap::from([(root, 0)]);
        let mut next = 0;
        while let Some(owner) = graph.owners.get(next).copied() {
            let mut edges = Vec::new();
            for (step, part) in owned_parts(owner, types) {
                let to = *numbers.entry(part).or_insert_with(|| {
                    graph.owners.push(part);
                    graph.into.push(Vec::new());
                    graph.owners.len() - 1
                });
                let edge = Edge { step, to };
                graph.into[to].push((next, edge.subscripts()));
                edges.push(edge);
            }
            graph.edges.push(edges);
            graph.declared.push(
                owner
                    .nominal()
                    .map(|nominal| {
                        table
                            .invariants(nominal)
                            .iter()
                            .map(|own| (!own.inactive).then(|| own_bound_variables(own)))
                            .collect()
                    })
                    .unwrap_or_default(),
            );
            next += 1;
        }
        graph
    }

    /// Every declared invariant but the root's own, which lie on the empty
    /// path alone.
    fn below_root(&self) -> impl Iterator<Item = Declared> + '_ {
        self.declared
            .iter()
            .enumerate()
            .skip(1)
            .flat_map(|(node, declared)| (0..declared.len()).map(move |ordinal| (node, ordinal)))
    }

    /// The distances to the invariants `wanted` names, over walks that pass no
    /// node of `closed`. A shortest walk meets no node twice, so such a walk
    /// extends a path through `closed` to a carried one.
    fn search(&self, wanted: &dyn Fn(Declared) -> bool, closed: &[usize]) -> Distances {
        let mut distances = Distances(vec![[None; BOUND_VARIABLES + 1]; self.owners.len()]);
        let mut open = vec![true; self.owners.len()];
        for node in closed {
            open[*node] = false;
        }
        let mut reached = Vec::new();
        for (node, declared) in self
            .declared
            .iter()
            .enumerate()
            .filter(|(node, _)| open[*node])
        {
            for (left, distance) in distances.0[node].iter_mut().enumerate() {
                if declared.iter().enumerate().any(|(ordinal, own)| {
                    own.is_some_and(|own| own <= left) && wanted((node, ordinal))
                }) {
                    *distance = Some(0);
                    reached.push((node, left));
                }
            }
        }
        let mut length = 0;
        while !reached.is_empty() {
            length += 1;
            let mut further = Vec::new();
            for (node, left) in reached {
                for (from, subscripts) in &self.into[node] {
                    let before = left + subscripts;
                    if open[*from]
                        && before <= BOUND_VARIABLES
                        && distances.0[*from][before].is_none()
                    {
                        distances.0[*from][before] = Some(length);
                        further.push((*from, before));
                    }
                }
            }
            reached = further;
        }
        distances
    }

    /// The items of the carried set whose invariant `wanted` names, in the
    /// set's order; `None` as soon as they are known to be more than `most`.
    fn walk(&self, wanted: &dyn Fn(Declared) -> bool, most: usize) -> Option<Vec<Found>> {
        let mut found: Vec<Found> = Vec::new();
        let mut level = Vec::new();
        if self.search(wanted, &[]).at(0, BOUND_VARIABLES).is_some() {
            level.push(Path::root());
        }
        while !level.is_empty() {
            if found.len().saturating_add(level.len()) > most {
                return None;
            }
            let mut longer = Vec::new();
            for path in level {
                let node = path.last();
                if self.edges[node].is_empty() {
                    self.at_end(wanted, &path, &mut found);
                    continue;
                }
                let distances = self.search(wanted, &path.nodes);
                for (place, edge) in self.edges[node].iter().enumerate() {
                    if distances.through(edge, path.left).is_some() {
                        longer.push(path.take(place, edge));
                    }
                }
                self.at_end(wanted, &path, &mut found);
            }
            level = longer;
        }
        (found.len() <= most).then_some(found)
    }

    /// Adds the invariants the type at the end of `path` declares that
    /// `wanted` names and that fit the subscripts left.
    fn at_end(&self, wanted: &dyn Fn(Declared) -> bool, path: &Path, found: &mut Vec<Found>) {
        let node = path.last();
        for (ordinal, own) in self.declared[node].iter().enumerate() {
            if own.is_some_and(|own| own <= path.left) && wanted((node, ordinal)) {
                found.push(Found {
                    path: path.clone(),
                    ordinal,
                });
            }
        }
    }

    /// The distinct steps on a way from the root to `target` [INV-2]: every
    /// step of every type the root reaches whose part's type reaches it, with
    /// types met again and subscripts not counted.
    fn ways(&self, target: usize) -> usize {
        let mut reaches = vec![false; self.owners.len()];
        let mut pending = vec![target];
        reaches[target] = true;
        while let Some(node) = pending.pop() {
            for (from, _) in &self.into[node] {
                if !reaches[*from] {
                    reaches[*from] = true;
                    pending.push(*from);
                }
            }
        }
        self.edges
            .iter()
            .flatten()
            .filter(|edge| reaches[edge.to])
            .count()
    }

    /// The first item of the carried set whose invariant `wanted` names: at
    /// each type, the first step on a shortest walk to one.
    fn first(&self, wanted: &dyn Fn(Declared) -> bool) -> Option<Found> {
        let distances = self.search(wanted, &[]);
        let mut path = Path::root();
        let mut length = distances.at(0, path.left)?;
        while length > 0 {
            length -= 1;
            let (place, edge) = self.edges[path.last()]
                .iter()
                .enumerate()
                .find(|(_, edge)| distances.through(edge, path.left) == Some(length))?;
            path = path.take(place, edge);
        }
        let mut found = Vec::new();
        self.at_end(wanted, &path, &mut found);
        found.into_iter().next()
    }

    /// `found` as the carried set holds it.
    fn carried(&self, found: &Found, table: &ContractTable) -> Option<Carried> {
        let mut path = Vec::with_capacity(found.path.places.len());
        let mut subscripts = 0;
        for (node, place) in found.path.nodes.iter().zip(&found.path.places) {
            path.push(match self.edges.get(*node)?.get(*place)?.step {
                OwnedStep::Field(field) => Step::Field(field),
                OwnedStep::Payload { variant, field } => Step::Payload { variant, field },
                OwnedStep::Subscript => {
                    subscripts += 1;
                    Step::Index(Shared::new(Linear::term(bound(subscripts - 1))))
                }
            });
        }
        let declaring = self.owners.get(found.path.last())?.nominal()?;
        Some(Carried {
            path,
            declaring,
            ordinal: u32::try_from(found.ordinal).ok()?,
            invariant: table.invariants(declaring).get(found.ordinal)?.clone(),
        })
    }
}

/// The invariants `ty` carries, where the limit allows them.
#[cfg(test)]
pub(crate) fn carried(ty: CheckedType, types: Types<'_>, table: &ContractTable) -> Vec<Carried> {
    match &*table.carried(ty, types) {
        CarriedSet::Within(carried) => carried.clone(),
        CarriedSet::Over(excess) => panic!("the type is over the limit: {excess:?}"),
    }
}

/// The set of invariants `owner` carries, or its refusal where it is over the
/// limit, decided without listing its paths.
fn form(owner: Owner, types: Types<'_>, table: &ContractTable) -> CarriedSet {
    let graph = Graph::of(owner, types, table);
    let mut over: HashMap<Declared, usize> = HashMap::new();
    for declared in graph.below_root() {
        let ways = graph.ways(declared.0);
        let allowance = FACTOR.saturating_mul(ways);
        if graph.walk(&|other| other == declared, allowance).is_none() {
            over.insert(declared, ways);
        }
    }
    if let Some((found, ways)) = graph
        .first(&|declared| over.contains_key(&declared))
        .and_then(|found| {
            Some((
                graph.carried(&found, table)?,
                *over.get(&(found.path.last(), found.ordinal))?,
            ))
        })
    {
        return CarriedSet::Over(Box::new(Excess { item: found, ways }));
    }
    CarriedSet::Within(
        graph
            .walk(&|_| true, usize::MAX)
            .unwrap_or_default()
            .iter()
            .filter_map(|found| graph.carried(found, table))
            .collect(),
    )
}
