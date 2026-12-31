//! The sets of places references name, held once in one graph.
//!
//! [`Places`] is what a reference, an access or a written target names: every
//! place some path to here may have formed [REF-1]. The paths double at each
//! join of a descent, and the graph ([`PlaceGraph`]) holds what they share
//! once, so a judgment of a set walks the graph ([`Places::ends`]) and lists
//! no path. The few readers that need the paths themselves name why
//! ([`Listing`]), and the tests count what each lists.

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard};

use super::compare::{Comparison, Containment, KeptRoot, KeptStep, Meeting, Reached};
use super::{
    CaptureId, CapturedRange, CapturedTerm, CapturedValue, PlaceRoot, PlaceStep, ResolvedPlace,
};
use crate::semantic::model::BindingId;
use crate::semantic::place_graph::{Chain, Fold, OrderedSteps, Pairing, PlaceGraph, PlaceId, Side};

/// Why a reader lists the paths of a set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Listing {
    /// A loop header describes a rebound holder [REF-1]: by one location for each root.
    LoopHeader,
    /// A rejection names the places it is about.
    Rejection,
    /// The active flow takes one separation question for each pair of paths.
    Questions,
    /// A reader outside the structural checker takes lists.
    HandOver,
    /// The active flow takes the paths each function writes [EFF-2].
    WrittenPaths,
}

#[derive(Default)]
struct Kept {
    graph: PlaceGraph<KeptRoot, KeptStep>,
    /// The distinct alias sets of atomic roots [SHARE-2]; the first is empty.
    aliases: Vec<Vec<BindingId>>,
}

impl Kept {
    fn aliases(&mut self, set: &[BindingId]) -> u32 {
        if self.aliases.is_empty() {
            self.aliases.push(Vec::new());
        }
        let at = self
            .aliases
            .iter()
            .position(|one| one == set)
            .unwrap_or_else(|| {
                self.aliases.push(set.to_vec());
                self.aliases.len() - 1
            });
        u32::try_from(at).unwrap_or(u32::MAX)
    }

    /// The same paths with one step for all steps that provably select one
    /// storage, whatever they were read from and a later write did to their
    /// spelling, below roots without aliases. Where `current`, every index the
    /// paths spell reads what its source holds now, so the indices of one
    /// source are one step too.
    fn identified(&mut self, id: PlaceId, current: bool) -> PlaceId {
        let one_term = |value: CapturedValue| match value.term {
            CapturedTerm::Literal(_) | CapturedTerm::Const(_) => CapturedValue {
                capture: CaptureId::source(0),
                ..value
            },
            CapturedTerm::Binding(binding) => CapturedValue {
                term: CapturedTerm::Superseded(binding),
                ..value
            },
            CapturedTerm::Place(place) => CapturedValue {
                term: CapturedTerm::SupersededPlace(place),
                ..value
            },
            _ => value,
        };
        let one_value = |value| CapturedValue {
            source: None,
            ..one_term(value)
        };
        let one_index = |value: CapturedValue| match value.term {
            CapturedTerm::Binding(_) | CapturedTerm::Place(_) if current => CapturedValue {
                capture: CaptureId::source(0),
                source: None,
                ..value
            },
            _ => one_value(value),
        };
        let aliases = self.aliases(&[]);
        self.graph
            .map(id, &|root| KeptRoot { aliases, ..root }, &|kept| KeptStep {
                step: match kept.step {
                    PlaceStep::Index(value) => PlaceStep::Index(one_index(value)),
                    PlaceStep::Page(value) => PlaceStep::Page(one_index(value)),
                    PlaceStep::Entries(value) => PlaceStep::Entries(one_value(value)),
                    PlaceStep::Range(range) if range.all => PlaceStep::Range(range.goal_identity()),
                    PlaceStep::Range(range) => PlaceStep::Range(CapturedRange {
                        start: one_value(range.start),
                        end: one_value(range.end),
                        all: range.all,
                    }),
                    step => step,
                },
                supplied: false,
            })
    }

    fn place(&self, root: KeptRoot, path: &[KeptStep]) -> KeptPath {
        KeptPath {
            place: ResolvedPlace {
                root: root.root,
                path: path.iter().map(|kept| kept.step).collect(),
                atomic_aliases: self
                    .aliases
                    .get(root.aliases as usize)
                    .cloned()
                    .unwrap_or_default(),
            },
            formed: path.iter().take_while(|kept| !kept.supplied).count(),
        }
    }

    fn ordered(&self, path: OrderedSteps<KeptRoot, KeptStep>) -> (Vec<u32>, ResolvedPlace) {
        (path.order, self.place(path.root, &path.steps).place)
    }

    fn chain(&self, chain: &Chain) -> Option<KeptPath> {
        let root = self.graph.roots(*chain.nodes.first()?).first().copied()?;
        let steps = chain.nodes[1..]
            .iter()
            .filter_map(|node| self.graph.last(*node).map(|(_, step)| step))
            .collect::<Vec<_>>();
        Some(self.place(root, &steps))
    }
}

/// One path of a set, with how many leading steps the place itself has; the
/// rest a callee's row supplied [EFF-5].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct KeptPath {
    pub(crate) place: ResolvedPlace,
    pub(crate) formed: usize,
}

/// A path of a set with its place in the order of the set's paths. The pairs
/// of two sets share the paths they name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OrderedPath {
    pub(crate) path: Rc<KeptPath>,
    pub(crate) order: Rc<[u32]>,
}

/// The one graph of a check. Parallel analyses may read it while the checker
/// of another function adds to it, so each operation holds a short lock.
#[derive(Default)]
pub(crate) struct PlaceSets {
    kept: Mutex<Kept>,
}

/// A set is told by its node ([`Places`]), so the graph that holds it tells
/// two functions no more apart.
impl PartialEq for PlaceSets {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for PlaceSets {}

impl std::fmt::Debug for PlaceSets {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("PlaceSets")
    }
}

impl PlaceSets {
    fn kept(&self) -> MutexGuard<'_, Kept> {
        self.kept.lock().expect("place graph lock")
    }

    /// The set of one place.
    pub(crate) fn one(self: &Arc<Self>, place: &ResolvedPlace) -> Places {
        let id = {
            let mut kept = self.kept();
            let root = KeptRoot {
                root: place.root,
                aliases: kept.aliases(&place.atomic_aliases),
            };
            let steps = place
                .path
                .iter()
                .map(|step| KeptStep {
                    step: *step,
                    supplied: false,
                })
                .collect::<Vec<_>>();
            kept.graph.path(root, &steps)
        };
        Places(Some((Arc::clone(self), id)))
    }

    /// The set of the listed places.
    pub(crate) fn all(self: &Arc<Self>, places: &[ResolvedPlace]) -> Places {
        Places::join(places.iter().map(|place| self.one(place)))
    }

    /// One node, by what it is made of: its root with the root's aliases, its
    /// step with its parent, or its arms in order. It states what the node
    /// stands for with other nodes named by their number.
    pub(crate) fn node_text(&self, id: PlaceId) -> Option<String> {
        let kept = self.kept();
        if !kept.graph.holds(id) {
            return None;
        }
        if let Some((parent, step)) = kept.graph.last(id) {
            return Some(format!("step {parent:?} {step:?}"));
        }
        let arms = kept.graph.arms(id);
        if arms == [id] {
            let root = kept.graph.roots(id).first().copied()?;
            let aliases = kept.aliases.get(root.aliases as usize);
            return Some(format!("root {:?} {aliases:?}", root.root));
        }
        Some(format!("join {arms:?}"))
    }
}

/// What the places of a set below one root are to a loop header [REF-1].
#[derive(Clone, Debug)]
pub(crate) struct Described {
    /// The one shape of the places, or their longest common prefix by step
    /// kinds, with the captured values of one of them.
    pub(crate) path: ResolvedPlace,
    /// Whether the path is each of the places whole.
    pub(crate) whole: bool,
    /// Places of the set below this root that together pass each step any of
    /// its places below this root passes.
    pub(crate) crossed: Vec<ResolvedPlace>,
}

/// A set of places; the default is the empty set.
#[derive(Clone, Default)]
pub(crate) struct Places(Option<(Arc<PlaceSets>, PlaceId)>);

impl std::fmt::Debug for Places {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_tuple("Places").field(&self.id()).finish()
    }
}

/// Two sets are equal where they are one node. Two nodes may stand for the
/// same paths where they were joined and extended in another order, so a
/// judgment that needs the paths compared asks [`Places::ends`].
impl PartialEq for Places {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for Places {}

impl std::hash::Hash for Places {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}

impl Places {
    fn id(&self) -> Option<PlaceId> {
        self.0.as_ref().map(|(_, id)| *id)
    }

    /// The set some change of the graph makes of this one.
    fn made(&self, make: impl FnOnce(&mut Kept, PlaceId) -> PlaceId) -> Self {
        let Some((sets, id)) = &self.0 else {
            return Self::default();
        };
        let id = make(&mut sets.kept(), *id);
        Self(Some((Arc::clone(sets), id)))
    }

    /// What the graph says of this set; `empty` of none.
    fn read<T>(&self, empty: T, read: impl FnOnce(&Kept, PlaceId) -> T) -> T {
        match &self.0 {
            Some((sets, id)) => read(&sets.kept(), *id),
            None => empty,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// The union, in first-seen order [REF-1].
    pub(crate) fn join(sets: impl IntoIterator<Item = Self>) -> Self {
        let mut graph = None;
        let mut arms = Vec::new();
        for (of, id) in sets.into_iter().filter_map(|places| places.0) {
            arms.push(id);
            graph.get_or_insert(of);
        }
        let Some(graph) = graph else {
            return Self::default();
        };
        let joined = graph.kept().graph.join(arms);
        Self(joined.map(|id| (graph, id)))
    }

    pub(crate) fn or(&self, other: &Self) -> Self {
        Self::join([self.clone(), other.clone()])
    }

    /// The places `steps` below these.
    pub(crate) fn below(&self, steps: impl IntoIterator<Item = PlaceStep>) -> Self {
        self.extended(steps, false)
    }

    /// The places a callee's row names below these [EFF-5].
    pub(crate) fn supplied(&self, steps: impl IntoIterator<Item = PlaceStep>) -> Self {
        self.extended(steps, true)
    }

    fn extended(&self, steps: impl IntoIterator<Item = PlaceStep>, supplied: bool) -> Self {
        self.made(|kept, id| {
            steps.into_iter().fold(id, |at, step| {
                kept.graph.step(at, KeptStep { step, supplied })
            })
        })
    }

    /// The same places with each step replaced.
    pub(crate) fn map(&self, step: impl Fn(PlaceStep) -> PlaceStep) -> Self {
        self.made(|kept, id| {
            kept.graph
                .map(id, &|root| root, &|kept: KeptStep| KeptStep {
                    step: step(kept.step),
                    ..kept
                })
        })
    }

    /// The same places below roots that share storage with `aliases`
    /// [SHARE-2].
    pub(crate) fn with_aliases(&self, aliases: &[BindingId]) -> Self {
        self.made(|kept, id| {
            let aliases = kept.aliases(aliases);
            kept.graph
                .map(id, &|root| KeptRoot { aliases, ..root }, &|step| step)
        })
    }

    /// Each place up to its first step `ends` holds of.
    pub(crate) fn above(&self, ends: impl Fn(PlaceStep) -> bool) -> Self {
        self.made(|kept, id| kept.graph.above(id, &|kept| ends(kept.step)))
    }

    /// Each place without its last step where that is an index.
    pub(crate) fn above_last_index(&self) -> Self {
        self.above_last(|step| matches!(step, PlaceStep::Index(_)))
    }

    /// Each place without its last step where `ends` holds of it.
    pub(crate) fn above_last(&self, ends: impl Fn(PlaceStep) -> bool) -> Self {
        let Some((sets, id)) = &self.0 else {
            return Self::default();
        };
        let mut kept = sets.kept();
        let arms = kept
            .graph
            .arms(*id)
            .into_iter()
            .map(|arm| match kept.graph.last(arm) {
                Some((above, last)) if ends(last.step) => above,
                _ => arm,
            })
            .collect::<Vec<_>>();
        let above = kept.graph.join(arms);
        Self(above.map(|id| (Arc::clone(sets), id)))
    }

    /// The one place of a set of one.
    pub(crate) fn single(&self) -> Option<ResolvedPlace> {
        self.read(None, |kept, id| {
            if !kept.graph.single(id) {
                return None;
            }
            let (root, path) = kept.graph.paths(id).pop()?;
            Some(kept.place(root, &path).place)
        })
    }

    /// The distinct roots, each with its alias set.
    pub(crate) fn roots(&self) -> Vec<PlaceRoot> {
        self.read(Vec::new(), |kept, id| {
            let mut seen = HashSet::new();
            kept.graph
                .roots(id)
                .into_iter()
                .map(|root| root.root)
                .filter(|root| seen.insert(*root))
                .collect()
        })
    }

    /// Every root storage below these places may be rooted at: each path's
    /// root and the atomic roots that share its storage [SHARE-2].
    pub(crate) fn reached_roots(&self) -> Vec<PlaceRoot> {
        self.read(Vec::new(), |kept, id| {
            let mut seen = HashSet::new();
            kept.graph
                .roots(id)
                .into_iter()
                .flat_map(|root| {
                    let aliases = kept.aliases.get(root.aliases as usize);
                    std::iter::once(root.root).chain(
                        aliases
                            .into_iter()
                            .flatten()
                            .map(|binding| PlaceRoot::Binding(*binding)),
                    )
                })
                .filter(|root| seen.insert(*root))
                .collect()
        })
    }

    /// The first place in the set's order.
    pub(crate) fn leading(&self) -> Option<ResolvedPlace> {
        self.covering().into_iter().next()
    }

    /// The distinct steps of the paths.
    pub(crate) fn steps(&self) -> Vec<PlaceStep> {
        self.read(Vec::new(), |kept, id| {
            let mut seen = HashSet::new();
            kept.graph
                .steps_along(id)
                .into_iter()
                .map(|kept| kept.step)
                .filter(|step| seen.insert(*step))
                .collect()
        })
    }

    /// The superseded selectors of the paths, as their original class.
    pub(crate) fn superseded_captures(&self) -> Vec<(CaptureId, CapturedTerm)> {
        self.steps()
            .into_iter()
            .filter_map(PlaceStep::superseded_index)
            .collect()
    }

    /// The set with every selector `superseded` lists no longer spelled.
    pub(crate) fn superseding(&self, superseded: &[(Option<CaptureId>, CapturedTerm)]) -> Self {
        if superseded.is_empty() {
            return self.clone();
        }
        self.map(|step| {
            superseded.iter().fold(step, |step, (capture, term)| {
                step.superseding(*capture, *term)
            })
        })
    }

    /// Whether both sets provably are the same places. They are where they are
    /// one node once a selector's source, a later write to its spelling and
    /// the aliases of a root are left out, and every position holds a known
    /// value. Two sets of the same places joined in another order are not told
    /// to be the same: that would take comparing sets of nodes, whose number
    /// doubles with each choice.
    pub(crate) fn provably_same(&self, other: &Self) -> bool {
        self.identified_as(other, false)
    }

    /// [`Self::provably_same`], where `offsets_current` says that no source of
    /// an index of this set was written since that index read it, so an index
    /// of `other`, formed at this point, that reads the same source holds the
    /// same value.
    pub(crate) fn provably_same_while(&self, other: &Self, offsets_current: bool) -> bool {
        self.provably_same(other) || offsets_current && self.identified_as(other, true)
    }

    fn identified_as(&self, other: &Self, current: bool) -> bool {
        let identified = |kept: &mut Kept, id| kept.identified(id, current);
        let (left, right) = (self.made(identified).0, other.made(identified).0);
        let (Some((sets, left)), Some((_, right))) = (left, right) else {
            return self.is_empty();
        };
        let steps = sets.kept().graph.steps_along(left);
        counted::pairs(steps.len());
        left == right
            && steps
                .iter()
                .all(|kept| super::steps_provably_same(kept.step, kept.step))
    }

    /// Where the whole storage of `root` stands in the set's order, when it
    /// is one of the places.
    pub(crate) fn whole(&self, root: PlaceRoot) -> Option<Vec<u32>> {
        self.read(None, |kept, id| {
            kept.graph
                .arms(id)
                .into_iter()
                .position(|arm| {
                    kept.graph.last(arm).is_none()
                        && kept.graph.roots(arm).iter().any(|one| one.root == root)
                })
                .and_then(|at| u32::try_from(at).ok())
                .map(|at| vec![at])
        })
    }

    /// Places of the set that together pass each step from one node of the
    /// graph to the next, the first in the set's order for each, so at most
    /// one for each. A judgment that reads a place step by step, by the types
    /// above each step, gives on these all it gives on the set, and fails
    /// first on the place it fails first on there.
    pub(crate) fn covering(&self) -> Vec<ResolvedPlace> {
        let found = self.covering_in_order().into_iter();
        found.map(|(_, place)| place).collect()
    }

    /// [`Self::covering`], each with where it stands in the set's order.
    pub(crate) fn covering_in_order(&self) -> Vec<(Vec<u32>, ResolvedPlace)> {
        self.read(Vec::new(), |kept, id| {
            let paths = kept.graph.covering(id).into_iter();
            paths.map(|path| kept.ordered(path)).collect()
        })
    }

    /// What the reading of each place from its root down ends in, each value
    /// once: `root` reads the root and `step` one step below a value.
    pub(crate) fn endings<T: Copy + Eq + std::hash::Hash>(
        &self,
        root: &dyn Fn(PlaceRoot) -> T,
        step: &dyn Fn(T, PlaceStep) -> T,
    ) -> Vec<T> {
        self.read(Vec::new(), |kept, id| {
            kept.graph
                .ends(id, &|kept| root(kept.root), &|above, kept| {
                    step(above, kept.step)
                })
        })
    }

    /// The first place in the set's order, and where it stands there, whose
    /// reading from its root down ends in a value `asked` holds of: `root`
    /// reads the root and `step` one step below a value. No place is listed.
    pub(crate) fn first_ending<T: Copy + Eq + std::hash::Hash>(
        &self,
        root: &dyn Fn(PlaceRoot) -> T,
        step: &dyn Fn(T, PlaceStep) -> T,
        asked: &dyn Fn(T) -> bool,
    ) -> Option<(Vec<u32>, ResolvedPlace)> {
        self.read(None, |kept, id| {
            let steps = Cell::new(0);
            let found = kept.graph.first_ending(
                id,
                &|kept| root(kept.root),
                &|above, kept| {
                    steps.set(steps.get() + 1);
                    step(above, kept.step)
                },
                asked,
            );
            counted::pairs(steps.get());
            found.map(|path| kept.ordered(path))
        })
    }

    /// The places, in the set's order, whose reading as in
    /// [`Self::first_ending`] ends in a value `asked` holds of.
    pub(crate) fn ending_in<T: Copy + Eq + std::hash::Hash>(
        &self,
        root: &dyn Fn(PlaceRoot) -> T,
        step: &dyn Fn(T, PlaceStep) -> T,
        asked: &dyn Fn(T) -> bool,
    ) -> Self {
        let Some((sets, id)) = &self.0 else {
            return Self::default();
        };
        let steps = Cell::new(0);
        let found = sets.kept().graph.ending_in(
            *id,
            &|kept| root(kept.root),
            &|above, kept| {
                steps.set(steps.get() + 1);
                step(above, kept.step)
            },
            asked,
        );
        counted::pairs(steps.get());
        Self(found.map(|id| (Arc::clone(sets), id)))
    }

    /// Where `place` first stands in the set's order.
    pub(crate) fn order_of(&self, place: &ResolvedPlace) -> Option<Vec<u32>> {
        self.first_ending(
            &|root| (root == place.root).then_some(0_usize),
            &|met, step| {
                met.filter(|at| place.path.get(*at) == Some(&step))
                    .map(|at| at + 1)
            },
            &|met| met == Some(place.path.len()),
        )
        .map(|(order, _)| order)
    }

    /// Every place, in the set's order, each once.
    pub(crate) fn list(&self, why: Listing) -> Vec<ResolvedPlace> {
        let places = self.read(Vec::new(), |kept, id| {
            let mut seen = HashSet::new();
            kept.graph
                .paths(id)
                .into_iter()
                .map(|(root, path)| kept.place(root, &path).place)
                .filter(|place| seen.insert(place.clone()))
                .collect()
        });
        counted::add(why, places.len());
        places
    }

    /// The one description of the places below each root [REF-1], in the
    /// order the set first names the roots. No place is listed.
    pub(crate) fn described(&self) -> Vec<Described> {
        let described = self.read(Vec::new(), |kept, id| {
            // Another holder's unknown steps end the known prefix.
            let kind = |kept: KeptStep| {
                (!matches!(kept.step, PlaceStep::Descendant(_))).then(|| kept.step.kind())
            };
            let mut shared = kept
                .graph
                .shared(id, kind)
                .into_iter()
                .map(|shared| (shared.root, shared))
                .collect::<HashMap<_, _>>();
            // The set's covering places pass a step that two roots share for
            // the first of them alone, so each root is asked for its own.
            kept.graph
                .covering(id)
                .into_iter()
                .filter_map(|path| shared.remove(&path.root))
                .map(|shared| {
                    let steps = shared
                        .steps
                        .iter()
                        .filter_map(|steps| steps.first().copied())
                        .collect::<Vec<_>>();
                    let crossed = kept.graph.covering_below(id, shared.root).into_iter();
                    let crossed = crossed
                        .map(|path| kept.place(path.root, &path.steps).place)
                        .collect();
                    Described {
                        path: kept.place(shared.root, &steps).place,
                        whole: shared.whole,
                        crossed,
                    }
                })
                .collect()
        });
        counted::add(Listing::LoopHeader, described.len());
        described
    }

    /// The set as a graph another graph can be built from, from the roots
    /// down: `root` gives what a root becomes, `step` what a step below
    /// becomes, and `join` what the arms of a join become together.
    pub(crate) fn rebuilt<T: Clone>(
        &self,
        root: &mut dyn FnMut(PlaceRoot) -> T,
        step: &mut dyn FnMut(T, PlaceStep) -> T,
        join: &mut dyn FnMut(Vec<T>) -> T,
    ) -> Option<T> {
        fn build<T: Clone>(
            graph: &PlaceGraph<KeptRoot, KeptStep>,
            node: PlaceId,
            root: &mut dyn FnMut(PlaceRoot) -> T,
            step: &mut dyn FnMut(T, PlaceStep) -> T,
            join: &mut dyn FnMut(Vec<T>) -> T,
            built: &mut HashMap<PlaceId, T>,
        ) -> Option<T> {
            if let Some(done) = built.get(&node) {
                return Some(done.clone());
            }
            let done = if let Some((parent, below)) = graph.last(node) {
                let above = build(graph, parent, root, step, join, built)?;
                step(above, below.step)
            } else {
                let arms = graph.arms(node);
                if arms == [node] {
                    root(graph.roots(node).first()?.root)
                } else {
                    let mut parts = Vec::with_capacity(arms.len());
                    for arm in arms {
                        parts.push(build(graph, arm, root, step, join, built)?);
                    }
                    join(parts)
                }
            };
            built.insert(node, done.clone());
            Some(done)
        }
        self.read(None, |kept, id| {
            build(&kept.graph, id, root, step, join, &mut HashMap::new())
        })
    }

    /// How the pairs of one place of this set and one of `other` that no step
    /// separates stand, each way once.
    pub(crate) fn ends(&self, other: &Self, comparison: &Comparison<'_>) -> Vec<Meeting> {
        self.paired(
            other,
            comparison,
            Vec::new(),
            |kept, comparison, left, right| {
                let mut pairing = Pairing::new(&kept.graph, comparison, left, right);
                let ends = pairing.ends();
                counted::pairs(pairing.met());
                ends
            },
        )
    }

    pub(crate) fn any(
        &self,
        other: &Self,
        comparison: &Comparison<'_>,
        asked: impl Fn(Meeting) -> bool,
    ) -> bool {
        self.ends(other, comparison).into_iter().any(asked)
    }

    /// Whether some place of this set may overlap one of `other` [OWN-7].
    pub(crate) fn overlaps(&self, other: &Self, comparison: &Comparison<'_>) -> bool {
        self.any(other, comparison, |_| true)
    }

    /// Whether each place of this set below a root `asked` holds of overlaps
    /// some place of `other` [OWN-7], both sets of one state. No place is
    /// listed; [`PlaceGraph::each_meets`] says what it costs.
    pub(crate) fn each_overlaps(&self, other: &Self, asked: &dyn Fn(PlaceRoot) -> bool) -> bool {
        let Some((sets, left)) = &self.0 else {
            return true;
        };
        let Some((_, right)) = &other.0 else {
            return !self.roots().into_iter().any(asked);
        };
        let kept = sets.kept();
        let reached = Reached {
            asked,
            aliases: &kept.aliases,
        };
        let (each, compared) = kept.graph.each_meets(&reached, *left, *right);
        counted::pairs(compared);
        each
    }

    /// Whether some place of this set contains one of `other`
    /// [`ResolvedPlace::contains`]. This is not a question of overlap: no
    /// step's values separate a place from itself.
    pub(crate) fn contains(&self, other: &Self) -> bool {
        self.containing(other, false, |pairing| !pairing.ends().is_empty())
    }

    /// Where the first place of this set that some place of `other` contains
    /// stands in this set's order.
    pub(crate) fn first_contained_by(&self, other: &Self) -> Option<Vec<u32>> {
        other.containing(self, None, |pairing| {
            let mut found = None;
            let _ = pairing.chains(Side::Right, None, &|()| true, &mut |chain| {
                found = Some(chain.order);
                ControlFlow::Break(())
            });
            found
        })
    }

    fn containing<T>(
        &self,
        other: &Self,
        empty: T,
        walk: impl FnOnce(&mut Pairing<'_, Containment<'_>>) -> T,
    ) -> T {
        let (Some((sets, left)), Some((_, right))) = (&self.0, &other.0) else {
            return empty;
        };
        let kept = sets.kept();
        let fold = Containment {
            aliases: &kept.aliases,
        };
        let mut pairing = Pairing::new(&kept.graph, &fold, *left, *right);
        let answer = walk(&mut pairing);
        counted::pairs(pairing.met());
        answer
    }

    /// The first place of `outer`'s set, in its order, that stands with some
    /// place of the other set as `asked`.
    pub(crate) fn first(
        &self,
        other: &Self,
        comparison: &Comparison<'_>,
        outer: Side,
        asked: impl Fn(Meeting) -> bool,
    ) -> Option<Vec<u32>> {
        self.paired(other, comparison, None, |kept, comparison, left, right| {
            let mut found = None;
            let mut pairing = Pairing::new(&kept.graph, comparison, left, right);
            let _ = pairing.chains(outer, None, &asked, &mut |chain| {
                found = Some(chain.order);
                ControlFlow::Break(())
            });
            counted::pairs(pairing.met());
            found
        })
    }

    /// The pairs of places, this set's first in each, that stand as `asked`:
    /// in the order of `outer`'s set, and for one place of it in the order of
    /// the other; only the first pair with `one`. No other pair is listed.
    pub(crate) fn pairs(
        &self,
        other: &Self,
        comparison: &Comparison<'_>,
        outer: Side,
        asked: impl Fn(Meeting) -> bool,
        one: bool,
        why: Listing,
    ) -> Vec<(OrderedPath, OrderedPath)> {
        let pairs = self.paired(
            other,
            comparison,
            Vec::new(),
            |kept, comparison, left, right| {
                list_pairs(kept, comparison, (left, right), outer, &asked, one)
            },
        );
        counted::add(why, pairs.len());
        pairs
    }

    fn paired<T>(
        &self,
        other: &Self,
        comparison: &Comparison<'_>,
        empty: T,
        walk: impl FnOnce(&Kept, &Comparison<'_>, PlaceId, PlaceId) -> T,
    ) -> T {
        let (Some((sets, left)), Some((_, right))) = (&self.0, &other.0) else {
            return empty;
        };
        let kept = sets.kept();
        let comparison = Comparison {
            aliases: &kept.aliases,
            ..*comparison
        };
        walk(&kept, &comparison, *left, *right)
    }
}

/// The one kept path of each place.
fn shared(paths: &mut HashMap<ResolvedPlace, Rc<KeptPath>>, path: KeptPath) -> Rc<KeptPath> {
    if let Some(kept) = paths.get(&path.place) {
        return Rc::clone(kept);
    }
    let place = path.place.clone();
    let path = Rc::new(path);
    paths.insert(place, Rc::clone(&path));
    path
}

fn list_pairs<F: Fold<Root = KeptRoot, Step = KeptStep>>(
    kept: &Kept,
    fold: &F,
    (left, right): (PlaceId, PlaceId),
    outer: Side,
    asked: &dyn Fn(F::State) -> bool,
    one: bool,
) -> Vec<(OrderedPath, OrderedPath)> {
    let inner = match outer {
        Side::Left => Side::Right,
        Side::Right => Side::Left,
    };
    let mut pairing = Pairing::new(&kept.graph, fold, left, right);
    let mut outers: Vec<Chain> = Vec::new();
    let _ = pairing.chains(outer, None, asked, &mut |chain| {
        outers.push(chain);
        if one {
            ControlFlow::Break(())
        } else {
            ControlFlow::Continue(())
        }
    });
    let mut pairs = Vec::new();
    let mut seen_outer = HashSet::new();
    let mut inners = HashMap::<ResolvedPlace, Rc<KeptPath>>::new();
    for chain in outers {
        let Some(outer_path) = kept.chain(&chain) else {
            continue;
        };
        if !seen_outer.insert(outer_path.place.clone()) {
            continue;
        }
        let outer_path = OrderedPath {
            path: Rc::new(outer_path),
            order: chain.order.as_slice().into(),
        };
        let mut seen = HashSet::new();
        let _ = pairing.chains(inner, Some(&chain), asked, &mut |found| {
            if let Some(path) = kept.chain(&found).map(|path| shared(&mut inners, path))
                && seen.insert(Rc::as_ptr(&path))
            {
                let outer_path = outer_path.clone();
                let path = OrderedPath {
                    path,
                    order: found.order.into(),
                };
                pairs.push(match outer {
                    Side::Left => (outer_path, path),
                    Side::Right => (path, outer_path),
                });
            }
            if one && !pairs.is_empty() {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
    }
    pairs
}

/// How many paths this thread listed for each reason, and how much it did on
/// the graph instead, which tests hold to the size of the graph.
pub(crate) mod counted {
    use super::Listing;

    #[cfg(not(test))]
    pub(crate) const fn add(_why: Listing, _paths: usize) {}

    #[cfg(not(test))]
    pub(crate) const fn pairs(_pairs: usize) {}

    #[cfg(not(test))]
    pub(crate) const fn records(_records: usize) {}

    #[cfg(not(test))]
    pub(crate) const fn keyed(_bytes: usize) {}

    #[cfg(test)]
    pub(crate) use work::{Work, add, keyed, pairs, records, take};

    #[cfg(test)]
    mod work {
        use super::Listing;
        use std::cell::Cell;

        #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
        pub(crate) struct Work {
            pub(crate) pairs: usize,
            /// Judgments that left pairs of places to a proof.
            pub(crate) records: usize,
            /// The longest receipt key, in bytes.
            pub(crate) key: usize,
            pub(crate) questions: usize,
            pub(crate) handed_over: usize,
            pub(crate) written: usize,
            /// Listed by the structural checker itself.
            pub(crate) own: usize,
            /// The most a loop header's description of one set listed at one
            /// visit.
            pub(crate) header: usize,
        }

        thread_local! {
            static WORK: Cell<Work> = const {
                Cell::new(Work { pairs: 0, records: 0, key: 0, questions: 0, handed_over: 0, written: 0, own: 0, header: 0 })
            };
        }

        fn change(change: impl FnOnce(&mut Work)) {
            WORK.with(|work| {
                let mut now = work.get();
                change(&mut now);
                work.set(now);
            });
        }

        pub(crate) fn add(why: Listing, paths: usize) {
            change(|work| match why {
                Listing::Questions => work.questions += paths,
                Listing::HandOver => work.handed_over += paths,
                Listing::WrittenPaths => work.written += paths,
                Listing::LoopHeader => {
                    work.own += paths;
                    work.header = work.header.max(paths);
                }
                Listing::Rejection => work.own += paths,
            });
        }

        pub(crate) fn pairs(pairs: usize) {
            change(|work| work.pairs += pairs);
        }

        pub(crate) fn records(records: usize) {
            change(|work| work.records += records);
        }

        pub(crate) fn keyed(bytes: usize) {
            change(|work| work.key = work.key.max(bytes));
        }

        /// The work since it was last taken.
        pub(crate) fn take() -> Work {
            WORK.with(Cell::take)
        }
    }
}
