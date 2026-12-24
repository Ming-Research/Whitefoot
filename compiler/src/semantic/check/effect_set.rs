//! The effects one body or boundary exhibits [EFF-1, EFF-2].
//!
//! A row lists its entries ([`EffectRow`]). What a body does is a set of
//! paths that doubles at each join of a descent, so a body's effects are
//! nodes of a graph ([`EffectSet`]), and its row is judged against them on
//! that graph ([`EffectGraph::matches`]). Only a rejection and the active
//! flow list the paths.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::sync::{Mutex, MutexGuard};

use super::super::model::{CheckedEffectStep, CheckedStatePath};
use super::super::place_graph::{PlaceGraph, PlaceId};
use super::super::places::sets::counted;
use super::super::places::{Listing, WindowPart};
use super::write_admission::WriteAdmission;
use crate::DeclarationId;

/// The entries of a declared or suggested row, each once and in order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct EffectRow {
    pub(super) reads: Vec<CheckedStatePath>,
    pub(super) writes: Vec<CheckedStatePath>,
    /// [EFF-3] whether the boundary this row describes allocates. It is not
    /// a row category [EFF-1, STOR-8]; it is the checked-program metadata
    /// [EFF-3]'s deduplication and reordering licence reads.
    pub(super) allocates: bool,
}

impl EffectRow {
    pub(super) const PURE: Self = Self {
        reads: Vec::new(),
        writes: Vec::new(),
        allocates: false,
    };

    pub(super) fn union(mut self, other: Self) -> Self {
        for path in other.reads {
            self.add_read(path);
        }
        for path in other.writes {
            self.add_write(path);
        }
        self.allocates |= other.allocates;
        self
    }

    pub(super) fn add_read(&mut self, path: CheckedStatePath) {
        Self::add(&mut self.reads, path);
    }

    pub(super) fn add_write(&mut self, path: CheckedStatePath) {
        Self::add(&mut self.writes, path);
    }

    fn add(paths: &mut Vec<CheckedStatePath>, path: CheckedStatePath) {
        if let Err(at) = paths.binary_search(&path) {
            paths.insert(at, path);
        }
    }
}

/// The paths one access has below one formal [EFF-2].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct EffectPaths {
    pub(super) root: DeclarationId,
    paths: PlaceId,
    /// Each of them lies inside an enum payload.
    inside_payload: bool,
}

/// The paths of one category of a body's effects: nodes of the graph, each
/// with the one formal its paths are rooted at.
pub(super) type EffectNodes = BTreeSet<(DeclarationId, PlaceId)>;

/// The effects of a part of a body.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct EffectSet {
    pub(super) reads: EffectNodes,
    pub(super) writes: EffectNodes,
    /// Roots written without a resolved enum payload step (before row truncation).
    pub(super) variant_writes: BTreeSet<DeclarationId>,
    /// [`EffectRow::allocates`] of the part.
    pub(super) allocates: bool,
}

impl EffectSet {
    pub(super) const NONE: Self = Self {
        reads: BTreeSet::new(),
        writes: BTreeSet::new(),
        variant_writes: BTreeSet::new(),
        allocates: false,
    };

    pub(super) fn union(mut self, mut other: Self) -> Self {
        self.reads.append(&mut other.reads);
        self.writes.append(&mut other.writes);
        self.variant_writes.append(&mut other.variant_writes);
        self.allocates |= other.allocates;
        self
    }

    pub(super) fn add_read(&mut self, access: EffectPaths) {
        self.reads.insert((access.root, access.paths));
    }

    /// A write this body makes at a place it names, which the writability
    /// judgment admitted.
    pub(super) fn add_write(&mut self, access: EffectPaths, _admission: &WriteAdmission) {
        self.record_write(access);
    }

    /// A write a callee's row makes through a reference argument whose place
    /// the writability judgment admitted.
    pub(super) fn add_projected_write(&mut self, access: EffectPaths, _admission: &WriteAdmission) {
        self.record_write(access);
    }

    /// The consumption of a by-value argument, which [EFF-1] classes with the
    /// writes. Moving a value out is judged where the argument is checked, not
    /// by the writability judgment.
    pub(super) fn add_consumption(&mut self, access: EffectPaths) {
        self.record_write(access);
    }

    fn record_write(&mut self, access: EffectPaths) {
        if !access.inside_payload {
            self.variant_writes.insert(access.root);
        }
        self.writes.insert((access.root, access.paths));
    }

    /// [EFF-3] records that this part allocates.
    pub(super) fn add_allocation(&mut self) {
        self.allocates = true;
    }
}

/// How one step of a place continues the path a row can name [EFF-1].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum EffectStep {
    Named(CheckedEffectStep),
    /// No row names the step, so the path ends above it, or at the wider step
    /// a row can name in its place [EFF-2].
    Unnamed(Option<CheckedEffectStep>),
}

/// The paths of an access below one formal while its place is read from the
/// root down.
#[derive(Clone, Debug)]
pub(super) struct GrowingPaths {
    root: DeclarationId,
    /// The paths whose every step a row can name.
    open: Option<PlaceId>,
    /// The paths that ended at a step no row names.
    ended: Option<PlaceId>,
    /// Some path has met no payload, and no descendant cover either, below
    /// which none could be established.
    outside: bool,
    /// Some path met a cover before any payload.
    covered: bool,
}

impl GrowingPaths {
    pub(super) const fn root(&self) -> DeclarationId {
        self.root
    }
}

/// How a path stands beside the entries of a row.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Beside {
    /// The path is the beginning of the entries below this point of the tree.
    At(usize),
    /// An entry covers it.
    Covered,
    /// No entry does, whatever follows.
    Apart,
}

/// The entries of a row below one root, as the tree of their beginnings.
#[derive(Default)]
pub(super) struct EntryTree {
    /// Whether an entry ends at each point, and the points one step below.
    points: Vec<(bool, Vec<(CheckedEffectStep, usize)>)>,
}

/// Whether a declared page step's containing part and the page are compared
/// as one run or as two different steps.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PageBesideFilled {
    /// An entry that ends at `filled` covers every page [EFF-2].
    Covered,
    /// [SET-1] asks for an entry with the target's own steps.
    Apart,
}

impl EntryTree {
    pub(super) fn of<'e>(entries: impl IntoIterator<Item = &'e CheckedStatePath>) -> Self {
        let mut tree = Self {
            points: vec![(false, Vec::new())],
        };
        for entry in entries {
            let mut at = 0;
            for step in &entry.steps {
                let known = tree.points[at].1.iter().find(|(one, _)| one == step);
                at = if let Some((_, below)) = known {
                    *below
                } else {
                    let below = tree.points.len();
                    tree.points.push((false, Vec::new()));
                    tree.points[at].1.push((*step, below));
                    below
                };
            }
            tree.points[at].0 = true;
        }
        tree
    }

    pub(super) fn at(&self, point: usize) -> Beside {
        if self.points[point].0 {
            Beside::Covered
        } else {
            Beside::At(point)
        }
    }

    pub(super) fn below(
        &self,
        above: Beside,
        step: CheckedEffectStep,
        page: PageBesideFilled,
    ) -> Beside {
        let Beside::At(point) = above else {
            return above;
        };
        let below = &self.points[point].1;
        if page == PageBesideFilled::Covered
            && below
                .iter()
                .any(|(entry, below)| filled_holds_page(*entry, step) && self.points[*below].0)
        {
            return Beside::Covered;
        }
        below
            .iter()
            .find(|(entry, _)| *entry == step)
            .map_or(Beside::Apart, |(_, below)| self.at(*below))
    }
}

/// The entries of one category of a row, beside which a path is read from its
/// root down.
pub(super) struct RowEntries(HashMap<DeclarationId, EntryTree>);

/// Where a path read so far stands beside the entries [SET-1].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct BesideRow {
    root: DeclarationId,
    beside: Beside,
    /// A step no row names ended the path.
    ended: bool,
}

impl RowEntries {
    pub(super) fn of(entries: &[CheckedStatePath]) -> Self {
        let roots = entries.iter().map(|entry| entry.root);
        Self(
            roots
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|root| {
                    let below = entries.iter().filter(|entry| entry.root == root);
                    (root, EntryTree::of(below))
                })
                .collect(),
        )
    }

    pub(super) fn root(&self, root: DeclarationId) -> BesideRow {
        BesideRow {
            root,
            beside: self.0.get(&root).map_or(Beside::Apart, |tree| tree.at(0)),
            ended: false,
        }
    }

    pub(super) fn below(&self, above: BesideRow, step: EffectStep) -> BesideRow {
        let (named, ended) = match step {
            _ if above.ended => return above,
            EffectStep::Named(step) => (Some(step), false),
            EffectStep::Unnamed(wider) => (wider, true),
        };
        let beside = match (named, self.0.get(&above.root)) {
            (Some(step), Some(tree)) => tree.below(above.beside, step, PageBesideFilled::Apart),
            _ => above.beside,
        };
        BesideRow {
            beside,
            ended,
            ..above
        }
    }
}

impl BesideRow {
    /// Whether an entry covers the path.
    pub(super) fn is_covered(self) -> bool {
        self.beside == Beside::Covered
    }
}

/// Whether an entry's step is the filled part an access's page lies in.
const fn filled_holds_page(entry: CheckedEffectStep, access: CheckedEffectStep) -> bool {
    matches!(
        (entry, access),
        (
            CheckedEffectStep::Part(WindowPart::Filled),
            CheckedEffectStep::Page(_)
        )
    )
}

/// Whether `entry` is `access` or a proper prefix of it [EFF-1].
///
/// [EFF-2] exhibits a declared entry by "an access at or below its path"
/// of an admitted category, and an effect path is a root formal plus a
/// complete step list, so "below" is exactly the prefix order on those
/// steps.
pub(super) fn effect_path_covers(entry: &CheckedStatePath, access: &CheckedStatePath) -> bool {
    let tree = EntryTree::of([entry]);
    entry.root == access.root
        && access.steps.iter().fold(tree.at(0), |above, step| {
            tree.below(above, *step, PageBesideFilled::Covered)
        }) == Beside::Covered
}

/// The graph that holds the paths of every body's effects once. Parallel
/// analyses share the context that holds it, so each operation takes a short
/// lock.
#[derive(Default)]
pub(super) struct EffectGraph(Mutex<PlaceGraph<DeclarationId, CheckedEffectStep>>);

impl EffectGraph {
    pub(super) fn graph(&self) -> MutexGuard<'_, PlaceGraph<DeclarationId, CheckedEffectStep>> {
        self.0.lock().expect("effect graph lock")
    }

    pub(super) fn root(&self, root: DeclarationId) -> GrowingPaths {
        GrowingPaths {
            root,
            open: Some(self.graph().root(root)),
            ended: None,
            outside: true,
            covered: false,
        }
    }

    /// The paths one step below `above`; `payload` for a payload step and
    /// `cover` for a descendant cover.
    pub(super) fn below(
        &self,
        above: GrowingPaths,
        step: EffectStep,
        payload: bool,
        cover: bool,
    ) -> GrowingPaths {
        let mut graph = self.graph();
        let (open, ended) = match (above.open, step) {
            (Some(open), EffectStep::Named(step)) => (Some(graph.step(open, step)), above.ended),
            (Some(open), EffectStep::Unnamed(wider)) => {
                let end = wider.map_or(open, |wider| graph.step(open, wider));
                (None, graph.join(above.ended.into_iter().chain([end])))
            }
            (None, _) => (None, above.ended),
        };
        GrowingPaths {
            open,
            ended,
            outside: above.outside && !payload && !cover,
            covered: above.covered || above.outside && cover,
            ..above
        }
    }

    /// The paths of several arms, one for each root.
    pub(super) fn join(&self, arms: Vec<Vec<GrowingPaths>>) -> Vec<GrowingPaths> {
        let mut graph = self.graph();
        let mut joined = Vec::<GrowingPaths>::new();
        for arm in arms.into_iter().flatten() {
            let Some(one) = joined.iter_mut().find(|one| one.root == arm.root) else {
                joined.push(arm);
                continue;
            };
            one.open = graph.join(one.open.into_iter().chain(arm.open));
            one.ended = graph.join(one.ended.into_iter().chain(arm.ended));
            one.outside |= arm.outside;
            one.covered |= arm.covered;
        }
        joined
    }

    pub(super) fn grown(&self, paths: &GrowingPaths) -> Option<EffectPaths> {
        let (root, node) = self.node(paths)?;
        Some(EffectPaths {
            root,
            paths: node,
            inside_payload: !paths.outside && !paths.covered,
        })
    }

    /// The one node of `paths`.
    pub(super) fn node(&self, paths: &GrowingPaths) -> Option<(DeclarationId, PlaceId)> {
        let all = paths.ended.into_iter().chain(paths.open);
        self.graph().join(all).map(|node| (paths.root, node))
    }

    /// The node of the paths of `paths` that have a step.
    pub(super) fn below_root(&self, paths: &GrowingPaths) -> Option<(DeclarationId, PlaceId)> {
        let (root, node) = self.node(paths)?;
        let mut graph = self.graph();
        let mut arms = graph.arms(node);
        arms.retain(|arm| graph.last(*arm).is_some());
        graph.join(arms).map(|node| (root, node))
    }

    /// `paths`, or, where they are several, their longest common beginning,
    /// below which no step is read.
    pub(super) fn folded_paths(&self, paths: &GrowingPaths) -> GrowingPaths {
        let Some((root, node)) = self.node(paths) else {
            return paths.clone();
        };
        if self.graph().single(node) {
            return paths.clone();
        }
        let common = self.common(root, node);
        GrowingPaths {
            open: None,
            ended: Some(self.graph().path(root, &common.steps)),
            ..paths.clone()
        }
    }

    /// What a boundary without a body exhibits: its row's own entries.
    pub(super) fn of_row(&self, row: &EffectRow) -> EffectSet {
        let mut graph = self.graph();
        let mut nodes = |paths: &[CheckedStatePath]| {
            paths
                .iter()
                .map(|path| (path.root, graph.path(path.root, &path.steps)))
                .collect::<EffectNodes>()
        };
        EffectSet {
            reads: nodes(&row.reads),
            writes: nodes(&row.writes),
            variant_writes: row.writes.iter().map(|path| path.root).collect(),
            allocates: row.allocates,
        }
    }

    /// Every path of `nodes`, each once and in order.
    pub(super) fn list(&self, nodes: &EffectNodes, why: Listing) -> Vec<CheckedStatePath> {
        let graph = self.graph();
        let paths = nodes
            .iter()
            .flat_map(|(_, node)| graph.paths(*node))
            .map(|(root, steps)| CheckedStatePath { root, steps })
            .collect::<BTreeSet<_>>();
        counted::add(why, paths.len());
        paths.into_iter().collect()
    }

    /// The struct fields each path of `nodes` starts with, and whether it ends
    /// there, each pair once.
    pub(super) fn leading_fields(&self, nodes: &EffectNodes) -> Vec<(Vec<u32>, bool)> {
        let known = RefCell::new(vec![(Vec::new(), true)]);
        let numbered = |one: (Vec<u32>, bool)| {
            let mut known = known.borrow_mut();
            let at = known.iter().position(|other| *other == one);
            at.unwrap_or_else(|| {
                known.push(one);
                known.len() - 1
            })
        };
        let graph = self.graph();
        let found = nodes
            .iter()
            .flat_map(|(_, node)| {
                graph.ends(*node, &|_| 0, &|above, step| {
                    let (mut fields, whole) = known.borrow()[above].clone();
                    match step {
                        _ if !whole => above,
                        CheckedEffectStep::Field(field) => {
                            fields.push(field);
                            numbered((fields, true))
                        }
                        _ => numbered((fields, false)),
                    }
                })
            })
            .collect::<BTreeSet<_>>();
        let known = known.borrow();
        found.into_iter().map(|at| known[at].clone()).collect()
    }

    /// The row that names every path of `effects`.
    #[cfg(test)]
    pub(super) fn row(&self, effects: &EffectSet, why: Listing) -> EffectRow {
        EffectRow {
            reads: self.list(&effects.reads, why),
            writes: self.list(&effects.writes, why),
            allocates: effects.allocates,
        }
    }

    /// [EFF-2]'s two-way judgment over a complete row.
    ///
    /// "Rows are checked both ways against this complete exhibited set --
    /// every declared entry is exhibited in that sense, and every exhibited
    /// access lies under some declared entry." That is a covering relation
    /// and not equality of path sets: a row declaring a whole reference
    /// parameter covers the measure read `p^.len` below it [OP-15],
    /// while a row declaring only a field is not covered by an access to the
    /// whole.
    ///
    /// The two categories are not independent. [EFF-1] states that a
    /// `writes` entry "states every access at that path and below it", so a
    /// declared write covers an exhibited read at or below its path and an
    /// exhibited write answers for a declared read. A declared write is
    /// answered only by an exhibited write: nothing subsumes a write the body
    /// never makes.
    ///
    /// Different paths of one access may lie under different entries, so the
    /// exhibited side is judged against all entries at once.
    pub(super) fn matches(&self, declared: &EffectRow, exhibited: &EffectSet) -> bool {
        self.all_covered(
            &exhibited.reads,
            declared.reads.iter().chain(&declared.writes),
        ) && self.all_covered(&exhibited.writes, declared.writes.iter())
            && declared.reads.iter().all(|entry| {
                self.exhibits(entry, &exhibited.reads) || self.exhibits(entry, &exhibited.writes)
            })
            && declared
                .writes
                .iter()
                .all(|entry| self.exhibits(entry, &exhibited.writes))
    }

    fn all_covered<'e>(
        &self,
        nodes: &EffectNodes,
        entries: impl Iterator<Item = &'e CheckedStatePath> + Clone,
    ) -> bool {
        nodes.iter().all(|(root, node)| {
            let tree = EntryTree::of(entries.clone().filter(|entry| entry.root == *root));
            self.beside(*node, &tree)
                .into_iter()
                .all(|one| one == Beside::Covered)
        })
    }

    /// Whether some path of `nodes` lies at or below `entry`.
    pub(super) fn exhibits(&self, entry: &CheckedStatePath, nodes: &EffectNodes) -> bool {
        let tree = EntryTree::of([entry]);
        nodes
            .iter()
            .filter(|(root, _)| *root == entry.root)
            .any(|(_, node)| self.beside(*node, &tree).contains(&Beside::Covered))
    }

    /// How the paths of one node stand beside the entries of its root, each
    /// way once.
    fn beside(&self, node: PlaceId, tree: &EntryTree) -> Vec<Beside> {
        let steps = Cell::new(0);
        let found = self.graph().ends(node, &|_| tree.at(0), &|above, step| {
            steps.set(steps.get() + 1);
            tree.below(above, step, PageBesideFilled::Covered)
        });
        counted::pairs(steps.get());
        found
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    pub(in crate::semantic::check) struct Lcg(pub(in crate::semantic::check) u64);

    impl Lcg {
        fn below(&mut self, count: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from((self.0 >> 33) % count as u64).expect("a small number")
        }

        fn flag(&mut self, one_in: usize) -> bool {
            self.below(one_in) == 0
        }

        /// A step as a place has it and as a row names it.
        fn step(&mut self) -> (EffectStep, bool, bool) {
            use CheckedEffectStep as Step;
            let id = DeclarationId::from_index(7 + self.below(2)).expect("a declaration");
            let small = u32::from(self.flag(2));
            let named = |step| (EffectStep::Named(step), false, false);
            match self.below(12) {
                0..=3 => named(Step::Field(small)),
                4 => (
                    EffectStep::Named(Step::Payload {
                        variant: small,
                        field: 0,
                    }),
                    true,
                    false,
                ),
                5 | 6 => named(Step::Page(id)),
                7 => named(Step::Part(WindowPart::Filled)),
                8 => named(Step::Index(id)),
                9 => (EffectStep::Unnamed(None), false, false),
                10 => (
                    EffectStep::Unnamed(Some(Step::Part(WindowPart::Filled))),
                    false,
                    false,
                ),
                _ => (EffectStep::Unnamed(None), false, true),
            }
        }
    }

    /// One listed path: its steps, whether a step ended it, and whether it
    /// met a payload or first a cover.
    #[derive(Clone)]
    pub(in crate::semantic::check) struct Listed {
        pub(in crate::semantic::check) path: CheckedStatePath,
        ended: bool,
        payload: bool,
        cover: bool,
    }

    /// An access on the graph beside its listed paths.
    pub(in crate::semantic::check) fn access(
        random: &mut Lcg,
        graph: &EffectGraph,
    ) -> (Vec<EffectPaths>, Vec<Listed>) {
        let mut grown = (0..1 + random.below(2))
            .map(|at| {
                let root = DeclarationId::from_index(at).expect("a declaration");
                let listed = Listed {
                    path: CheckedStatePath {
                        root,
                        steps: Vec::new(),
                    },
                    ended: false,
                    payload: false,
                    cover: false,
                };
                (vec![graph.root(root)], vec![listed])
            })
            .collect::<Vec<_>>();
        for _ in 0..random.below(5) {
            grown = (0..2)
                .map(|_| {
                    let arms = (0..=random.below(2))
                        .map(|_| {
                            let (nodes, listed) = grown[random.below(grown.len())].clone();
                            if random.flag(5) {
                                return (nodes, listed);
                            }
                            let (step, payload, cover) = random.step();
                            let nodes = nodes
                                .into_iter()
                                .map(|above| graph.below(above, step, payload, cover))
                                .collect();
                            let below = |mut one: Listed| {
                                if !one.ended {
                                    match step {
                                        EffectStep::Named(step) => one.path.steps.push(step),
                                        EffectStep::Unnamed(wider) => {
                                            one.path.steps.extend(wider);
                                            one.ended = true;
                                        }
                                    }
                                }
                                one.payload |= payload && !one.cover;
                                one.cover |= cover;
                                one
                            };
                            (nodes, listed.into_iter().map(below).collect())
                        })
                        .collect::<Vec<(Vec<GrowingPaths>, Vec<Listed>)>>();
                    let listed = arms.iter().flat_map(|arm| arm.1.clone()).collect();
                    (
                        graph.join(arms.into_iter().map(|arm| arm.0).collect()),
                        listed,
                    )
                })
                .collect();
        }
        let (nodes, listed) = grown.swap_remove(0);
        let paths = nodes
            .iter()
            .filter_map(|paths| graph.grown(paths))
            .collect();
        (paths, listed)
    }

    /// [EFF-1, EFF-2] "at or below", step by step.
    pub(in crate::semantic::check) fn covers(
        entry: &CheckedStatePath,
        access: &CheckedStatePath,
    ) -> bool {
        if entry.root != access.root || entry.steps.len() > access.steps.len() {
            return false;
        }
        for (at, step) in entry.steps.iter().enumerate() {
            if filled_holds_page(*step, access.steps[at]) {
                return at + 1 == entry.steps.len();
            }
            if *step != access.steps[at] {
                return false;
            }
        }
        true
    }

    /// Some beginnings of the paths, so that rows match often, and seldom a
    /// path of no access.
    pub(in crate::semantic::check) fn entries(
        random: &mut Lcg,
        paths: &[Listed],
        other: &[Listed],
    ) -> Vec<CheckedStatePath> {
        let mut found = Vec::new();
        for one in paths {
            if random.flag(3) {
                let mut path = one.path.clone();
                path.steps
                    .truncate(random.below(path.steps.len() + 1).max(1));
                found.push(path);
            } else if random.flag(2) {
                found.push(one.path.clone());
            }
        }
        if random.flag(8) {
            found.extend(other.first().map(|one| one.path.clone()));
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// The judgments of a row on the graph are those of the listed paths.
    #[test]
    fn a_row_is_matched_on_the_graph_as_against_the_listed_paths() {
        let mut random = Lcg(1765);
        let (mut matched, mut refused, mut together, mut exact) = (0, 0, 0, 0);
        for case in 0..8000 {
            let graph = EffectGraph::default();
            let (read, reads) = access(&mut random, &graph);
            let (written, writes) = access(&mut random, &graph);
            let mut effects = EffectSet::NONE;
            for access in &read {
                effects.add_read(*access);
            }
            for access in &written {
                effects.add_consumption(*access);
            }
            let row = EffectRow {
                reads: entries(&mut random, &reads, &writes),
                writes: entries(&mut random, &writes, &reads),
                allocates: false,
            };
            let unique = |paths: &[Listed]| {
                paths
                    .iter()
                    .map(|one| one.path.clone())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>()
            };
            let (reads, listed) = (unique(&reads), unique(&writes));
            assert_eq!(
                graph.row(&effects, Listing::Rejection),
                EffectRow {
                    reads: reads.clone(),
                    writes: listed.clone(),
                    allocates: false
                },
                "case {case}"
            );
            assert_eq!(
                effects.variant_writes,
                writes
                    .iter()
                    .filter(|one| !one.payload)
                    .map(|one| one.path.root)
                    .collect::<BTreeSet<_>>(),
                "case {case}"
            );
            let either = |one: &[CheckedStatePath], other: &[CheckedStatePath]| {
                one.iter().chain(other).cloned().collect::<Vec<_>>()
            };
            let all_under = |paths: &[CheckedStatePath], entries: &[CheckedStatePath]| {
                paths
                    .iter()
                    .all(|path| entries.iter().any(|entry| covers(entry, path)))
            };
            let all_met = |entries: &[CheckedStatePath], paths: &[CheckedStatePath]| {
                entries
                    .iter()
                    .all(|entry| paths.iter().any(|path| covers(entry, path)))
            };
            let expected = all_under(&reads, &either(&row.reads, &row.writes))
                && all_under(&listed, &row.writes)
                && all_met(&row.reads, &either(&reads, &listed))
                && all_met(&row.writes, &listed);
            assert_eq!(
                graph.matches(&row, &effects),
                expected,
                "case {case}: {row:?} beside {reads:?} and {listed:?}"
            );
            matched += usize::from(expected);
            refused += usize::from(!expected);
            for access in &written {
                let nodes = EffectNodes::from([(access.root, access.paths)]);
                let paths = graph.list(&nodes, Listing::Rejection);
                let one_entry = row
                    .writes
                    .iter()
                    .any(|entry| paths.iter().all(|path| covers(entry, path)));
                // A judgment that takes the entries one at a time refuses an
                // access whose paths lie under different entries.
                together += usize::from(all_under(&paths, &row.writes) && !one_entry);
                let written = paths.iter().all(|path| {
                    row.writes.iter().any(|entry| {
                        entry.root == path.root && path.steps.starts_with(&entry.steps)
                    })
                });
                let entries = RowEntries::of(&row.writes);
                let read = paths.iter().all(|path| {
                    path.steps
                        .iter()
                        .fold(entries.root(path.root), |above, step| {
                            entries.below(above, EffectStep::Named(*step))
                        })
                        .is_covered()
                });
                assert_eq!(read, written, "case {case}");
                exact += usize::from(all_under(&paths, &row.writes) && !written);
            }
        }
        eprintln!(
            "matched {matched}, refused {refused}, only together {together}, a page beside the filled part {exact} told apart"
        );
        assert!(matched >= 200 && refused >= 200 && together >= 100 && exact > 0);
    }
}
