//! A set of places as one node of a shared graph, and the walk that
//! compares two of them.
//!
//! A reference that joins formed may name many places, and the paths double
//! at each join. The graph holds what they share once: a node is a root, one
//! step below a node, or one of several nodes. The parent of a step points
//! toward the root, and two nodes built alike are one node. A node stands
//! for every path from a root to it.
//!
//! [`stands`] compares two nodes as comparing each path of one with each path
//! of the other does, one position after another from the root [OWN-7], and
//! meets each pair of nodes once. What two steps at one position give is the
//! reader's to say ([`Judge`]), so the graph holds no rule of its own.
//! [`PlaceGraph::shared`] gives what the paths of one node have in common,
//! where what makes two steps alike is the reader's to say too.
//!
//! [`ends`] is that walk for a reader that keeps more than how two paths
//! stand, and poses a question of its own at a position ([`Inquiry`]). It
//! gives one pair of paths for a state the reader asks about.
//!
//! [`PlaceGraph::each_meets`] asks of each path of one node whether some path
//! of another meets it ([`Meets`]).
//!
//! [`Pairing`] is the same walk for a reader that keeps more than one answer
//! of a pair of paths ([`Fold`]): it finds every state some pair of paths ends
//! in, and gives the pairs that end in the ones a reader asks for, in the
//! order the listed paths have, without listing any other.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::Hash;
use std::ops::ControlFlow;
use std::rc::Rc;

/// One node of a graph.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct PlaceId(u32);

impl PlaceId {
    pub(crate) fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index).ok().map(Self)
    }

    const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Node<R, S> {
    Root(R),
    Step {
        parent: PlaceId,
        step: S,
    },
    /// The places of each of several nodes, none of them a join.
    Join(Vec<PlaceId>),
}

/// What the paths of a node below one root have in common: the longest prefix
/// at each of whose positions their steps are of one kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Shared<R, S> {
    pub(crate) root: R,
    /// The distinct steps the paths take at each position of the prefix.
    pub(crate) steps: Vec<Vec<S>>,
    /// Whether the prefix is each of the paths whole.
    pub(crate) whole: bool,
}

/// One path of a node with its place in the order of the node's paths: the
/// arm taken at the end, then at each parent above.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OrderedSteps<R, S> {
    pub(crate) root: R,
    pub(crate) steps: Vec<S>,
    pub(crate) order: Vec<u32>,
}

/// The nodes of one graph, each built once.
#[derive(Clone, Debug)]
pub(crate) struct PlaceGraph<R, S> {
    nodes: Vec<Node<R, S>>,
    ids: HashMap<Node<R, S>, PlaceId>,
    /// The least and the greatest number of steps of a path of each node.
    lengths: Vec<(u32, u32)>,
}

impl<R, S> Default for PlaceGraph<R, S> {
    fn default() -> Self {
        Self {
            nodes: Vec::new(),
            ids: HashMap::new(),
            lengths: Vec::new(),
        }
    }
}

impl<R: Copy + Eq + Hash, S: Copy + Eq + Hash> PlaceGraph<R, S> {
    fn add(&mut self, node: Node<R, S>) -> PlaceId {
        if let Some(id) = self.ids.get(&node) {
            return *id;
        }
        let lengths = match &node {
            Node::Root(_) => (0, 0),
            Node::Step { parent, .. } => {
                let (least, most) = self.lengths[parent.index()];
                (least + 1, most + 1)
            }
            Node::Join(arms) => arms
                .iter()
                .map(|arm| self.lengths[arm.index()])
                .reduce(|(least, most), (low, high)| (least.min(low), most.max(high)))
                .unwrap_or_default(),
        };
        let id = PlaceId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node.clone());
        self.lengths.push(lengths);
        self.ids.insert(node, id);
        id
    }

    /// Whether `node` is one of this graph's.
    pub(crate) fn holds(&self, node: PlaceId) -> bool {
        node.index() < self.nodes.len()
    }

    pub(crate) fn root(&mut self, root: R) -> PlaceId {
        self.add(Node::Root(root))
    }

    /// The places one `step` below those of `parent`.
    pub(crate) fn step(&mut self, parent: PlaceId, step: S) -> PlaceId {
        self.add(Node::Step { parent, step })
    }

    /// The places of every one of `arms`, in first-seen order; `None` for no
    /// arm.
    pub(crate) fn join(&mut self, arms: impl IntoIterator<Item = PlaceId>) -> Option<PlaceId> {
        let mut flat = Vec::new();
        let mut kept = HashSet::new();
        for arm in arms {
            for one in self.arms(arm) {
                if kept.insert(one) {
                    flat.push(one);
                }
            }
        }
        match flat.as_slice() {
            [] => None,
            [one] => Some(*one),
            _ => Some(self.add(Node::Join(flat))),
        }
    }

    /// The one place `path` below `root`.
    pub(crate) fn path(&mut self, root: R, path: &[S]) -> PlaceId {
        let root = self.root(root);
        path.iter().fold(root, |at, step| self.step(at, *step))
    }

    /// The nodes a node joins, each a root or a step: itself where it joins
    /// none.
    pub(crate) fn arms(&self, node: PlaceId) -> Vec<PlaceId> {
        match &self.nodes[node.index()] {
            Node::Join(arms) => arms.clone(),
            Node::Root(_) | Node::Step { .. } => vec![node],
        }
    }

    /// The parent and the last step of a node that is one step below others.
    pub(crate) fn last(&self, node: PlaceId) -> Option<(PlaceId, S)> {
        match &self.nodes[node.index()] {
            Node::Step { parent, step } => Some((*parent, *step)),
            Node::Root(_) | Node::Join(_) => None,
        }
    }

    /// Whether the node stands for exactly one path.
    pub(crate) fn single(&self, node: PlaceId) -> bool {
        let mut at = node;
        loop {
            match &self.nodes[at.index()] {
                Node::Root(_) => return true,
                Node::Step { parent, .. } => at = *parent,
                Node::Join(_) => return false,
            }
        }
    }

    /// The roots and steps a path of `node` passes, each once.
    pub(crate) fn along(&self, node: PlaceId) -> Vec<PlaceId> {
        self.along_arms(self.arms(node))
    }

    /// The roots and steps the paths to each of `arms` pass, each once.
    fn along_arms(&self, arms: Vec<PlaceId>) -> Vec<PlaceId> {
        let mut found = arms;
        let mut kept = found.iter().copied().collect::<HashSet<_>>();
        let mut at = 0;
        while let Some(one) = found.get(at).copied() {
            at += 1;
            if let Node::Step { parent, .. } = &self.nodes[one.index()] {
                found.extend(
                    self.arms(*parent)
                        .into_iter()
                        .filter(|above| kept.insert(*above)),
                );
            }
        }
        found
    }

    /// The steps down from the root of `node`'s paths, which start at one:
    /// at each point where none of them ends, the one that `follow` takes of
    /// the steps they take there, until one ends or `follow` takes none.
    pub(crate) fn descend(&self, node: PlaceId, follow: &dyn Fn(&[S]) -> Option<S>) -> Vec<S> {
        let mut below: HashMap<PlaceId, Vec<(S, PlaceId)>> = HashMap::new();
        let mut reached = Vec::new();
        for one in self.along(node) {
            match &self.nodes[one.index()] {
                Node::Root(_) => reached.push(one),
                Node::Step { parent, step } => {
                    for above in self.arms(*parent) {
                        below.entry(above).or_default().push((*step, one));
                    }
                }
                Node::Join(_) => {}
            }
        }
        let ends = self.arms(node).into_iter().collect::<HashSet<_>>();
        let mut path = Vec::new();
        while !reached.iter().any(|one| ends.contains(one)) {
            let next = reached
                .iter()
                .flat_map(|one| below.get(one).into_iter().flatten())
                .copied()
                .collect::<Vec<_>>();
            let mut kept = HashSet::new();
            let steps = next
                .iter()
                .map(|(step, _)| *step)
                .filter(|step| kept.insert(*step))
                .collect::<Vec<_>>();
            let Some(step) = follow(&steps) else {
                break;
            };
            path.push(step);
            let mut kept = HashSet::new();
            reached = next
                .into_iter()
                .filter(|(one, below)| *one == step && kept.insert(*below))
                .map(|(_, below)| below)
                .collect();
        }
        path
    }

    /// The distinct paths of the node; `None` where they are more than
    /// `most`, found without listing them.
    pub(crate) fn distinct(&self, node: PlaceId, most: usize) -> Option<HashSet<(R, Vec<S>)>> {
        type Paths<R, S> = Option<Rc<HashSet<(R, Vec<S>)>>>;
        type Known<R, S> = HashMap<PlaceId, Paths<R, S>>;
        // A step keeps its parent's paths apart, so a node above that has
        // more than `most` has them below too.
        fn found<R: Copy + Eq + Hash, S: Copy + Eq + Hash>(
            graph: &PlaceGraph<R, S>,
            node: PlaceId,
            most: usize,
            known: &mut Known<R, S>,
        ) -> Paths<R, S> {
            if let Some(done) = known.get(&node) {
                return done.clone();
            }
            let paths = match &graph.nodes[node.index()] {
                Node::Root(root) => Some(HashSet::from([(*root, Vec::new())])),
                Node::Step { parent, step } => found(graph, *parent, most, known).map(|above| {
                    above
                        .iter()
                        .map(|(root, path)| {
                            let mut path = path.clone();
                            path.push(*step);
                            (*root, path)
                        })
                        .collect()
                }),
                Node::Join(arms) => {
                    let mut all = Some(HashSet::new());
                    for arm in arms {
                        let more = found(graph, *arm, most, known);
                        all = all.zip(more).and_then(|(mut all, more)| {
                            all.extend(more.iter().cloned());
                            (all.len() <= most).then_some(all)
                        });
                        if all.is_none() {
                            break;
                        }
                    }
                    all
                }
            };
            let paths = paths.filter(|paths| paths.len() <= most).map(Rc::new);
            known.insert(node, paths.clone());
            paths
        }
        found(self, node, most, &mut HashMap::new()).map(|paths| (*paths).clone())
    }

    /// The roots of the node's paths, each once.
    pub(crate) fn roots(&self, node: PlaceId) -> Vec<R> {
        self.along(node)
            .into_iter()
            .filter_map(|one| match &self.nodes[one.index()] {
                Node::Root(root) => Some(*root),
                Node::Step { .. } | Node::Join(_) => None,
            })
            .collect()
    }

    /// What the paths of `node` below each of their roots have in common,
    /// `kind` giving a step's kind, or `None` for a step no prefix includes.
    ///
    /// One walk from each root passes the nodes at each position once, so no
    /// path is listed.
    pub(crate) fn shared<K: Eq>(
        &self,
        node: PlaceId,
        kind: impl Fn(S) -> Option<K>,
    ) -> Vec<Shared<R, S>> {
        let along = self.along(node);
        let ends = self.arms(node).into_iter().collect::<HashSet<_>>();
        let mut below: HashMap<PlaceId, Vec<(PlaceId, S)>> = HashMap::new();
        for one in &along {
            if let Some((parent, step)) = self.last(*one) {
                for above in self.arms(parent) {
                    below.entry(above).or_default().push((*one, step));
                }
            }
        }
        let from = |start: PlaceId, root: R| {
            let mut at = vec![start];
            let mut steps = Vec::new();
            loop {
                #[cfg(test)]
                counted::pass(at.len());
                let mut next = Vec::new();
                let mut met = HashSet::new();
                let mut taken = Vec::new();
                let mut given = HashSet::new();
                for (one, step) in at.iter().filter_map(|one| below.get(one)).flatten() {
                    if met.insert(*one) {
                        next.push(*one);
                    }
                    if given.insert(*step) {
                        taken.push(*step);
                    }
                }
                let ended = at.iter().any(|one| ends.contains(one));
                let mut kinds = taken.iter().map(|step| kind(*step));
                let first = kinds.next().flatten();
                if ended || first.is_none() || kinds.any(|other| other != first) {
                    return Shared {
                        root,
                        steps,
                        whole: next.is_empty(),
                    };
                }
                steps.push(taken);
                at = next;
            }
        };
        along
            .iter()
            .filter_map(|one| match &self.nodes[one.index()] {
                Node::Root(root) => Some(from(*one, *root)),
                Node::Step { .. } | Node::Join(_) => None,
            })
            .collect()
    }

    /// How many nodes the graph has.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    /// The steps along `node`'s paths, each node's once.
    pub(crate) fn steps_along(&self, node: PlaceId) -> Vec<S> {
        self.along(node)
            .into_iter()
            .filter_map(|one| self.last(one).map(|(_, step)| step))
            .collect()
    }

    /// The node of the same paths with every root and step replaced. A join's
    /// arms that become alike are one, in first-seen order.
    pub(crate) fn map(
        &mut self,
        node: PlaceId,
        root: &dyn Fn(R) -> R,
        step: &dyn Fn(S) -> S,
    ) -> PlaceId {
        fn build<R: Copy + Eq + Hash, S: Copy + Eq + Hash>(
            graph: &mut PlaceGraph<R, S>,
            node: PlaceId,
            root: &dyn Fn(R) -> R,
            step: &dyn Fn(S) -> S,
            built: &mut HashMap<PlaceId, PlaceId>,
        ) -> PlaceId {
            if let Some(done) = built.get(&node) {
                return *done;
            }
            let done = match graph.nodes[node.index()].clone() {
                Node::Root(one) => graph.root(root(one)),
                Node::Step { parent, step: one } => {
                    let parent = build(graph, parent, root, step, built);
                    graph.step(parent, step(one))
                }
                Node::Join(arms) => {
                    let arms = arms
                        .into_iter()
                        .map(|arm| build(graph, arm, root, step, built))
                        .collect::<Vec<_>>();
                    graph.join(arms).unwrap_or(node)
                }
            };
            built.insert(node, done);
            done
        }
        build(self, node, root, step, &mut HashMap::new())
    }

    /// The node of the paths that end before their first step `ends` holds
    /// of, or where they end already.
    pub(crate) fn above(&mut self, node: PlaceId, ends: &dyn Fn(S) -> bool) -> PlaceId {
        /// The paths no step ended yet, and the ones that ended.
        type Cut = (Option<PlaceId>, Option<PlaceId>);
        fn cut<R: Copy + Eq + Hash, S: Copy + Eq + Hash>(
            graph: &mut PlaceGraph<R, S>,
            node: PlaceId,
            ends: &dyn Fn(S) -> bool,
            met: &mut HashMap<PlaceId, Cut>,
        ) -> Cut {
            if let Some(done) = met.get(&node) {
                return *done;
            }
            let done = match graph.nodes[node.index()].clone() {
                Node::Root(_) => (Some(node), None),
                Node::Step { parent, step } => {
                    let (open, closed) = cut(graph, parent, ends, met);
                    match open {
                        Some(open) if ends(step) => {
                            (None, graph.join(closed.into_iter().chain([open])))
                        }
                        open => (open.map(|open| graph.step(open, step)), closed),
                    }
                }
                Node::Join(arms) => {
                    let (mut open, mut closed) = (Vec::new(), Vec::new());
                    for arm in arms {
                        let (one, other) = cut(graph, arm, ends, met);
                        open.extend(one);
                        closed.extend(other);
                    }
                    (graph.join(open), graph.join(closed))
                }
            };
            met.insert(node, done);
            done
        }
        let (open, closed) = cut(self, node, ends, &mut HashMap::new());
        self.join(closed.into_iter().chain(open)).unwrap_or(node)
    }

    /// Every path of the node, from its root: the arms of a join in their
    /// order, and below a step its parent's order, which is the order in
    /// which joining and extending lists of paths leaves them.
    pub(crate) fn paths(&self, node: PlaceId) -> Vec<(R, Vec<S>)> {
        let mut paths = Vec::new();
        for arm in self.arms(node) {
            match &self.nodes[arm.index()] {
                Node::Root(root) => paths.push((*root, Vec::new())),
                Node::Step { parent, step } => {
                    paths.extend(self.paths(*parent).into_iter().map(|(root, mut path)| {
                        path.push(*step);
                        (root, path)
                    }));
                }
                Node::Join(_) => {}
            }
        }
        paths
    }

    /// Paths of the node that together pass every step from one node to the
    /// next below it: for each such pair, the first path in [`Self::paths`]'s
    /// order that passes it, at most one for a pair. What a path gives by a
    /// walk of its steps that depends only on the node it is at, the whole
    /// set gives, and the first path to give it is one of these.
    pub(crate) fn covering(&self, node: PlaceId) -> Vec<OrderedSteps<R, S>> {
        self.covering_within(node, &|_| true)
    }

    /// [`Self::covering`] of the node's paths below `root` alone: they pass
    /// every step those paths pass, the steps shared with paths below other
    /// roots included.
    pub(crate) fn covering_below(&self, node: PlaceId, root: R) -> Vec<OrderedSteps<R, S>> {
        let mut reached = Vec::new();
        let mut below: HashMap<PlaceId, Vec<PlaceId>> = HashMap::new();
        for one in self.along(node) {
            match &self.nodes[one.index()] {
                Node::Root(at) if *at == root => reached.push(one),
                Node::Step { parent, .. } => {
                    for above in self.arms(*parent) {
                        below.entry(above).or_default().push(one);
                    }
                }
                Node::Root(_) | Node::Join(_) => {}
            }
        }
        let mut within = HashSet::new();
        while let Some(one) = reached.pop() {
            if within.insert(one) {
                reached.extend(below.get(&one).into_iter().flatten());
            }
        }
        self.covering_within(node, &|one| within.contains(&one))
    }

    /// [`Self::covering`] of the paths that pass only nodes `within` holds
    /// of; each such node but a root has one above it.
    fn covering_within(
        &self,
        node: PlaceId,
        within: &dyn Fn(PlaceId) -> bool,
    ) -> Vec<OrderedSteps<R, S>> {
        /// The paths with their steps from the root and their order from it.
        fn below<R: Copy + Eq + Hash, S: Copy + Eq + Hash>(
            graph: &PlaceGraph<R, S>,
            nodes: &[PlaceId],
            first: bool,
            within: &dyn Fn(PlaceId) -> bool,
            seen: &mut HashSet<PlaceId>,
        ) -> Vec<OrderedSteps<R, S>> {
            let mut found = Vec::new();
            for (at, node) in (0..).zip(nodes).filter(|(_, node)| within(**node)) {
                let again = !seen.insert(*node);
                let mut paths = match &graph.nodes[node.index()] {
                    Node::Root(root) => vec![OrderedSteps {
                        root: *root,
                        steps: Vec::new(),
                        order: Vec::new(),
                    }],
                    Node::Step { parent, step } => {
                        let mut paths = below(graph, &graph.arms(*parent), again, within, seen);
                        for path in &mut paths {
                            path.steps.push(*step);
                        }
                        paths
                    }
                    Node::Join(_) => Vec::new(),
                };
                for path in &mut paths {
                    path.order.push(at);
                }
                found.extend(paths);
                if first {
                    found.truncate(1);
                    break;
                }
            }
            found
        }
        let mut paths = below(self, &self.arms(node), false, within, &mut HashSet::new());
        for path in &mut paths {
            path.order.reverse();
        }
        paths
    }

    /// What a reading of each path of the node from its root ends in, each
    /// value once: `root` reads the root and `step` one step below a value.
    pub(crate) fn ends<T: Copy + Eq + Hash>(
        &self,
        node: PlaceId,
        root: &dyn Fn(R) -> T,
        step: &dyn Fn(T, S) -> T,
    ) -> Vec<T> {
        self.read(node, root, step, &mut HashMap::new()).to_vec()
    }

    fn read<T: Copy + Eq + Hash>(
        &self,
        node: PlaceId,
        root: &dyn Fn(R) -> T,
        step: &dyn Fn(T, S) -> T,
        met: &mut HashMap<PlaceId, Rc<[T]>>,
    ) -> Rc<[T]> {
        if let Some(done) = met.get(&node) {
            return Rc::clone(done);
        }
        let mut kept = HashSet::new();
        let found = match &self.nodes[node.index()] {
            Node::Root(one) => vec![root(*one)],
            Node::Step { parent, step: one } => self
                .read(*parent, root, step, met)
                .iter()
                .map(|above| step(*above, *one))
                .filter(|value| kept.insert(*value))
                .collect(),
            Node::Join(arms) => {
                let mut found = Vec::new();
                for arm in arms {
                    found.extend(
                        self.read(*arm, root, step, met)
                            .iter()
                            .copied()
                            .filter(|value| kept.insert(*value)),
                    );
                }
                found
            }
        };
        let found = Rc::<[T]>::from(found);
        met.insert(node, Rc::clone(&found));
        found
    }

    /// The first path of the node, in the order of [`Self::paths`], whose
    /// reading as in [`Self::ends`] ends in a value `asked` holds of.
    pub(crate) fn first_ending<T: Copy + Eq + Hash>(
        &self,
        node: PlaceId,
        root: &dyn Fn(R) -> T,
        step: &dyn Fn(T, S) -> T,
        asked: &dyn Fn(T) -> bool,
    ) -> Option<OrderedSteps<R, S>> {
        let mut met = HashMap::new();
        let mut leading = self
            .read(node, root, step, &mut met)
            .iter()
            .copied()
            .filter(|value| asked(*value))
            .collect::<HashSet<_>>();
        let (mut arms, mut steps, mut order) = (self.arms(node), Vec::new(), Vec::new());
        // From the end up, the first node that some path reaches with a value
        // that leads to an asked one is the first such path's.
        loop {
            let (at, arm) = (0..).zip(&arms).find(|(_, arm)| {
                self.read(**arm, root, step, &mut met)
                    .iter()
                    .any(|value| leading.contains(value))
            })?;
            order.push(at);
            match &self.nodes[arm.index()] {
                Node::Root(root) => {
                    steps.reverse();
                    return Some(OrderedSteps {
                        root: *root,
                        steps,
                        order,
                    });
                }
                Node::Step { parent, step: one } => {
                    steps.push(*one);
                    leading = self
                        .read(*parent, root, step, &mut met)
                        .iter()
                        .copied()
                        .filter(|above| leading.contains(&step(*above, *one)))
                        .collect();
                    arms = self.arms(*parent);
                }
                Node::Join(_) => return None,
            }
        }
    }

    /// The node of the paths, in the order of [`Self::paths`], whose reading as
    /// in [`Self::ends`] ends in a value `asked` holds of. A node is built once
    /// for each set of values asked of its paths, so a reading by which few
    /// values meet at one node keeps the size of the graph.
    pub(crate) fn ending_in<T: Copy + Eq + Hash>(
        &mut self,
        node: PlaceId,
        root: &dyn Fn(R) -> T,
        step: &dyn Fn(T, S) -> T,
        asked: &dyn Fn(T) -> bool,
    ) -> Option<PlaceId> {
        struct Reading<'r, R, S, T> {
            root: &'r dyn Fn(R) -> T,
            step: &'r dyn Fn(T, S) -> T,
            met: HashMap<PlaceId, Rc<[T]>>,
            built: HashMap<(PlaceId, Vec<T>), Option<PlaceId>>,
        }
        fn build<R: Copy + Eq + Hash, S: Copy + Eq + Hash, T: Copy + Eq + Hash>(
            graph: &mut PlaceGraph<R, S>,
            node: PlaceId,
            asked: &dyn Fn(T) -> bool,
            reading: &mut Reading<'_, R, S, T>,
        ) -> Option<PlaceId> {
            let values = graph.read(node, reading.root, reading.step, &mut reading.met);
            let wanted = values.iter().copied().filter(|value| asked(*value));
            let wanted = wanted.collect::<Vec<_>>();
            if wanted.is_empty() {
                return None;
            }
            if wanted.len() == values.len() {
                return Some(node);
            }
            let key = (node, wanted);
            if let Some(done) = reading.built.get(&key) {
                return *done;
            }
            let asked = |value: T| key.1.contains(&value);
            let done = match graph.nodes[node.index()].clone() {
                Node::Root(_) => Some(node),
                Node::Step { parent, step: one } => {
                    let step = reading.step;
                    build(graph, parent, &|above| asked(step(above, one)), reading)
                        .map(|parent| graph.step(parent, one))
                }
                Node::Join(arms) => {
                    let arms = arms
                        .into_iter()
                        .filter_map(|arm| build(graph, arm, &asked, reading))
                        .collect::<Vec<_>>();
                    graph.join(arms)
                }
            };
            reading.built.insert(key, done);
            done
        }
        build(
            self,
            node,
            asked,
            &mut Reading {
                root,
                step,
                met: HashMap::new(),
                built: HashMap::new(),
            },
        )
    }

    /// The nodes of `along` one step below each of its nodes.
    fn below(&self, along: &[PlaceId]) -> HashMap<PlaceId, Vec<PlaceId>> {
        let mut below: HashMap<PlaceId, Vec<PlaceId>> = HashMap::new();
        for one in along {
            if let Some((parent, _)) = self.last(*one) {
                for above in self.arms(parent) {
                    below.entry(above).or_default().push(*one);
                }
            }
        }
        below
    }

    /// Whether each path of `left` below a root `judge` asks about meets some
    /// path of `right`, and how many pairs of nodes the answer compared.
    ///
    /// A node of `left` that lies on `right`'s paths, or below a node some of
    /// them end at, is answered at once, so a set asked beside one that
    /// extends it costs one pass of both graphs. Elsewhere the walk goes down
    /// `left` from the roots with the nodes of `right` that no step has
    /// separated yet, and takes each node with one such set once. Each time
    /// costs the steps below that node with the steps below those. The sets a
    /// node is reached with are no more than the paths to it, so the walk
    /// never compares more than the listed paths would; and they are one for
    /// each node where what `right` still admits there does not depend on the
    /// choices made above. They grow with the paths only where several paths
    /// of `right` each fix other choices far above: whether such paths admit
    /// every choice is the question whether a formula in disjunctive normal
    /// form always holds, which no known walk answers in the graph's size.
    pub(crate) fn each_meets<M: Meets<Root = R, Step = S>>(
        &self,
        judge: &M,
        left: PlaceId,
        right: PlaceId,
    ) -> (bool, usize) {
        let mut compared = 0;
        let rights = self.along(right);
        let right_ends = self.arms(right).into_iter().collect::<HashSet<_>>();
        let on_right = rights.iter().copied().collect::<HashSet<_>>();
        let mut answered = HashMap::new();
        let open = self
            .arms(left)
            .into_iter()
            .filter(|end| {
                let (itself, below) = self.answered(judge, *end, &right_ends, &mut answered);
                !(below || itself && on_right.contains(end))
            })
            .collect::<Vec<_>>();
        compared += answered.len() + rights.len();
        let lefts = self.along_arms(open.clone());
        let left_ends = open.into_iter().collect::<HashSet<_>>();
        let (left_below, right_below) = (self.below(&lefts), self.below(&rights));
        let root = |node: &PlaceId| match &self.nodes[node.index()] {
            Node::Root(root) => Some((*node, *root)),
            Node::Step { .. } | Node::Join(_) => None,
        };
        let right_roots = rights.iter().filter_map(root).collect::<Vec<_>>();
        let mut pending = Vec::new();
        for (at, asked) in lefts
            .iter()
            .filter_map(root)
            .filter(|(_, one)| judge.asks(*one))
        {
            compared += right_roots.len();
            let meeting = right_roots.iter();
            let meeting =
                meeting.filter_map(|(other, one)| Some((*other, judge.roots(asked, *one)?)));
            pending.push((at, meeting.collect::<Vec<_>>()));
        }
        let steps = |at: PlaceId,
                     ends: &HashSet<PlaceId>,
                     below: &HashMap<PlaceId, Vec<PlaceId>>| {
            let below = below.get(&at).into_iter().flatten();
            let below = below.filter_map(|one| self.last(*one).map(|(_, step)| Some((*one, step))));
            ends.contains(&at)
                .then_some(None)
                .into_iter()
                .chain(below)
                .collect::<Vec<_>>()
        };
        let mut taken = pending.iter().cloned().collect::<HashSet<_>>();
        while let Some((at, meeting)) = pending.pop() {
            if meeting.is_empty() {
                return (false, compared);
            }
            let beside = meeting
                .iter()
                .flat_map(|(one, state)| {
                    let steps = steps(*one, &right_ends, &right_below).into_iter();
                    steps.map(|step| (*state, step))
                })
                .collect::<Vec<_>>();
            for next in steps(at, &left_ends, &left_below) {
                let mut further = BTreeSet::new();
                let mut met = false;
                for (state, other) in &beside {
                    compared += 1;
                    match (
                        judge.next(
                            *state,
                            next.map(|(_, step)| step),
                            other.map(|(_, step)| step),
                        ),
                        other,
                    ) {
                        (Next::Meet, _) => {
                            met = true;
                            break;
                        }
                        (Next::Below(state), Some((below, _))) => {
                            further.insert((*below, state));
                        }
                        (Next::Apart | Next::Below(_), _) => {}
                    }
                }
                if met {
                    continue;
                }
                let Some((below, _)) = next else {
                    return (false, compared);
                };
                let below = (below, further.into_iter().collect::<Vec<_>>());
                if taken.insert(below.clone()) {
                    pending.push(below);
                }
            }
        }
        (true, compared)
    }

    /// Whether every path to `node` meets itself, and whether every one goes
    /// through a node of `ends` it meets itself down to.
    fn answered<M: Meets<Root = R, Step = S>>(
        &self,
        judge: &M,
        node: PlaceId,
        ends: &HashSet<PlaceId>,
        known: &mut HashMap<PlaceId, (bool, bool)>,
    ) -> (bool, bool) {
        if let Some(done) = known.get(&node) {
            return *done;
        }
        let (mut itself, mut below) = (true, false);
        if let Some((parent, step)) = self.last(node) {
            below = true;
            for above in self.arms(parent) {
                let (one, other) = self.answered(judge, above, ends, known);
                itself &= one;
                below &= other;
            }
            itself &= judge.itself(step);
        }
        let done = (itself, below || itself && ends.contains(&node));
        known.insert(node, done);
        done
    }

    /// Whether a path of `node` may have `steps` steps.
    pub(crate) fn fits(&self, node: PlaceId, steps: usize) -> bool {
        let (least, most) = self.lengths[node.index()];
        (least as usize..=most as usize).contains(&steps)
    }

    /// The pairs of nodes one step above `left` and `right`, each with which
    /// path is past the other's end there.
    fn before(&self, left: PlaceId, right: PlaceId, past: Past) -> Vec<(PlaceId, PlaceId, Past)> {
        let arms = |node: PlaceId| {
            self.last(node)
                .map(|(parent, _)| self.arms(parent))
                .unwrap_or_default()
        };
        match past {
            Past::Neither => {
                let rights = arms(right);
                arms(left)
                    .into_iter()
                    .flat_map(|one| rights.iter().map(move |other| (one, *other, past)))
                    .filter(|(one, other, _)| self.aligned(*one, *other))
                    .collect()
            }
            Past::Left => arms(left)
                .into_iter()
                .flat_map(|one| [(one, right, Past::Neither), (one, right, past)])
                .collect(),
            Past::Right => arms(right)
                .into_iter()
                .flat_map(|other| [(left, other, Past::Neither), (left, other, past)])
                .collect(),
        }
    }

    /// Whether a path of one node may be as long as a path of the other.
    fn aligned(&self, left: PlaceId, right: PlaceId) -> bool {
        let ((least, most), (low, high)) =
            (self.lengths[left.index()], self.lengths[right.index()]);
        least <= high && low <= most
    }
}

/// How two steps at one position stand, below positions that may select one
/// storage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Position {
    /// They provably select different storages.
    Apart,
    /// They are not proved to.
    Meet {
        /// They surely share storage.
        surely: bool,
        /// The next position is compared; otherwise nothing below aligns the
        /// two paths, or one step contains the other.
        on: bool,
        /// A ceiling left them undecided.
        over: bool,
    },
}

impl Position {
    /// One step, taken by both paths.
    pub(crate) const SAME: Self = Self::Meet {
        surely: true,
        on: true,
        over: false,
    };
}

/// What the paths of two nodes give together.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Stands {
    /// No position separates some pair of paths.
    pub(crate) overlap: bool,
    /// Some pair of paths surely meets.
    pub(crate) surely: bool,
    /// Some pair of paths that no position separates has a position a ceiling
    /// left undecided.
    pub(crate) over: bool,
}

impl Stands {
    fn or(&mut self, other: Self) {
        self.overlap |= other.overlap;
        self.surely |= other.surely;
        self.over |= other.over;
    }
}

/// The rules a walk of a graph reads.
pub(crate) trait Judge {
    type Root: Copy + Eq + Hash;
    type Step: Copy + Eq + Hash;
    type Failure;

    fn graph(&self) -> &PlaceGraph<Self::Root, Self::Step>;

    /// Whether a place of root `left` and one of root `right`, one of each
    /// side, may be one storage.
    fn shares(&self, left: Self::Root, right: Self::Root) -> bool;

    /// How `left`, a step of a left path, stands to `right`, the right path's
    /// at the same position.
    fn position(&mut self, left: Self::Step, right: Self::Step) -> Result<Position, Self::Failure>;

    /// [`Self::position`] of the last steps of the nodes `left` and `right`,
    /// for a judge that reads more of a step than itself.
    fn at(
        &mut self,
        left: (PlaceId, Self::Step),
        right: (PlaceId, Self::Step),
    ) -> Result<Position, Self::Failure> {
        self.position(left.1, right.1)
    }
}

/// How the places of `left` stand to those of `right`: over every pair of
/// their paths, compared position by position until one separates them, one
/// stops the comparison or a path ends.
pub(crate) fn stands<J: Judge>(
    judge: &mut J,
    left: PlaceId,
    right: PlaceId,
) -> Result<Stands, J::Failure> {
    let graph = judge.graph();
    let (lefts, rights) = (graph.along(left), graph.along(right));
    let ends = |node: PlaceId| graph.arms(node).into_iter().collect::<HashSet<_>>();
    let (left_ends, right_ends) = (ends(left), ends(right));
    let mut walk = Walk {
        judge,
        met: HashMap::new(),
    };
    let mut found = Stands::default();
    for one in &lefts {
        for other in &rights {
            if !walk.judge.graph().aligned(*one, *other) {
                continue;
            }
            let (stands, on) = walk.meet(*one, *other)?;
            if !on || left_ends.contains(one) || right_ends.contains(other) {
                found.or(stands);
            }
        }
    }
    #[cfg(test)]
    counted::add(walk.met.len(), 0);
    Ok(found)
}

struct Walk<'j, J> {
    judge: &'j mut J,
    /// What each pair of nodes met so far gives.
    met: HashMap<(PlaceId, PlaceId), (Stands, bool)>,
}

impl<J: Judge> Walk<'_, J> {
    /// How the equally long paths that end at the roots or steps `left` and
    /// `right` stand, and whether a position below them is compared.
    fn meet(&mut self, left: PlaceId, right: PlaceId) -> Result<(Stands, bool), J::Failure> {
        if let Some(met) = self.met.get(&(left, right)) {
            return Ok(*met);
        }
        let met = self.met_at(left, right)?;
        self.met.insert((left, right), met);
        Ok(met)
    }

    fn met_at(&mut self, left: PlaceId, right: PlaceId) -> Result<(Stands, bool), J::Failure> {
        let graph = self.judge.graph();
        let (one, other) = match (&graph.nodes[left.index()], &graph.nodes[right.index()]) {
            (Node::Root(one), Node::Root(other)) => {
                let shared = self.judge.shares(*one, *other);
                let stands = Stands {
                    overlap: shared,
                    surely: shared,
                    over: false,
                };
                return Ok((stands, true));
            }
            (
                Node::Step {
                    parent: one,
                    step: left,
                },
                Node::Step {
                    parent: other,
                    step: right,
                },
            ) => ((graph.arms(*one), *left), (graph.arms(*other), *right)),
            _ => return Ok((Stands::default(), true)),
        };
        // A separation counts only below positions that may meet.
        let mut above = Stands::default();
        for left in &one.0 {
            for right in &other.0 {
                if !self.judge.graph().aligned(*left, *right) {
                    continue;
                }
                let (stands, on) = self.meet(*left, *right)?;
                if on {
                    above.or(stands);
                }
            }
        }
        if !above.overlap {
            return Ok((above, true));
        }
        Ok(match self.judge.at((left, one.1), (right, other.1))? {
            Position::Apart => (Stands::default(), true),
            Position::Meet { surely, on, over } => (
                Stands {
                    overlap: true,
                    surely: above.surely && surely,
                    over: above.over || over,
                },
                on,
            ),
        })
    }
}

/// What one more position makes of a pair of paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Next<T> {
    /// It separates them.
    Apart,
    /// They meet, whatever follows.
    Meet,
    /// The next position is compared, where both paths go on.
    Below(T),
}

/// The rules by which a path of one set meets one of another, step by step
/// from their roots.
pub(crate) trait Meets {
    type Root: Copy + Eq + Hash;
    type Step: Copy + Eq + Hash;
    type State: Copy + Ord + Hash + Default;

    /// Whether the left paths below `root` are asked about.
    fn asks(&self, root: Self::Root) -> bool;

    /// The state at two roots; `None` where they separate the paths below.
    fn roots(&self, left: Self::Root, right: Self::Root) -> Option<Self::State>;

    /// What the next step of each path makes of the pair, `None` for a path
    /// that has ended.
    fn next(
        &self,
        above: Self::State,
        left: Option<Self::Step>,
        right: Option<Self::Step>,
    ) -> Next<Self::State>;

    /// Whether a path meets itself at `step`, below a part it does.
    fn itself(&self, step: Self::Step) -> bool {
        self.next(Self::State::default(), Some(step), Some(step)) != Next::Apart
    }
}

/// What a reader keeps of two paths, step by step from their roots.
pub(crate) trait Fold {
    type Root: Copy + Eq + Hash;
    type Step: Copy + Eq + Hash;
    type State: Copy + Eq + Hash;

    /// The state at two roots; `None` where nothing below them matters.
    fn roots(&self, left: Self::Root, right: Self::Root) -> Option<Self::State>;

    /// The state below a step of each path at one position.
    fn both(&self, above: Self::State, left: Self::Step, right: Self::Step) -> Option<Self::State>;

    /// The state below a step of the left path past the right path's end.
    fn left_on(&self, above: Self::State, step: Self::Step) -> Option<Self::State>;

    /// The state below a step of the right path past the left path's end.
    fn right_on(&self, above: Self::State, step: Self::Step) -> Option<Self::State>;
}

/// What a reader that may ask a proof at a position keeps of two paths, step
/// by step from their roots: a [`Fold`] that names each step by its node, may
/// change the graph and may fail.
pub(crate) trait Inquiry {
    type Root: Copy + Eq + Hash;
    type Step: Copy + Eq + Hash;
    type State: Copy + Eq + Hash;
    type Failure;

    fn graph(&self) -> &PlaceGraph<Self::Root, Self::Step>;

    /// The state at two roots; `None` where nothing below them matters.
    fn roots(&mut self, left: Self::Root, right: Self::Root) -> Option<Self::State>;

    /// The state below the last steps of `left` and `right`, at one position.
    fn both(
        &mut self,
        above: Self::State,
        left: PlaceId,
        right: PlaceId,
    ) -> Result<Option<Self::State>, Self::Failure>;

    /// The state below the last step of `left`, past the right path's end.
    fn left_on(
        &mut self,
        above: Self::State,
        left: PlaceId,
    ) -> Result<Option<Self::State>, Self::Failure>;

    /// The state below the last step of `right`, past the left path's end.
    fn right_on(
        &mut self,
        above: Self::State,
        right: PlaceId,
    ) -> Result<Option<Self::State>, Self::Failure>;
}

/// The states the pairs of paths of two nodes end in, each once and in the
/// order the walk met them, each with one pair of paths that ends in it.
pub(crate) struct Ends<T> {
    finals: Vec<Point<T>>,
    /// Each state of each pair of nodes met, with where it was one step above.
    met: HashMap<(PlaceId, PlaceId, Past), Stepped<T>>,
}

type Stepped<T> = Rc<[(T, Option<Point<T>>)]>;

/// One position of a pair of paths, from their roots on.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Passed<T> {
    /// The nodes the two paths reach; one that has ended keeps its last.
    pub(crate) nodes: (PlaceId, PlaceId),
    /// The one path whose step it is, where the other has ended.
    pub(crate) only: Option<Side>,
    /// The state below it.
    pub(crate) state: T,
}

impl<T: Copy + Eq> Ends<T> {
    pub(crate) fn states(&self) -> impl Iterator<Item = T> {
        self.finals.iter().map(|end| end.state)
    }

    /// One pair of paths that ends in `state`, the first the walk met.
    pub(crate) fn pair(&self, state: T) -> Vec<Passed<T>> {
        let mut passed = Vec::new();
        let mut at = self.finals.iter().find(|end| end.state == state).copied();
        while let Some(Point {
            left,
            right,
            past,
            state,
        }) = at
        {
            passed.push(Passed {
                nodes: (left, right),
                only: match past {
                    Past::Neither => None,
                    Past::Left => Some(Side::Left),
                    Past::Right => Some(Side::Right),
                },
                state,
            });
            at = self
                .met
                .get(&(left, right, past))
                .and_then(|met| met.iter().find(|(met, _)| *met == state))
                .and_then(|(_, above)| *above);
        }
        passed.reverse();
        passed
    }
}

/// Every state some pair of paths of `left` and `right` ends in.
pub(crate) fn ends<I: Inquiry>(
    inquiry: &mut I,
    left: PlaceId,
    right: PlaceId,
) -> Result<Ends<I::State>, I::Failure> {
    fn states<I: Inquiry>(
        inquiry: &mut I,
        met: &mut HashMap<(PlaceId, PlaceId, Past), Stepped<I::State>>,
        at @ (left, right, past): (PlaceId, PlaceId, Past),
    ) -> Result<Stepped<I::State>, I::Failure> {
        if let Some(met) = met.get(&at) {
            return Ok(Rc::clone(met));
        }
        let mut found = Vec::new();
        let graph = inquiry.graph();
        let roots = match (&graph.nodes[left.index()], &graph.nodes[right.index()]) {
            (Node::Root(one), Node::Root(other)) if past == Past::Neither => Some((*one, *other)),
            _ => None,
        };
        if let Some((one, other)) = roots {
            found.extend(inquiry.roots(one, other).map(|state| (state, None)));
        } else {
            let mut above = Vec::new();
            let mut kept = HashSet::new();
            for before @ (left, right, past) in graph.before(left, right, past) {
                let states = states(inquiry, met, before)?;
                above.extend(states.iter().filter(|(state, _)| kept.insert(*state)).map(
                    |(state, _)| Point {
                        left,
                        right,
                        past,
                        state: *state,
                    },
                ));
            }
            let mut kept = HashSet::new();
            for point in above {
                let below = match past {
                    Past::Neither => inquiry.both(point.state, left, right)?,
                    Past::Left => inquiry.left_on(point.state, left)?,
                    Past::Right => inquiry.right_on(point.state, right)?,
                };
                found.extend(
                    below
                        .filter(|state| kept.insert(*state))
                        .map(|state| (state, Some(point))),
                );
            }
        }
        let found = Stepped::from(found);
        met.insert(at, Rc::clone(&found));
        Ok(found)
    }

    let (lefts, rights) = (inquiry.graph().arms(left), inquiry.graph().arms(right));
    let mut met = HashMap::new();
    let (mut finals, mut kept) = (Vec::new(), HashSet::new());
    for left in &lefts {
        for right in &rights {
            for past in [Past::Neither, Past::Left, Past::Right] {
                let states = states(inquiry, &mut met, (*left, *right, past))?;
                finals.extend(states.iter().filter(|(state, _)| kept.insert(*state)).map(
                    |(state, _)| Point {
                        left: *left,
                        right: *right,
                        past,
                        state: *state,
                    },
                ));
            }
        }
    }
    #[cfg(test)]
    counted::add(met.len(), 0);
    Ok(Ends { finals, met })
}

/// Which of the two paths a pair of nodes has walked past the other's end.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Past {
    Neither,
    Left,
    Right,
}

/// One of the two nodes compared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Side {
    Left,
    Right,
}

/// A path as the nodes from its root to its end, with its place in the order
/// of its node's paths: the arm taken at the end, then at each parent above.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Chain {
    pub(crate) nodes: Vec<PlaceId>,
    pub(crate) order: Vec<u32>,
}

/// Where a pair of paths stands: the two nodes, which path is past the
/// other's end, and the state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Point<T> {
    left: PlaceId,
    right: PlaceId,
    past: Past,
    state: T,
}

/// The states of each pair of nodes met.
type Met<T> = HashMap<(PlaceId, PlaceId, Past), Rc<[T]>>;

/// Two nodes under one [`Fold`].
pub(crate) struct Pairing<'g, F: Fold> {
    graph: &'g PlaceGraph<F::Root, F::Step>,
    fold: &'g F,
    left: PlaceId,
    right: PlaceId,
    met: Met<F::State>,
}

impl<'g, F: Fold> Pairing<'g, F> {
    pub(crate) fn new(
        graph: &'g PlaceGraph<F::Root, F::Step>,
        fold: &'g F,
        left: PlaceId,
        right: PlaceId,
    ) -> Self {
        Self {
            graph,
            fold,
            left,
            right,
            met: HashMap::new(),
        }
    }

    /// The pairs of nodes met so far.
    pub(crate) fn met(&self) -> usize {
        self.met.len()
    }

    fn step(&self, node: PlaceId) -> Option<(PlaceId, F::Step)> {
        self.graph.last(node)
    }

    fn above(&self, left: PlaceId, right: PlaceId, past: Past) -> Vec<(PlaceId, PlaceId, Past)> {
        self.graph.before(left, right, past)
    }

    /// The state one step below `state` at the two nodes.
    fn below(
        &self,
        state: F::State,
        left: PlaceId,
        right: PlaceId,
        past: Past,
    ) -> Option<F::State> {
        match past {
            Past::Neither => {
                let ((_, one), (_, other)) = (self.step(left)?, self.step(right)?);
                self.fold.both(state, one, other)
            }
            Past::Left => self.fold.left_on(state, self.step(left)?.1),
            Past::Right => self.fold.right_on(state, self.step(right)?.1),
        }
    }

    /// The states of the pairs of paths that end at the two nodes.
    fn states(&mut self, left: PlaceId, right: PlaceId, past: Past) -> Rc<[F::State]> {
        if let Some(met) = self.met.get(&(left, right, past)) {
            return Rc::clone(met);
        }
        let mut found = Vec::new();
        if past == Past::Neither
            && let (Node::Root(one), Node::Root(other)) = (
                &self.graph.nodes[left.index()],
                &self.graph.nodes[right.index()],
            )
        {
            found.extend(self.fold.roots(*one, *other));
        } else {
            let mut kept = HashSet::new();
            for (one, other, before) in self.above(left, right, past) {
                for state in self.states(one, other, before).iter() {
                    if let Some(state) = self.below(*state, left, right, past)
                        && kept.insert(state)
                    {
                        found.push(state);
                    }
                }
            }
        }
        let found = Rc::<[F::State]>::from(found);
        self.met.insert((left, right, past), Rc::clone(&found));
        found
    }

    fn finals(&mut self) -> Vec<Point<F::State>> {
        let mut finals = Vec::new();
        for left in self.graph.arms(self.left) {
            for right in self.graph.arms(self.right) {
                for past in [Past::Neither, Past::Left, Past::Right] {
                    finals.extend(self.states(left, right, past).iter().map(|state| Point {
                        left,
                        right,
                        past,
                        state: *state,
                    }));
                }
            }
        }
        finals
    }

    /// Every state some pair of paths ends in, each once.
    pub(crate) fn ends(&mut self) -> Vec<F::State> {
        let mut kept = HashSet::new();
        self.finals()
            .into_iter()
            .map(|point| point.state)
            .filter(|state| kept.insert(*state))
            .collect()
    }

    /// Gives `take` each path of `side` that ends, with some path of the
    /// other node, in a state `asked` holds of, in the order of the node's
    /// paths, until it breaks. With `fixed`, the other path is that one.
    pub(crate) fn chains(
        &mut self,
        side: Side,
        fixed: Option<&Chain>,
        asked: &dyn Fn(F::State) -> bool,
        take: &mut dyn FnMut(Chain) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let finals = self
            .finals()
            .into_iter()
            .filter(|point| asked(point.state))
            .filter(|point| {
                fixed.is_none_or(|fixed| fixed.nodes.last() == Some(&other(point, side)))
            })
            .map(|point| (point, fixed.map_or(0, |fixed| fixed.nodes.len())))
            .collect::<Vec<_>>();
        let ends = self.graph.arms(match side {
            Side::Left => self.left,
            Side::Right => self.right,
        });
        self.up(
            side,
            fixed,
            &ends,
            finals,
            &mut Vec::new(),
            &mut Vec::new(),
            take,
        )
    }

    /// One level of [`Self::chains`]: the nodes the path may be at, in order,
    /// and the points that lead to an asked end from there. A point's number
    /// counts the nodes of the fixed path down to it.
    #[allow(clippy::too_many_arguments)]
    fn up(
        &mut self,
        side: Side,
        fixed: Option<&Chain>,
        arms: &[PlaceId],
        points: Vec<(Point<F::State>, usize)>,
        nodes: &mut Vec<PlaceId>,
        order: &mut Vec<u32>,
        take: &mut dyn FnMut(Chain) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        let alone = match side {
            Side::Left => Past::Right,
            Side::Right => Past::Left,
        };
        for (at, arm) in arms.iter().enumerate() {
            let mut pending = points
                .iter()
                .filter(|(point, _)| own(point, side) == *arm)
                .copied()
                .collect::<Vec<_>>();
            let mut kept = pending.iter().copied().collect::<HashSet<_>>();
            // Steps of the other path past this one's end leave this node.
            let mut here = Vec::new();
            while let Some((point, count)) = pending.pop() {
                if point.past != alone {
                    here.push((point, count));
                    continue;
                }
                for above in self.leading(point, count, fixed, side, true) {
                    if kept.insert(above) {
                        pending.push(above);
                    }
                }
            }
            if here.is_empty() {
                continue;
            }
            nodes.push(*arm);
            order.push(u32::try_from(at).unwrap_or(u32::MAX));
            let flow = if let Some((parent, _)) = self.step(*arm) {
                let mut above = Vec::new();
                let mut kept = HashSet::new();
                for (point, count) in here {
                    above.extend(
                        self.leading(point, count, fixed, side, false)
                            .into_iter()
                            .filter(|one| kept.insert(*one)),
                    );
                }
                let arms = self.graph.arms(parent);
                self.up(side, fixed, &arms, above, nodes, order, take)
            } else {
                take(Chain {
                    nodes: nodes.iter().rev().copied().collect(),
                    order: order.clone(),
                })
            };
            nodes.pop();
            order.pop();
            flow?;
        }
        ControlFlow::Continue(())
    }

    /// The points one step above `point` that lead to it; `stays` where that
    /// step is the other path's alone.
    fn leading(
        &mut self,
        point: Point<F::State>,
        count: usize,
        fixed: Option<&Chain>,
        side: Side,
        stays: bool,
    ) -> Vec<(Point<F::State>, usize)> {
        let moves = stays || point.past == Past::Neither;
        let count = count - usize::from(moves && fixed.is_some());
        let mut leading = Vec::new();
        for (left, right, past) in self.above(point.left, point.right, point.past) {
            for state in self.states(left, right, past).iter() {
                let above = Point {
                    left,
                    right,
                    past,
                    state: *state,
                };
                if fixed.is_some_and(|fixed| {
                    count.checked_sub(1).and_then(|at| fixed.nodes.get(at))
                        != Some(&other(&above, side))
                }) {
                    continue;
                }
                if self.below(*state, point.left, point.right, point.past) == Some(point.state) {
                    leading.push((above, count));
                }
            }
        }
        leading
    }
}

fn own<T>(point: &Point<T>, side: Side) -> PlaceId {
    match side {
        Side::Left => point.left,
        Side::Right => point.right,
    }
}

fn other<T>(point: &Point<T>, side: Side) -> PlaceId {
    match side {
        Side::Left => point.right,
        Side::Right => point.left,
    }
}

/// How much was compared, which tests hold to the size of the graphs.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    use crate::semantic::kernel::tallies::{self, Tally};

    thread_local! {
        static PASSED: Cell<usize> = const { Cell::new(0) };
    }

    /// Counts `nodes` more nodes passed to find what paths share.
    pub(crate) fn pass(nodes: usize) {
        PASSED.with(|passed| passed.set(passed.get() + nodes));
    }

    /// The nodes passed since they were last taken.
    pub(crate) fn passed() -> usize {
        PASSED.with(Cell::take)
    }

    /// Counts, for the [`tallies::Counting`] this thread has joined, the
    /// pairs of nodes met, with the nodes passed to name a slice's elements
    /// in its base, and the problems posed to the derivation on whether two
    /// places meet.
    pub(crate) fn add(pairs: usize, problems: usize) {
        tallies::add_many(Tally::PlacePair, pairs);
        tallies::add_many(Tally::PlaceProblem, problems);
    }
}
