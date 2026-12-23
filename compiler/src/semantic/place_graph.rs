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

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// One node of a graph.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct PlaceId(u32);

impl PlaceId {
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
        let mut found = self.arms(node);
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
    pub(crate) fn shared<K: Eq>(&self, node: PlaceId, kind: impl Fn(S) -> Option<K>) -> Vec<Shared<R, S>> {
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

    /// Whether a path of `node` may have `steps` steps.
    pub(crate) fn fits(&self, node: PlaceId, steps: usize) -> bool {
        let (least, most) = self.lengths[node.index()];
        (least as usize..=most as usize).contains(&steps)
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

    /// Whether two places of `root`, one of each side, may be one storage.
    fn shares(&self, root: Self::Root) -> bool;

    /// How `left`, a step of a left path, stands to `right`, the right path's
    /// at the same position.
    fn position(&mut self, left: Self::Step, right: Self::Step) -> Result<Position, Self::Failure>;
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
                let shared = one == other && self.judge.shares(*one);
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
        Ok(match self.judge.position(one.1, other.1)? {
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

/// How much this thread compared, which tests hold to the size of the graphs.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    /// The pairs of nodes met, and the problems posed to the derivation on
    /// whether two places meet.
    #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
    pub(crate) struct Work {
        pub(crate) pairs: usize,
        pub(crate) problems: usize,
    }

    thread_local! {
        static WORK: Cell<Work> = const { Cell::new(Work { pairs: 0, problems: 0 }) };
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

    pub(crate) fn add(pairs: usize, problems: usize) {
        WORK.with(|work| {
            let Work {
                pairs: one,
                problems: other,
            } = work.get();
            work.set(Work {
                pairs: one + pairs,
                problems: other + problems,
            });
        });
    }

    /// The work since it was last taken.
    pub(crate) fn take() -> Work {
        WORK.with(Cell::take)
    }
}
