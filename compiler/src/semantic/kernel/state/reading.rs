//! What a read through a reference that may name one of several places gives
//! [STATE-3].
//!
//! The read asks for one place: the value of the reference that selects it,
//! the steps below, and the content of each root the place may lie in. It is
//! first traced back to the newest definition that may meet it. Where that is
//! a write through the same reference, the read gives a value defined as the
//! written one, whichever place was written, and no old value is read.
//! Otherwise it gives, for each arm of the selection, what the arm's place
//! holds. A reference whose every arm names one place selects nothing, and
//! its read is that place's.
//!
//! Reads along different paths are different values, and each is an atom of a
//! problem that opens the read [DER-2]. So the places are counted on the
//! graph before one is read, and the conditional values writes through
//! references left at them are counted as they are formed. Where either count
//! passes the ceiling on a problem's atoms, the value is one that puts every
//! problem that opens it over that ceiling, and the work stops there. The
//! counts are sets, so a place or a value reached along several arms counts
//! once and the order of the reads changes nothing. Where the trace back finds
//! a write for each arm of a selection, what it finds is counted in the same
//! way, one for each place the reads there ask for.

use std::collections::HashSet;
use std::rc::Rc;

use super::accesses::{AccessKind, Accessed};
use super::compare::{Meet, Overlap, above, compare, may_meet};
use super::graph::Def;
use super::table::never_holds;
use super::targets::{Asked, From, Head, Naming, Selector, Sought};
use super::types::Named;
use super::values::{Condition, Node, Path, Reading, Step, Taken, Unread, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRootId, IrValueId};
use crate::semantic::model::CheckedMeasure;
use crate::semantic::place_graph::PlaceId;

/// The content of each root a read reads, in root order; a named constant's
/// root holds one version at every point and has none here.
type Contents = Vec<(IrRootId, IrValueId)>;

/// One of the distinct values a definition formed through references names.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Formed {
    /// What a conditional value is asked for, before equal results become
    /// one.
    Conditional(Vec<Condition>, ValueId, ValueId),
    /// What a place holds that no such write left.
    Place(PlaceId),
    /// What a write left at the place a read of its reference asks for, in the
    /// contents the write gave.
    ReadBack(Reading),
}

/// The values one definition names, or that they are more than the ceiling.
#[derive(Clone, Debug)]
pub(super) enum Tally {
    Within(Rc<HashSet<Formed>>),
    Over,
}

impl Default for Tally {
    fn default() -> Self {
        Self::Within(Rc::default())
    }
}

impl Tally {
    fn of(formed: Formed) -> Self {
        Self::Within(Rc::new(HashSet::from([formed])))
    }

    pub(super) fn is_empty(&self) -> bool {
        matches!(self, Self::Within(formed) if formed.is_empty())
    }

    const fn is_over(&self) -> bool {
        matches!(self, Self::Over)
    }

    /// Adds `other`'s values, up to `most`.
    fn add(&mut self, other: &Self, most: usize) {
        let (Self::Within(formed), Self::Within(more)) = (&mut *self, other) else {
            *self = Self::Over;
            return;
        };
        if formed.is_empty() {
            *formed = Rc::clone(more);
        } else if !Rc::ptr_eq(formed, more) && !more.is_empty() {
            Rc::make_mut(formed).extend(more.iter().cloned());
        }
        if formed.len() > most {
            *self = Self::Over;
        }
    }
}

/// The values the definition being formed names.
#[derive(Clone, Default)]
pub(super) struct Collector {
    tally: Tally,
    /// Whether it is a write's through a reference that may name several
    /// places, whose conditional values count.
    through: bool,
}

/// What a read gives, with the values its definition names; no value where
/// some place it may read is not known.
#[derive(Clone)]
pub(super) struct Held {
    value: Option<ValueId>,
    tally: Tally,
}

/// Where the newest definition that may meet a read is.
#[derive(Clone, Debug)]
pub(super) enum Traced {
    /// Nothing says more of what the read finds in these contents.
    At(Contents),
    /// `value` was written to the place the read reads, whichever it is, and
    /// these contents hold it. Where the write differs between the arms of
    /// selections, `tally` names what each left.
    Written {
        contents: Contents,
        value: ValueId,
        tally: Tally,
    },
    /// The same, but of more writes and places than a problem holds atoms.
    Over(Contents),
}

impl Traced {
    /// Whether both find one definition, or nothing, in the same contents.
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::At(one), Self::At(two)) | (Self::Over(one), Self::Over(two)) => one == two,
            (
                Self::Written {
                    contents, value, ..
                },
                Self::Written {
                    contents: others,
                    value: other,
                    ..
                },
            ) => value == other && contents == others,
            _ => false,
        }
    }
}

/// One step back from the contents a read reads.
enum Back {
    /// The newest of them hold there what these do.
    Older(Contents),
    Ends(Traced),
}

/// Under which conditions two steps are taken to meet.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Conditions {
    Any,
    /// Every one but those that hold in no state.
    Possible,
    /// A broken variant that the state's tests must catch.
    #[cfg(test)]
    None,
}

/// How the state's tests change what a read does.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Trial {
    /// Reads and writes every place by itself, with no read back, no arm left
    /// out and nothing counted.
    pub(crate) lists: bool,
    /// Keeps a conditional or joined value whose inputs are one value.
    pub(crate) unmerged: bool,
    /// Leaves out an arm of a write that meets the path only under a
    /// condition.
    pub(crate) leaves_out_open: bool,
    /// Reads back across a write that meets the read only under a condition.
    pub(crate) crosses_open: bool,
    /// Forms every input of a join, however many values they name.
    pub(crate) forms_all: bool,
}

impl Asked {
    fn reading(&self, contents: Contents) -> Reading {
        Reading {
            reference: self.reference,
            path: self.path.clone(),
            contents,
        }
    }
}

impl State<'_> {
    /// Whether each place is read and written by itself, as the state's tests
    /// ask.
    pub(super) const fn lists(&self) -> bool {
        #[cfg(test)]
        {
            self.trial.lists
        }
        #[cfg(not(test))]
        {
            false
        }
    }

    /// Whether a conditional or joined value whose inputs are one value is that
    /// value: it is, but where the state's tests count what is formed.
    pub(super) const fn merges(&self) -> bool {
        #[cfg(test)]
        {
            !self.trial.unmerged
        }
        #[cfg(not(test))]
        {
            true
        }
    }

    /// The most values any definition formed so far names; `None` where one
    /// names more than the ceiling.
    #[cfg(test)]
    pub(crate) fn most_counted(&self) -> Option<usize> {
        let mut most = 0;
        for tally in self
            .tallies
            .values()
            .chain(self.reads.values().map(|held| &held.tally))
        {
            match tally {
                Tally::Within(formed) => most = most.max(formed.len()),
                Tally::Over => return None,
            }
        }
        Some(most)
    }

    /// The conditions under which an arm of a write is taken to meet the path
    /// asked for, which lies above some written place where `above` says so.
    pub(super) const fn pruned_by(&self, above: bool) -> Conditions {
        #[cfg(test)]
        {
            if self.trial.leaves_out_open {
                return Conditions::None;
            }
        }
        if above {
            Conditions::Any
        } else {
            Conditions::Possible
        }
    }

    /// The conditions under which a definition is taken to meet a read traced
    /// back to it.
    const fn crossed_by(&self) -> Conditions {
        #[cfg(test)]
        {
            if self.trial.crosses_open {
                return Conditions::None;
            }
        }
        Conditions::Possible
    }

    /// The most values one definition names.
    const fn most(&self) -> usize {
        if self.lists() {
            usize::MAX
        } else {
            self.ceiling
        }
    }

    /// Begins to count the values a content's definition names at one path.
    pub(super) fn begin_counting(&mut self) {
        self.collecting.push(Collector::default());
    }

    /// The values counted since [`Self::begin_counting`].
    pub(super) fn end_counting(&mut self) -> Tally {
        self.collecting.pop().unwrap_or_default().tally
    }

    /// Counts the conditional values the definition forms from now on.
    pub(super) fn count_conditions(&mut self) {
        if let Some(collector) = self.collecting.last_mut() {
            collector.through = true;
        }
    }

    /// Whether the definition being formed names more values than a problem
    /// holds atoms [DER-2].
    pub(super) fn over(&self) -> bool {
        self.collecting
            .last()
            .is_some_and(|collector| collector.tally.is_over())
    }

    fn count(&mut self, tally: &Tally) {
        let most = self.most();
        if let Some(collector) = self.collecting.last_mut() {
            collector.tally.add(tally, most);
        }
    }

    /// [`Self::leaf`] for the definition being formed, which names the values
    /// this one's does.
    pub(super) fn counted_leaf(
        &mut self,
        content: IrValueId,
        path: Path,
    ) -> Result<ValueId, StateFailure> {
        let value = self.leaf(content, path.clone())?;
        if let Some(tally) = self.tallies.get(&(content, path)).cloned() {
            self.count(&tally);
        }
        Ok(value)
    }

    /// [`Self::cond`] for the definition being formed, counted where the
    /// definition is a write's through references. A condition that holds in
    /// no state adds no value.
    pub(super) fn conditional(
        &mut self,
        conditions: Vec<Condition>,
        then: ValueId,
        otherwise: ValueId,
    ) -> ValueId {
        if !conditions.is_empty()
            && self
                .collecting
                .last()
                .is_some_and(|collector| collector.through)
            && !conditions
                .iter()
                .any(|condition| never_holds(&self.values, condition))
        {
            self.count(&Tally::of(Formed::Conditional(
                conditions.clone(),
                then,
                otherwise,
            )));
        }
        self.cond(conditions, then, otherwise)
    }

    /// The value `content` holds at `path` where its own definition gives
    /// `value`, with the values the definition names: none where it names the
    /// content's part whole.
    pub(super) fn settle_leaf(
        &mut self,
        content: IrValueId,
        path: &[Step],
        value: Option<ValueId>,
        tally: Tally,
    ) -> (ValueId, Tally) {
        let Some(value) = value.filter(|value| {
            !tally.is_over()
                || self.names_whole(*value, content)
                || matches!(self.node(*value), Node::OverCeiling(_))
        }) else {
            let over = self.values.intern(Node::OverCeiling(Unread::Leaf {
                content,
                path: path.to_vec(),
            }));
            return (over, Tally::Over);
        };
        if self.names_whole(value, content) {
            return (value, Tally::default());
        }
        (value, tally)
    }

    fn names_whole(&self, value: ValueId, content: IrValueId) -> bool {
        matches!(
            self.node(value),
            Node::Leaf { content: own, .. } | Node::Fresh { content: own, .. } | Node::Header { content: own, .. }
                if *own == content
        )
    }

    /// Whether some place of `left` may meet one of `right`, each condition
    /// taken as `conditions` says.
    pub(super) fn meets(&mut self, left: PlaceId, right: PlaceId, conditions: Conditions) -> bool {
        let key = (left, right, conditions);
        if let Some(meets) = self.met.get(&key) {
            return *meets;
        }
        let Self { places, values, .. } = self;
        let meets = may_meet(places, left, right, &|condition| match conditions {
            Conditions::Any => false,
            Conditions::Possible => never_holds(values, condition),
            #[cfg(test)]
            Conditions::None => true,
        });
        self.met.insert(key, meets);
        meets
    }

    /// Whether `path` below `root` lies above some place of `nodes`.
    pub(super) fn lies_above(&mut self, root: IrRootId, path: &[Step], nodes: &[PlaceId]) -> bool {
        nodes
            .iter()
            .any(|node| above(&mut self.places, root, path, *node))
    }

    /// The distinct places of `node`, each as the node that stands for it
    /// alone; `None` where they are more than a problem holds atoms.
    fn distinct_places(&mut self, node: PlaceId) -> Option<Rc<Vec<PlaceId>>> {
        if let Some(known) = self.distinct.get(&node) {
            return known.clone();
        }
        let found = if let Some((parent, step)) = self.places.last(node) {
            self.distinct_places(parent).map(|parents| {
                parents
                    .iter()
                    .map(|parent| self.places.step(*parent, step))
                    .collect()
            })
        } else {
            match self.places.arms(node).as_slice() {
                [root] => Some(vec![*root]),
                arms => self.distinct_of(arms),
            }
        };
        let found = found.map(Rc::new);
        self.distinct.insert(node, found.clone());
        found
    }

    fn distinct_of(&mut self, arms: &[PlaceId]) -> Option<Vec<PlaceId>> {
        let mut found = Vec::new();
        let mut kept = HashSet::new();
        for arm in arms {
            found.extend(
                self.distinct_places(*arm)?
                    .iter()
                    .copied()
                    .filter(|place| kept.insert(*place)),
            );
            if found.len() > self.ceiling {
                return None;
            }
        }
        Some(found)
    }

    /// The value at `below` the place `naming` names, as the place's root
    /// stands at `at`.
    pub(super) fn held(
        &mut self,
        naming: Naming,
        at: Point,
        below: &[Step],
    ) -> Result<Option<ValueId>, StateFailure> {
        Ok(self
            .held_with(naming, at, below)?
            .and_then(|held| held.value))
    }

    /// [`Self::held`] for the definition being formed, which names the values
    /// this one's does.
    pub(super) fn counted_held(
        &mut self,
        naming: Naming,
        at: Point,
        below: &[Step],
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(held) = self.held_with(naming, at, below)? else {
            return Ok(None);
        };
        self.count(&held.tally);
        Ok(held.value)
    }

    fn held_with(
        &mut self,
        mut naming: Naming,
        at: Point,
        below: &[Step],
    ) -> Result<Option<Held>, StateFailure> {
        naming.extend(below);
        match self.sought(&naming)? {
            None => Ok(None),
            Some(Sought::Place(target)) => {
                let Some(path) = self.target_path(&target)? else {
                    return Ok(None);
                };
                let value = self.value_at(at, target.0, &path)?;
                let tally = self
                    .content_at(target.0, at)
                    .and_then(|content| self.tallies.get(&(content, path)).cloned())
                    .unwrap_or_default();
                Ok(Some(Held { value, tally }))
            }
            Some(Sought::Several(asked)) => match self.contents_at(&asked, at) {
                Some(contents) => self.read(&asked, contents, None).map(Some),
                None => Ok(None),
            },
        }
    }

    /// The element a storage row takes from the window `naming` names, as the
    /// window's root stands at `at`. The last one depends on the window's own
    /// length, so what a write through the reference left is not read back.
    pub(super) fn taken(
        &mut self,
        naming: &Naming,
        at: Point,
        taken: Taken,
    ) -> Result<Option<ValueId>, StateFailure> {
        match self.sought(naming)? {
            None => Ok(None),
            Some(Sought::Place(target)) => {
                let (Some(content), Some(window)) =
                    (self.content_at(target.0, at), self.target_path(&target)?)
                else {
                    return Ok(None);
                };
                let path = self.element(content, window, taken)?;
                self.leaf(content, path).map(Some)
            }
            Some(Sought::Several(asked)) => match self.contents_at(&asked, at) {
                Some(contents) => Ok(self.read(&asked, contents, Some(taken))?.value),
                None => Ok(None),
            },
        }
    }

    /// The path of the element taken from `window` in `content`.
    fn element(
        &mut self,
        content: IrValueId,
        mut window: Path,
        taken: Taken,
    ) -> Result<Path, StateFailure> {
        let index = match taken {
            Taken::First => self.zero()?,
            Taken::At(index) => index,
            Taken::Last => {
                let length = self.length(content, &window)?;
                self.offset(length, -1)?
            }
        };
        window.push(Step::Index(index));
        Ok(window)
    }

    /// What the read `read`, the steps `path` further down, gives.
    pub(super) fn read_below(
        &mut self,
        read: Reading,
        path: &[Step],
    ) -> Result<ValueId, StateFailure> {
        let naming = Naming::below_reference(read.reference, read.path.iter().chain(path));
        let Some(Sought::Several(asked)) = self.sought(&naming)? else {
            return Err(StateFailure(format!(
                "the read {read:?} names no place at {path:?}"
            )));
        };
        self.read(&asked, read.contents, None)?
            .value
            .ok_or_else(|| {
                StateFailure(format!(
                    "the read {:?} has no value at {path:?}",
                    asked.path
                ))
            })
    }

    /// The content at `at` of each root a place of `asked` may lie in but the
    /// named constants'; `None` where one has none.
    fn contents_at(&self, asked: &Asked, at: Point) -> Option<Contents> {
        let mut contents = self
            .places
            .roots(asked.node)
            .into_iter()
            .filter(|root| self.constant_root(*root).is_none())
            .map(|root| self.content_at(root, at).map(|content| (root, content)))
            .collect::<Option<Contents>>()?;
        contents.sort_unstable_by_key(|(root, _)| root.0);
        Some(contents)
    }

    /// `contents` of the roots a place of `asked` may lie in.
    fn contents_of(&self, asked: &Asked, contents: &Contents) -> Contents {
        let roots = self.places.roots(asked.node);
        contents
            .iter()
            .filter(|(root, _)| roots.contains(root))
            .copied()
            .collect()
    }

    /// What the place `asked` asks for holds in `contents`, or the element
    /// `taken` from it.
    fn read(
        &mut self,
        asked: &Asked,
        contents: Contents,
        taken: Option<Taken>,
    ) -> Result<Held, StateFailure> {
        let key = (asked.reading(contents.clone()), taken);
        if let Some(held) = self.reads.get(&key) {
            return Ok(held.clone());
        }
        let held = self.read_anew(asked, contents, taken)?;
        self.reads.insert(key, held.clone());
        Ok(held)
    }

    fn read_anew(
        &mut self,
        asked: &Asked,
        contents: Contents,
        taken: Option<Taken>,
    ) -> Result<Held, StateFailure> {
        if taken.is_none() {
            if let Some((step @ Step::Measure(_), prefix)) = asked.path.split_last() {
                let measured = self
                    .types
                    .walk(asked.start, prefix, |value| self.values.named(value))?;
                if let Some(constant) = self.fixed_constant(Some(measured), step)? {
                    return Ok(Held {
                        value: Some(constant),
                        tally: Tally::default(),
                    });
                }
            }
            // One place however it is selected is read as itself: two reads of
            // one version along one path are one value [STATE-3].
            if !self.lists() && !self.places.single(asked.node) {
                match self.traced(asked, &contents)? {
                    Traced::Written {
                        contents,
                        value,
                        tally,
                    } => {
                        let value = self.values.intern(Node::ReadBack {
                            read: asked.reading(contents),
                            written: value,
                        });
                        self.values.note_named(value, asked.named)?;
                        return Ok(Held {
                            value: Some(value),
                            tally,
                        });
                    }
                    Traced::Over(contents) => return self.over_ceiling(asked, contents, None),
                    Traced::At(older) if older != contents => return self.read(asked, older, None),
                    Traced::At(_) => {}
                }
            }
        }
        if !self.lists() && self.distinct_places(asked.node).is_none() {
            return self.over_ceiling(asked, contents, taken);
        }
        self.read_arms(asked, contents, taken)
    }

    /// The value of a read that names more values than a problem holds atoms.
    fn over_ceiling(
        &mut self,
        asked: &Asked,
        contents: Contents,
        taken: Option<Taken>,
    ) -> Result<Held, StateFailure> {
        let read = asked.reading(contents);
        let (unread, named): (_, Named) = match taken {
            None => (Unread::Place(read), asked.named),
            Some(taken) => {
                let first = Step::Index(self.zero()?);
                let named = self
                    .types
                    .step(asked.named, &first, |value| self.values.named(value))?;
                (
                    Unread::Element {
                        window: read,
                        taken,
                        below: Vec::new(),
                    },
                    named,
                )
            }
        };
        let value = self.values.intern(Node::OverCeiling(unread));
        self.values.note_named(value, named)?;
        Ok(Held {
            value: Some(value),
            tally: Tally::Over,
        })
    }

    /// What the place each arm of the selection names holds, selected by arm.
    fn read_arms(
        &mut self,
        asked: &Asked,
        contents: Contents,
        taken: Option<Taken>,
    ) -> Result<Held, StateFailure> {
        let unknown = Held {
            value: None,
            tally: Tally::default(),
        };
        let Some(Head::Split { by, arms }) = self.head(&asked.naming)? else {
            return Ok(unknown);
        };
        let mut values = Vec::with_capacity(arms.len());
        let mut tally = Tally::default();
        for arm in arms {
            let held = match self.sought(&arm)? {
                None => return Ok(unknown),
                Some(Sought::Place(target))
                    if let Some(constant) = self.constant_root(target.0) =>
                {
                    let (None, Some(path)) = (taken, self.target_path(&target)?) else {
                        return Ok(unknown);
                    };
                    let version = self.named_constant(constant)?;
                    let place = self.places.path(target.0, &path);
                    Held {
                        value: Some(self.sub(version, path)?),
                        tally: Tally::of(Formed::Place(place)),
                    }
                }
                Some(Sought::Place(target)) => {
                    let content = contents
                        .iter()
                        .find(|(root, _)| *root == target.0)
                        .map(|(_, content)| *content);
                    let (Some(content), Some(mut path)) = (content, self.target_path(&target)?)
                    else {
                        return Ok(unknown);
                    };
                    if let Some(taken) = taken {
                        path = self.element(content, path, taken)?;
                    }
                    let value = self.leaf(content, path.clone())?;
                    let place = self.places.path(target.0, &path);
                    Held {
                        value: Some(value),
                        tally: self
                            .tallies
                            .get(&(content, path))
                            .cloned()
                            .unwrap_or_else(|| Tally::of(Formed::Place(place))),
                    }
                }
                Some(Sought::Several(below)) => {
                    let contents = self.contents_of(&below, &contents);
                    self.read(&below, contents, taken)?
                }
            };
            let Some(value) = held.value else {
                return Ok(unknown);
            };
            values.push(value);
            tally.add(&held.tally, self.most());
            if tally.is_over() {
                return self.over_ceiling(asked, contents, taken);
            }
        }
        if values.is_empty() {
            return Ok(unknown);
        }
        Ok(Held {
            value: Some(self.chosen(by, &values)?),
            tally,
        })
    }

    /// Where the newest definition that may meet the read of `contents` is.
    fn traced(&mut self, asked: &Asked, contents: &Contents) -> Result<Traced, StateFailure> {
        let mut contents = contents.clone();
        let mut passed = Vec::new();
        let traced = loop {
            let key = asked.reading(contents.clone());
            if let Some(known) = self.traces.get(&key) {
                break known.clone();
            }
            passed.push(key);
            match self.back(asked, &contents)? {
                Back::Older(older) => contents = older,
                Back::Ends(traced) => break traced,
            }
        };
        for key in passed {
            self.traces.insert(key, traced.clone());
        }
        Ok(traced)
    }

    /// Where a content is defined, a later place greater: its block's place
    /// in the function's order, then the instruction, after a parameter.
    fn defined_at(&self, content: IrValueId) -> Option<(usize, Option<usize>)> {
        match self.graph.defs.get(content.index()).copied().flatten()? {
            Def::Parameter { block, .. } => Some((self.graph.rank(block)?, None)),
            Def::Instruction { block, index } => Some((self.graph.rank(block)?, Some(index))),
        }
    }

    /// One step back from `contents`: over the definition that gave the
    /// newest of them, several where it gave several.
    fn back(&mut self, asked: &Asked, contents: &Contents) -> Result<Back, StateFailure> {
        self.parts += 1;
        let ends = Back::Ends(Traced::At(contents.clone()));
        let places = contents
            .iter()
            .map(|(_, content)| self.defined_at(*content))
            .collect::<Option<Vec<_>>>();
        let Some((places, newest)) =
            places.and_then(|places| places.iter().max().copied().map(|newest| (places, newest)))
        else {
            return Ok(ends);
        };
        // A content of the definition, by its position among the contents.
        let given = (0..contents.len())
            .filter(|at| places[*at] == newest)
            .collect::<Vec<_>>();
        let first = contents[given[0]].1;
        match self.graph.defs.get(first.index()).copied().flatten() {
            None => Ok(ends),
            Some(Def::Parameter { block, .. }) if self.graph.is_header(block) => {
                Ok(match self.before_loop(asked, contents, &given, block)? {
                    Some(entered) => Back::Older(entered),
                    None => ends,
                })
            }
            // A binder no backedge changes is the header's own value [STATE-5].
            Some(Def::Parameter { .. }) if self.graph.binders.contains(&first) => Ok(ends),
            Some(Def::Parameter { block, .. }) => {
                self.before_join(asked, contents, block).map(Back::Ends)
            }
            Some(Def::Instruction { block, index }) => {
                let roots = given.iter().map(|at| contents[*at].0).collect::<Vec<_>>();
                match self.passed(asked, Point::at(block, index)?, &roots)? {
                    Passed::Ends => return Ok(ends),
                    Passed::Written(value) => {
                        return Ok(Back::Ends(Traced::Written {
                            contents: contents.clone(),
                            value,
                            tally: Tally::of(Formed::ReadBack(asked.reading(contents.clone()))),
                        }));
                    }
                    Passed::Apart => {}
                }
                let mut older = contents.clone();
                for at in given {
                    match self.graph.previous.get(&older[at].1) {
                        Some(previous) => older[at].1 = *previous,
                        None => return Ok(ends),
                    }
                }
                Ok(Back::Older(older))
            }
        }
    }

    /// `contents` with the argument each parameter of `block` among them has
    /// on the edge `arguments` are of.
    fn entering(
        &self,
        contents: &Contents,
        block: usize,
        arguments: &[IrValueId],
    ) -> Result<Contents, StateFailure> {
        contents
            .iter()
            .map(
                |(root, content)| match self.graph.defs.get(content.index()).copied().flatten() {
                    Some(Def::Parameter { block: own, slot }) if own == block => arguments
                        .get(slot)
                        .map(|argument| (*root, *argument))
                        .ok_or_else(|| {
                            StateFailure(format!("a jump to block {block} lacks an argument"))
                        }),
                    _ => Ok((*root, *content)),
                },
            )
            .collect()
    }

    /// The contents before the loop whose header gave those at `given`, where
    /// no write of the loop may meet the read.
    fn before_loop(
        &mut self,
        asked: &Asked,
        contents: &Contents,
        given: &[usize],
        header: usize,
    ) -> Result<Option<Contents>, StateFailure> {
        for at in given {
            let Some(writes) = self.loop_writes(header, contents[*at].0)? else {
                return Ok(None);
            };
            if writes
                .into_iter()
                .any(|written| self.meets(asked.node, written, Conditions::Any))
            {
                return Ok(None);
            }
        }
        let mut entered = None;
        for edge in self.graph.arms(header) {
            let from = self.entering(contents, header, &edge.arguments)?;
            if entered
                .replace(from.clone())
                .is_some_and(|known| known != from)
            {
                return Ok(None);
            }
        }
        Ok(entered)
    }

    /// What the arms of the join at `block`, which gave the newest of
    /// `contents`, say together: where each finds the same, that, and where
    /// each finds a value written through its reference, the value the arm
    /// taken gives. Where the join selects the read's own reference, each arm
    /// asks for the place its own names, so the reads can double at each such
    /// join: what they find is counted here, and past the ceiling no further
    /// arm is asked. An arm past it puts the whole read past it, as it would
    /// if the arms were read one by one, so the arms' order changes nothing. An
    /// arm the join leaves out [STATE-4] is not asked, and decides none of it.
    fn before_join(
        &mut self,
        asked: &Asked,
        contents: &Contents,
        block: usize,
    ) -> Result<Traced, StateFailure> {
        let ends = Traced::At(contents.clone());
        let selected = match self.values.node(asked.reference) {
            Node::Select { join, arms } if join.index() == block => Some(arms.clone()),
            _ => None,
        };
        let left_out = self.left_out(Point::at(block, 0)?.block).to_vec();
        // What each remaining arm finds; nothing for one left out.
        let mut found = Vec::new();
        for (arm, edge) in self.graph.arms(block).into_iter().enumerate() {
            if left_out.contains(&arm) {
                found.push(None);
                continue;
            }
            let entering = self.entering(contents, block, &edge.arguments)?;
            let traced = match &selected {
                None => self.traced(asked, &entering)?,
                Some(references) => {
                    let Some(reference) = references.get(arm) else {
                        return Err(StateFailure(format!(
                            "a selection at block {block} lacks an arm"
                        )));
                    };
                    let naming = Naming {
                        from: From::Reference(*reference),
                        below: asked.naming.below.clone(),
                    };
                    let Some(Sought::Several(own)) = self.sought(&naming)? else {
                        return Ok(ends);
                    };
                    let entering = self.contents_of(&own, &entering);
                    match self.traced(&own, &entering)? {
                        Traced::At(_) => return Ok(ends),
                        Traced::Over(_) => return Ok(Traced::Over(contents.clone())),
                        written => written,
                    }
                }
            };
            found.push(Some(traced));
        }
        let mut remaining = found.iter().flatten();
        if selected.is_none()
            && let Some(first) = remaining.next()
            && remaining.all(|traced| traced.same(first))
        {
            return Ok(first.clone());
        }
        let most = self.most();
        let (mut values, mut tally) = (Vec::new(), Tally::default());
        let mut written = true;
        for traced in found.iter().flatten() {
            match traced {
                Traced::Written {
                    value, tally: own, ..
                } => {
                    values.push(*value);
                    tally.add(own, most);
                }
                Traced::At(_) => written = false,
                Traced::Over(_) => tally = Tally::Over,
            }
        }
        if tally.is_over() {
            return Ok(Traced::Over(contents.clone()));
        }
        let Some(first) = values.first().copied().filter(|_| written) else {
            return Ok(ends);
        };
        // The selection has a value for each arm; one left out has the first
        // remaining one's, as `set_aside` gives it.
        let mut given = values.into_iter();
        let values = found
            .iter()
            .map(|traced| traced.as_ref().and_then(|_| given.next()).unwrap_or(first))
            .collect::<Vec<_>>();
        Ok(Traced::Written {
            contents: contents.clone(),
            value: self.chosen(Selector::Join(block), &values)?,
            tally,
        })
    }

    /// How the instruction at `point`, which gave `roots` new contents,
    /// stands to the read.
    fn passed(
        &mut self,
        asked: &Asked,
        point: Point,
        roots: &[IrRootId],
    ) -> Result<Passed, StateFailure> {
        let form = self.form;
        let IrInstruction::Analysis(instruction) =
            &form.blocks[point.block.index()].instructions[point.index]
        else {
            return Ok(Passed::Ends);
        };
        let conditions = self.crossed_by();
        match instruction {
            IrAnalysisInstruction::Write { place, value, .. } => {
                let Some(naming) = self.place_naming(*place, point, usize::MAX)? else {
                    return Ok(Passed::Ends);
                };
                if let Some(Sought::Several(written)) = self.sought(&naming)?
                    && written.reference == asked.reference
                {
                    let read = self.read_beside(&asked.path, &written.path)?;
                    return Ok(match compare(&read, &written.path) {
                        Overlap::Disjoint => Passed::Apart,
                        Overlap::Meet { conditions, meet } if conditions.is_empty() => {
                            let value = self.class(*value)?;
                            match meet {
                                Meet::Equal => Passed::Written(value),
                                Meet::Below(position) => {
                                    Passed::Written(self.sub(value, read[position..].to_vec())?)
                                }
                                Meet::Prefix | Meet::Stop => Passed::Ends,
                            }
                        }
                        Overlap::Possible | Overlap::Alternatives(_) | Overlap::Meet { .. } => {
                            Passed::Ends
                        }
                    });
                }
            }
            IrAnalysisInstruction::Call { .. } | IrAnalysisInstruction::ContextStart { .. } => {}
            _ => return Ok(Passed::Ends),
        }
        // Two targets of one atomic statement may name one object, so places
        // of different targets are not apart.
        if roots
            .iter()
            .any(|root| self.reaches_states_held_together(*root, instruction))
        {
            return Ok(Passed::Ends);
        }
        let mut reached = Vec::new();
        for access in self.accesses(point)? {
            if access.kind != AccessKind::Write
                || !roots.iter().any(|root| access.place.may_reach(*root))
            {
                continue;
            }
            match access.place {
                Accessed::Places { node, roots } => {
                    if self.meets(asked.node, node, conditions) {
                        return Ok(Passed::Ends);
                    }
                    reached.extend(roots);
                }
                Accessed::Unresolved { .. } => return Ok(Passed::Ends),
            }
        }
        Ok(if roots.iter().all(|root| reached.contains(root)) {
            Passed::Apart
        } else {
            Passed::Ends
        })
    }

    /// Whether every place of `asked`'s is an element or a page a formation
    /// selects.
    pub(super) fn selects_extent(&self, asked: &Asked) -> bool {
        self.places.arms(asked.node).into_iter().all(|place| {
            matches!(
                self.places.last(place),
                Some((_, Step::Page(_) | Step::Index(_)))
            )
        })
    }

    /// The `len` of the page or the segment the formation at `at` selects.
    pub(super) fn extent(
        &mut self,
        naming: Naming,
        at: Point,
    ) -> Result<Option<ValueId>, StateFailure> {
        let selects = match self.sought(&naming)? {
            None => false,
            Some(Sought::Place(target)) => self
                .target_path(&target)?
                .is_some_and(|path| matches!(path.last(), Some(Step::Page(_) | Step::Index(_)))),
            Some(Sought::Several(asked)) => self.selects_extent(&asked),
        };
        if !selects {
            return Ok(None);
        }
        self.held(naming, at, &[Step::Measure(CheckedMeasure::Length)])
    }
}

/// How one instruction stands to a read.
enum Passed {
    /// It writes no place the read may read.
    Apart,
    /// It wrote this value to the place the read reads.
    Written(ValueId),
    /// It may write some of it, or nothing says what it writes.
    Ends,
}
