//! What a join gives where its inputs name more values than a problem holds
//! atoms [DER-2].
//!
//! Structures copied in branches name a value for each path through the
//! branches, and the paths double at each join. So where a join's inputs are
//! formed one after another, the distinct values they name are counted, and
//! past the ceiling the inputs left are not formed: the value is one over the
//! ceiling, [`Unread::Below`] where a part of a formed value was asked for and
//! [`Unread::Joined`] where a content's join was. Only what is an atom of a
//! problem that opens the value counts: a constant is none, a sum is its
//! terms, and what conditions compare is left out. So a problem that opened
//! the value formed in full would be over the ceiling too.
//!
//! The value of a join that stopped is named by what each input is there, so
//! two joins whose inputs are the same are one value, whatever way the reads
//! took to them. An input the join leaves out is none of them [STATE-4]. A name
//! is what the contents before the join say of the path, with no input formed:
//! a copied value is followed to what it was copied from through any number of
//! copies, a write that misses the path is passed, and a join names each of its
//! inputs. It ends at an atom: a value a join or a condition gave, or a
//! content's part no definition before says more of ([`Unread::Leaf`]).
//!
//! The paths to the atoms are as many as the ways through the branches, so a
//! name is not found path by path. A content is asked at the shortest start of
//! the path that settles what it holds, one with no write below it, and the
//! steps left are appended to the name ([`Unread::Below`]); the steps every
//! input of a join ends with are kept once, beside the join. A name has one
//! form this way, and each content is asked only at the paths its writes, and
//! those of what it was copied from, tell apart. Only a name that has parts of
//! its own ([`State::is_open`]) is taken apart by a further step.

use std::collections::HashSet;
use std::rc::Rc;

use super::compare::{Meet, Overlap, compare};
use super::graph::Def;
use super::table::{Looked, never_holds};
use super::values::{Node, Path, Step, Unread, ValueId};
use super::{Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrPlaceId, IrValueId};

/// The distinct values a value names, itself included where it is an atom of
/// its own; none where they are more than the ceiling.
pub(super) type Names = Option<Rc<HashSet<ValueId>>>;

/// The inputs of a join formed so far, and what they name together.
#[derive(Clone, Default)]
pub(super) struct Inputs {
    values: Vec<ValueId>,
    /// At least as many as the distinct values they name.
    most: usize,
    /// Those values, once they may be more than the ceiling.
    names: Option<HashSet<ValueId>>,
    over: bool,
}

/// What a content's own definition says of a path without forming it.
#[derive(Clone, Copy)]
pub(super) enum Said {
    /// Whatever the content before holds there, and below there.
    Before(IrValueId),
    /// The name of what is there, whose further steps name what is below.
    Named(ValueId),
    /// The path lies above a write: each part below has its own answer.
    Whole,
}

impl Inputs {
    pub(super) fn push(&mut self, value: ValueId) {
        self.values.push(value);
    }

    pub(super) fn formed(self) -> Vec<ValueId> {
        self.values
    }
}

impl State<'_> {
    /// Whether a join stops at the ceiling.
    const fn stops(&self) -> bool {
        #[cfg(test)]
        {
            !self.trial.forms_all && !self.lists()
        }
        #[cfg(not(test))]
        {
            true
        }
    }

    /// Adds the next input of a join, and says whether the inputs now name
    /// more values than a problem holds atoms.
    pub(super) fn gather(&mut self, inputs: &mut Inputs, value: ValueId) -> bool {
        inputs.push(value);
        if !self.stops() || inputs.over {
            return inputs.over;
        }
        inputs.most = inputs.most.saturating_add(self.most_named(value));
        if inputs.most <= self.ceiling {
            return false;
        }
        let (mut names, new) = match inputs.names.take() {
            Some(names) => (names, vec![value]),
            None => (HashSet::new(), inputs.values.clone()),
        };
        for value in new {
            match self.names(value) {
                Some(more) => names.extend(more.iter().copied()),
                None => inputs.over = true,
            }
        }
        inputs.over |= names.len() > self.ceiling;
        inputs.names = Some(names);
        inputs.over
    }

    /// At least as many as the distinct values `value` names: the sum over
    /// its inputs, at most one past the ceiling.
    fn most_named(&mut self, value: ValueId) -> usize {
        if let Some(most) = self.most_names.get(&value) {
            return *most;
        }
        let past = self.ceiling.saturating_add(1);
        let most = if matches!(self.node(value), Node::OverCeiling(_)) {
            past
        } else {
            let mut most = usize::from(self.is_atom(value));
            for part in self.parts(value) {
                most = most.saturating_add(self.most_named(part)).min(past);
            }
            most
        };
        self.most_names.insert(value, most);
        most
    }

    fn names(&mut self, value: ValueId) -> Names {
        if let Some(names) = self.names.get(&value) {
            return names.clone();
        }
        let names = if matches!(self.node(value), Node::OverCeiling(_)) {
            None
        } else {
            let mut names = Some(
                self.is_atom(value)
                    .then_some(value)
                    .into_iter()
                    .collect::<HashSet<_>>(),
            );
            for part in self.parts(value) {
                names = names.zip(self.names(part)).and_then(|(mut names, more)| {
                    names.extend(more.iter().copied());
                    (names.len() <= self.ceiling).then_some(names)
                });
                if names.is_none() {
                    break;
                }
            }
            names.map(Rc::new)
        };
        self.names.insert(value, names.clone());
        names
    }

    /// The values a joined or conditional value selects from.
    fn inputs(&self, value: ValueId) -> Option<Vec<ValueId>> {
        match self.node(value) {
            Node::Select { arms, .. } => Some(arms.clone()),
            Node::Cond {
                then, otherwise, ..
            } => Some(vec![*then, *otherwise]),
            _ => None,
        }
    }

    /// The values whose names are `value`'s too: what it selects from, a
    /// sum's terms, and what a value of one iteration is a copy of.
    fn parts(&self, value: ValueId) -> Vec<ValueId> {
        match self.node(value) {
            Node::Sum { terms, .. } => terms.iter().map(|(term, _)| *term).collect(),
            Node::InIteration { value, .. } => vec![*value],
            _ => self.inputs(value).unwrap_or_default(),
        }
    }

    /// Whether a problem holds an atom for `value` itself.
    fn is_atom(&self, value: ValueId) -> bool {
        match self.node(value) {
            Node::Constant(_)
            | Node::Identity { .. }
            | Node::Sum { .. }
            | Node::InIteration { .. } => false,
            Node::Operation { operands, .. } => !operands.is_empty(),
            _ => true,
        }
    }

    /// Whether a join of `values` would stop at the ceiling.
    #[cfg(test)]
    pub(crate) fn name_too_many(&mut self, values: &[ValueId]) -> bool {
        let mut inputs = Inputs::default();
        for value in values {
            self.gather(&mut inputs, *value);
        }
        inputs.over
    }

    /// The value of the join at `block`, whose inputs are `contents` at
    /// `path` and name more than the ceiling once some are `formed`: one named
    /// by what each is, or the first one's where all are the same.
    pub(super) fn joined_past(
        &mut self,
        block: usize,
        contents: &[IrValueId],
        path: &[Step],
        formed: Inputs,
    ) -> Result<ValueId, StateFailure> {
        let mut arms = Vec::with_capacity(contents.len());
        for content in contents {
            arms.push(self.asked(*content, path)?);
        }
        match (arms.first().copied(), formed.values.first().copied()) {
            (Some(asked), Some(first)) if arms.iter().all(|arm| *arm == asked) => Ok(first),
            _ => self.joined(block, arms),
        }
    }

    /// The name of the join at `block` whose inputs are named `arms`: the one
    /// name all of them have, or the join, below it the steps they all end
    /// with.
    fn joined(&mut self, block: usize, mut arms: Vec<ValueId>) -> Result<ValueId, StateFailure> {
        if let Some(first) = arms.first().copied()
            && arms.iter().all(|arm| *arm == first)
        {
            return Ok(first);
        }
        let join = IrBlockId(
            u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?,
        );
        self.selected.insert(block);
        if arms.iter().any(|arm| self.is_open(*arm)) {
            let value = self
                .values
                .intern(Node::OverCeiling(Unread::Joined { join, arms }));
            self.open_joins.insert(value);
            return Ok(value);
        }
        let mut shared = arms
            .first()
            .map(|arm| self.ending(*arm).to_vec())
            .unwrap_or_default();
        for arm in &arms {
            let ending = self.ending(*arm);
            let same = shared
                .iter()
                .rev()
                .zip(ending.iter().rev())
                .take_while(|(left, right)| left == right)
                .count();
            shared.drain(..shared.len() - same);
        }
        if !shared.is_empty() {
            for arm in &mut arms {
                *arm = self.shortened(*arm, shared.len())?;
            }
        }
        let value = self
            .values
            .intern(Node::OverCeiling(Unread::Joined { join, arms }));
        if shared.is_empty() {
            return Ok(value);
        }
        Ok(self.values.intern(Node::OverCeiling(Unread::Below {
            value,
            path: shared,
        })))
    }

    /// Whether a further step may take the name `value` apart, and is not
    /// only appended to it.
    fn is_open(&self, value: ValueId) -> bool {
        match self.node(value) {
            Node::Construct { .. } | Node::Leaf { .. } => true,
            Node::Sub { value: whole, .. } => {
                matches!(self.node(*whole), Node::Construct { .. }) || self.is_given(value)
            }
            Node::Opaque(_) => self.is_given(value),
            _ => self.open_joins.contains(&value),
        }
    }

    /// The steps the name `value` ends with that a join may keep beside it.
    fn ending(&self, value: ValueId) -> &[Step] {
        let path = match self.node(value) {
            Node::Entry { path, .. }
            | Node::Fresh { path, .. }
            | Node::Sub { path, .. }
            | Node::OverCeiling(Unread::Leaf { path, .. } | Unread::Below { path, .. }) => {
                path.as_slice()
            }
            _ => &[],
        };
        let kept = path.iter().rev().take_while(|step| is_part(**step)).count();
        &path[path.len() - kept..]
    }

    /// The name `value` without its last `steps` steps.
    fn shortened(&mut self, value: ValueId, steps: usize) -> Result<ValueId, StateFailure> {
        let without = |path: &Path| path[..path.len() - steps].to_vec();
        let (node, start) = match self.node(value) {
            Node::Entry { root, path } => {
                let node = Node::Entry {
                    root: *root,
                    path: without(path),
                };
                (node, self.root_named(*root)?)
            }
            Node::Fresh { content, path } => {
                let node = Node::Fresh {
                    content: *content,
                    path: without(path),
                };
                let root = self.graph.content_roots.get(content).copied();
                (
                    node,
                    root.map(|root| self.root_named(root))
                        .transpose()?
                        .flatten(),
                )
            }
            Node::Sub { value, path } if path.len() == steps => return Ok(*value),
            Node::Sub { value, path } => {
                let node = Node::Sub {
                    value: *value,
                    path: without(path),
                };
                (node, self.values.named(*value))
            }
            Node::OverCeiling(Unread::Leaf { content, path }) => {
                let (content, path) = (*content, without(path));
                (Node::OverCeiling(Unread::Leaf { content, path }), None)
            }
            Node::OverCeiling(Unread::Below { value, path }) if path.len() == steps => {
                return Ok(*value);
            }
            Node::OverCeiling(Unread::Below { value, path }) => {
                let (value, path) = (*value, without(path));
                (Node::OverCeiling(Unread::Below { value, path }), None)
            }
            node => return Err(StateFailure(format!("{node:?} ends with no step"))),
        };
        let named = match (start, &node) {
            (
                Some(start),
                Node::Entry { path, .. } | Node::Fresh { path, .. } | Node::Sub { path, .. },
            ) => Some(
                self.types
                    .walk(start, path, |value| self.values.named(value))?,
            ),
            _ => None,
        };
        let value = self.values.intern(node);
        // A part of it is formed of this value, and takes its type from it.
        if let Some(named) = named {
            self.values.note_named(value, named)?;
        }
        Ok(value)
    }

    /// The name of what `content` holds at `path`.
    fn asked(&mut self, content: IrValueId, path: &[Step]) -> Result<ValueId, StateFailure> {
        let mut passed = Vec::new();
        let mut current = content;
        let value = 'content: loop {
            let key = (current, path.to_vec());
            if let Some(value) = self.asked.get(&key) {
                break *value;
            }
            passed.push(key);
            let mut end = 0;
            loop {
                match self.said(current, &path[..end])? {
                    Said::Before(previous) => {
                        current = previous;
                        continue 'content;
                    }
                    Said::Named(value) => break 'content self.stepped(value, &path[end..])?,
                    Said::Whole if end == path.len() => {
                        break 'content self.values.intern(Node::Leaf {
                            content: current,
                            path: path.to_vec(),
                        });
                    }
                    Said::Whole => end += next_steps(&path[end..]),
                }
            }
        };
        for key in passed {
            self.asked.insert(key, value);
        }
        Ok(value)
    }

    /// The name of what is at `path` below the name `value`.
    fn stepped(&mut self, mut value: ValueId, path: &[Step]) -> Result<ValueId, StateFailure> {
        let mut rest = path;
        while !rest.is_empty() {
            let (steps, after) = rest.split_at(next_steps(rest));
            value = self.step(value, steps)?;
            rest = after;
        }
        Ok(value)
    }

    fn step(&mut self, value: ValueId, steps: &[Step]) -> Result<ValueId, StateFailure> {
        let is_part = steps.iter().all(|step| is_part(*step));
        if let Some((held, rest)) = self.given_below(value, steps)? {
            let held = self.name(held)?;
            return self.stepped(held, &rest);
        }
        match self.node(value).clone() {
            Node::Construct { .. } => {
                let part = match self.field(value, steps[0]) {
                    Some(field) => field,
                    None => self.sub(value, steps.to_vec())?,
                };
                self.name(part)
            }
            Node::Leaf { content, path } => self.asked(content, &joined_path(path, steps)),
            Node::OverCeiling(Unread::Leaf { content, path }) => {
                let path = joined_path(path, steps);
                Ok(self
                    .values
                    .intern(Node::OverCeiling(Unread::Leaf { content, path })))
            }
            Node::OverCeiling(Unread::Joined { join, arms }) if self.is_open(value) || !is_part => {
                self.step_arms((value, steps.to_vec()), join, arms)
            }
            Node::OverCeiling(Unread::Below { value: whole, path }) => {
                let path = joined_path(path, steps);
                match self.node(whole).clone() {
                    Node::OverCeiling(Unread::Joined { join, arms }) if !is_part => {
                        self.step_arms((whole, path), join, arms)
                    }
                    _ => Ok(self
                        .values
                        .intern(Node::OverCeiling(Unread::Below { value: whole, path }))),
                }
            }
            Node::Select { .. }
            | Node::Cond { .. }
            | Node::ReadBack { .. }
            | Node::OverCeiling(
                Unread::Joined { .. } | Unread::Place(_) | Unread::Element { .. },
            ) => {
                let path = steps.to_vec();
                Ok(self
                    .values
                    .intern(Node::OverCeiling(Unread::Below { value, path })))
            }
            _ => self.sub(value, steps.to_vec()),
        }
    }

    /// The name of the join `below` names a path below, each of its `arms`
    /// taken at that path.
    fn step_arms(
        &mut self,
        below: (ValueId, Path),
        join: IrBlockId,
        mut arms: Vec<ValueId>,
    ) -> Result<ValueId, StateFailure> {
        if let Some(value) = self.stepped_joins.get(&below) {
            return Ok(*value);
        }
        for arm in &mut arms {
            *arm = self.stepped(*arm, &below.1)?;
        }
        let value = self.joined(join.index(), arms)?;
        self.stepped_joins.insert(below, value);
        Ok(value)
    }

    /// The name of `value`, one the program computed or wrote.
    fn name(&mut self, value: ValueId) -> Result<ValueId, StateFailure> {
        match self.node(value).clone() {
            Node::Leaf { content, path }
            | Node::Header { content, path }
            | Node::OverCeiling(Unread::Leaf { content, path }) => self.asked(content, &path),
            Node::OverCeiling(Unread::Below { value, path }) => {
                let whole = self.name(value)?;
                self.stepped(whole, &path)
            }
            _ => Ok(value),
        }
    }

    fn said(&mut self, content: IrValueId, path: &[Step]) -> Result<Said, StateFailure> {
        let key = (content, path.to_vec());
        if let Some(said) = self.said.get(&key) {
            return Ok(*said);
        }
        let said = self.say(content, path)?;
        self.said.insert(key, said);
        Ok(said)
    }

    fn say(&mut self, content: IrValueId, path: &[Step]) -> Result<Said, StateFailure> {
        let form = self.form;
        let own = Node::OverCeiling(Unread::Leaf {
            content,
            path: path.to_vec(),
        });
        // A counted loop's binder at its header is one iteration's value [STATE-5].
        let binder = self.graph.binders.contains(&content);
        let (block, index) = match self
            .graph
            .defs
            .get(content.index())
            .copied()
            .flatten()
            .filter(|_| !binder)
        {
            None => return Ok(Said::Named(self.values.intern(own))),
            Some(Def::Parameter { block, slot }) => {
                let mut contents = Vec::new();
                for edge in self.graph.arms(block) {
                    contents.push(*edge.arguments.get(slot).ok_or_else(|| {
                        StateFailure(format!("a jump to block {block} lacks an argument"))
                    })?);
                }
                if self.graph.is_header(block) {
                    return self.header_says(own, (content, block), &contents, path);
                }
                self.set_aside(block, &mut contents)?;
                let mut arms = Vec::with_capacity(contents.len());
                for content in contents {
                    arms.push(self.asked(content, path)?);
                }
                return self.joined(block, arms).map(Said::Named);
            }
            Some(Def::Instruction { block, index }) => (block, index),
        };
        let point = Point::at(block, index)?;
        // A window's elements and its length are not parts of the value a
        // storage row gives it: each has its own answer [WIN-2].
        let mut has_parts = false;
        match &form.blocks[block].instructions[index] {
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind { value, .. }) => {
                let value = self.class(*value)?;
                let value = self.name(value)?;
                return self.stepped(value, path).map(Said::Named);
            }
            IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. }) => {
                let Some((met, read)) = self.met(content, (point, *place), path)? else {
                    return Ok(Said::Named(self.values.intern(own)));
                };
                if let Overlap::Meet { conditions, meet } = met {
                    // A write that never meets the path leaves it alone.
                    if conditions
                        .iter()
                        .any(|condition| never_holds(&self.values, condition))
                    {
                        if let Some(previous) = self.graph.previous.get(&content).copied() {
                            return Ok(Said::Before(previous));
                        }
                    } else if meet == Meet::Prefix {
                        return Ok(Said::Whole);
                    } else if !conditions.is_empty() {
                        // The value depends on more than one content.
                        return Ok(Said::Named(self.values.intern(own)));
                    } else if let Meet::Equal | Meet::Below(_) = meet {
                        let rest = match meet {
                            Meet::Below(position) => &read[position..],
                            _ => &[],
                        };
                        let value = self.class(*value)?;
                        let value = self.name(value)?;
                        return self.stepped(value, rest).map(Said::Named);
                    }
                }
            }
            IrInstruction::Analysis(
                IrAnalysisInstruction::Call { call, .. }
                | IrAnalysisInstruction::ContextStart { call, .. },
            ) => {
                has_parts = self.storage_row(call)?.is_some()
                    && matches!(
                        path.last(),
                        None | Some(
                            Step::Field(_)
                                | Step::Payload { .. }
                                | Step::Deref
                                | Step::Range { .. }
                        )
                    );
            }
            _ => {}
        }
        self.begin_counting();
        let looked = self.look(content, path);
        self.end_counting();
        let value = match looked? {
            Looked::Through(previous) => return Ok(Said::Before(previous)),
            Looked::Value(value) => value,
            Looked::Over => self.values.intern(own.clone()),
        };
        if let Some(named) = self.place_named(content, path)? {
            self.values.note_named(value, named)?;
        }
        let depends = self.inputs(value).is_some()
            || matches!(
                self.node(value),
                Node::ReadBack { .. } | Node::OverCeiling(_)
            );
        Ok(match self.node(value) {
            Node::Leaf { content: whole, .. } if *whole == content => Said::Whole,
            Node::Fresh { content: whole, .. } if *whole == content && has_parts => Said::Whole,
            _ if depends && has_parts => Said::Whole,
            _ if depends => Said::Named(self.values.intern(own)),
            _ => Said::Named(self.name(value)?),
        })
    }

    /// [`Self::say`] for the content `content` of the loop header `block`,
    /// which the loop is entered with as one of `entries`; `own` is the name
    /// of one iteration's value.
    fn header_says(
        &mut self,
        own: Node,
        (content, block): (IrValueId, usize),
        entries: &[IrValueId],
        path: &[Step],
    ) -> Result<Said, StateFailure> {
        let Some(root) = self.graph.content_roots.get(&content).copied() else {
            return Ok(Said::Named(self.values.intern(own)));
        };
        let above = if self.untouched(block, root, path)? {
            if let [entry] = entries {
                return Ok(Said::Before(*entry));
            }
            let mut names = Vec::with_capacity(entries.len());
            for entry in entries {
                names.push(self.asked(*entry, path)?);
            }
            match names.first() {
                Some(first) if names.iter().all(|name| name == first) => {
                    return Ok(Said::Named(*first));
                }
                _ => names.iter().any(|name| self.is_open(*name)),
            }
        } else if let Some(writes) = self.loop_writes(block, root)? {
            let forms = self.read_forms(path)?;
            forms
                .iter()
                .any(|form| self.lies_above(root, form, &writes))
        } else {
            false
        };
        Ok(if above {
            Said::Whole
        } else {
            Said::Named(self.values.intern(own))
        })
    }

    /// How `path` stands to the one place the write of `content` writes, with
    /// the path as it is named beside that place; none where the place may be
    /// one of several, or is not known.
    fn met(
        &mut self,
        content: IrValueId,
        (point, place): (Point, IrPlaceId),
        path: &[Step],
    ) -> Result<Option<(Overlap, Path)>, StateFailure> {
        let (Some(root), Some(naming)) = (
            self.graph.content_roots.get(&content).copied(),
            self.place_naming(place, point, usize::MAX)?,
        ) else {
            return Ok(None);
        };
        let Some(targets) = self.placed(&[naming])? else {
            return Ok(None);
        };
        let [(target, raw)] = targets.as_slice() else {
            return Ok(None);
        };
        if *target != root {
            return Ok(None);
        }
        let start = self.root_named(root)?;
        let previous = self.graph.previous.get(&content).copied();
        let Some(written) = self.convert(start, raw, previous)? else {
            return Ok(None);
        };
        let read = self.read_beside(path, &written)?.into_owned();
        Ok(Some((compare(&read, &written), read)))
    }

    /// The value at `path` below the join `value`, which stopped at the
    /// ceiling: what the join gives where each input is taken at that path.
    pub(super) fn below_joined(
        &mut self,
        value: ValueId,
        path: &[Step],
    ) -> Result<ValueId, StateFailure> {
        let below = self.stepped(value, path)?;
        self.formed(below)
    }

    /// The join `value` names that stopped at the ceiling, its arms and the
    /// path below them.
    fn stopped(&self, value: ValueId) -> Option<(IrBlockId, Vec<ValueId>, Path)> {
        let (joined, path) = match self.node(value) {
            Node::OverCeiling(Unread::Below { value, path }) => (*value, path.clone()),
            _ => (value, Path::new()),
        };
        match self.node(joined) {
            Node::OverCeiling(Unread::Joined { join, arms }) => Some((*join, arms.clone(), path)),
            _ => None,
        }
    }

    /// The join that gives `value`, stopped at the ceiling or not; `None`
    /// where no join gives it.
    pub(crate) fn join_of(&self, value: ValueId) -> Option<IrBlockId> {
        let whole = match self.node(value) {
            Node::OverCeiling(Unread::Below { value, .. }) => *value,
            _ => value,
        };
        match self.node(whole) {
            Node::Select { join, .. } | Node::OverCeiling(Unread::Joined { join, .. }) => {
                Some(*join)
            }
            _ => None,
        }
    }

    /// The value where the conditions of the one that gives `value` hold, and
    /// the value elsewhere, also where a part of it stopped at the ceiling;
    /// `None` where no condition gives it.
    pub(crate) fn conditional_inputs(
        &mut self,
        value: ValueId,
    ) -> Result<Option<(ValueId, ValueId)>, StateFailure> {
        if let Node::Cond {
            then, otherwise, ..
        } = self.node(value)
        {
            return Ok(Some((*then, *otherwise)));
        }
        let Node::OverCeiling(Unread::Below { value, path }) = self.node(value) else {
            return Ok(None);
        };
        let Node::Cond {
            then, otherwise, ..
        } = self.node(*value)
        else {
            return Ok(None);
        };
        let (then, otherwise, path) = (*then, *otherwise, path.clone());
        Ok(Some((
            self.sub(then, path.clone())?,
            self.sub(otherwise, path)?,
        )))
    }

    /// The join that gives `value` and each of its inputs' values: also where
    /// it stopped at the ceiling, since what a join records of its inputs
    /// opens none of them [STATE-4]. `None` where no join gives it.
    pub(crate) fn joined_inputs(
        &mut self,
        value: ValueId,
    ) -> Result<Option<(IrBlockId, Vec<ValueId>)>, StateFailure> {
        if let Node::Select { join, arms } = self.node(value) {
            return Ok(Some((*join, arms.clone())));
        }
        if let Node::OverCeiling(Unread::Below { value: whole, path }) = self.node(value)
            && let Node::Select { join, arms } = self.node(*whole)
        {
            let (join, mut arms, path) = (*join, arms.clone(), path.clone());
            for arm in &mut arms {
                *arm = self.sub(*arm, path.clone())?;
            }
            return Ok(Some((join, arms)));
        }
        let Some((join, mut arms, path)) = self.stopped(value) else {
            return Ok(None);
        };
        for arm in &mut arms {
            let below = self.stepped(*arm, &path)?;
            *arm = self.formed(below)?;
        }
        Ok(Some((join, arms)))
    }

    /// The value the name `asked` is of.
    fn formed(&mut self, asked: ValueId) -> Result<ValueId, StateFailure> {
        if let Some((join, arms, path)) = self.stopped(asked) {
            if let Some(value) = self.formed_joins.get(&asked) {
                return Ok(*value);
            }
            let mut inputs = Inputs::default();
            let mut over = false;
            for arm in arms {
                let below = self.stepped(arm, &path)?;
                let value = self.formed(below)?;
                over = self.gather(&mut inputs, value);
                if over {
                    break;
                }
            }
            let formed = inputs.formed();
            let named = formed.first().and_then(|first| self.values.named(*first));
            let value = if over {
                asked
            } else {
                self.select(join.index(), formed)?
            };
            if let Some(named) = named {
                self.values.note_named(value, named)?;
            }
            self.formed_joins.insert(asked, value);
            return Ok(value);
        }
        match self.node(asked).clone() {
            Node::OverCeiling(Unread::Below { value, path }) => self.sub(value, path),
            Node::Leaf { content, path } | Node::OverCeiling(Unread::Leaf { content, path }) => {
                self.leaf(content, path)
            }
            _ => Ok(asked),
        }
    }
}

/// Whether `step` selects a part of the value above it.
const fn is_part(step: Step) -> bool {
    matches!(
        step,
        Step::Field(_) | Step::Payload { .. } | Step::Deref | Step::Index(_)
    )
}

/// How many steps of `path`, which has some, name its next part: a slice, and
/// a selection of a map's entries, is read only with the step after it
/// [REF-4, SHARE-2].
fn next_steps(path: &[Step]) -> usize {
    let ranges = path
        .iter()
        .take_while(|step| matches!(step, Step::Range { .. } | Step::Entries(_)))
        .count();
    path.len().min(ranges + 1)
}

fn joined_path(mut base: Path, path: &[Step]) -> Path {
    base.extend_from_slice(path);
    base
}
