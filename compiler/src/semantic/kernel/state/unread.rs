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
//! The value of a join that stopped is named by what it asks of each input,
//! so two joins that ask the same are one value. What an input is asked is a
//! value itself: the written value's part where a write surely gives the
//! path, what the content before gives where a definition surely leaves the
//! path alone, a join's own inputs, and otherwise the content's part
//! ([`Unread::Leaf`]). A part of a value copied from another content is
//! followed through that content and no further: what it copied in turn is
//! named by its content and path, since the paths grow longer with each copy
//! and are as many as the ways through the branches. A part below such a value
//! asks each input for that part again, one join at a time, so the values
//! formed grow with the joins and never with the paths through them.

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
#[derive(Default)]
pub(super) struct Inputs {
    values: Vec<ValueId>,
    /// At least as many as the distinct values they name.
    most: usize,
    /// Those values, once they may be more than the ceiling.
    names: Option<HashSet<ValueId>>,
    over: bool,
}

/// How far a value copied from another content is followed.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Copied {
    /// Through the content it was copied from.
    Followed,
    /// Not at all: it is named by that content and the path.
    Named,
}

/// What a content's definition says of a path without forming it.
enum Asked {
    /// Whatever the content before holds there.
    Before(IrValueId),
    Value(ValueId),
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
            let mut names = Some(self.is_atom(value).then_some(value).into_iter().collect::<HashSet<_>>());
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
            Node::Cond { then, otherwise, .. } => Some(vec![*then, *otherwise]),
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
            Node::Constant(_) | Node::Sum { .. } | Node::InIteration { .. } => false,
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
    /// by what it asks of each, or the first one's where it asks the same of
    /// all.
    pub(super) fn joined_past(
        &mut self,
        block: usize,
        contents: &[IrValueId],
        path: &[Step],
        formed: Inputs,
    ) -> Result<ValueId, StateFailure> {
        let mut arms = Vec::with_capacity(contents.len());
        for content in contents {
            arms.push(self.asked(*content, path, Copied::Followed)?);
        }
        match (arms.first().copied(), formed.values.first().copied()) {
            (Some(asked), Some(first)) if arms.iter().all(|arm| *arm == asked) => Ok(first),
            _ => self.joined(block, arms),
        }
    }

    /// The join at `block` that asks `arms`, or the one value all of them
    /// are.
    fn joined(&mut self, block: usize, arms: Vec<ValueId>) -> Result<ValueId, StateFailure> {
        if let Some(first) = arms.first().copied()
            && arms.iter().all(|arm| *arm == first)
        {
            return Ok(first);
        }
        let join = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        Ok(self.values.intern(Node::OverCeiling(Unread::Joined { join, arms })))
    }

    /// What `content` is asked at `path`, as a value, a value it was copied
    /// from followed as `copied` says.
    fn asked(&mut self, content: IrValueId, path: &[Step], copied: Copied) -> Result<ValueId, StateFailure> {
        let mut passed = Vec::new();
        let mut current = content;
        let value = loop {
            let key = (current, path.to_vec(), copied);
            if let Some(value) = self.asked.get(&key) {
                break *value;
            }
            passed.push(key);
            match self.ask(current, path, copied)? {
                Asked::Before(previous) => current = previous,
                Asked::Value(value) => break value,
            }
        };
        for key in passed {
            self.asked.insert(key, value);
        }
        Ok(value)
    }

    fn ask(&mut self, content: IrValueId, path: &[Step], copied: Copied) -> Result<Asked, StateFailure> {
        let form = self.form;
        let part = Node::OverCeiling(Unread::Leaf {
            content,
            path: path.to_vec(),
        });
        match self.graph.defs.get(content.index()).copied().flatten() {
            Some(Def::Parameter { block, slot }) => {
                let mut contents = Vec::new();
                for edge in self.graph.arms(block) {
                    contents.push(*edge.arguments.get(slot).ok_or_else(|| {
                        StateFailure(format!("a jump to block {block} lacks an argument"))
                    })?);
                }
                if !self.graph.is_header(block) {
                    let mut arms = Vec::with_capacity(contents.len());
                    for content in contents {
                        arms.push(self.asked(content, path, copied)?);
                    }
                    return self.joined(block, arms).map(Asked::Value);
                }
                if let ([entering], Some(root)) = (contents.as_slice(), self.graph.content_roots.get(&content).copied())
                    && self.freed_binder != Some(content)
                    && self.untouched(block, root, path)?
                {
                    return Ok(Asked::Before(*entering));
                }
            }
            Some(Def::Instruction { block, index }) => {
                let point = Point::at(block, index)?;
                let written = match &form.blocks[block].instructions[index] {
                    _ if self.freed_binder == Some(content) => None,
                    IrInstruction::Analysis(IrAnalysisInstruction::Rebind { value, .. }) => {
                        let value = self.class(*value)?;
                        return self.part_of(value, path.to_vec(), copied).map(Asked::Value);
                    }
                    IrInstruction::Analysis(IrAnalysisInstruction::Write { place, value, .. }) => {
                        Some((*place, *value))
                    }
                    _ => None,
                };
                if let Some((place, value)) = written {
                    let met = self.met(content, (point, place), path)?;
                    let (met, read) = met.map_or((None, Vec::new()), |(met, read)| (Some(met), read));
                    match met {
                        Some(Overlap::Meet {
                            conditions,
                            meet: meet @ (Meet::Equal | Meet::Below(_)),
                        }) if conditions.is_empty() => {
                            let rest = match meet {
                                Meet::Below(position) => read[position..].to_vec(),
                                _ => Vec::new(),
                            };
                            let value = self.class(value)?;
                            return self.part_of(value, rest, copied).map(Asked::Value);
                        }
                        // A write that never meets the path leaves it alone.
                        Some(Overlap::Meet { conditions, .. })
                            if conditions.iter().any(|condition| never_holds(&self.values, condition)) =>
                        {
                            if let Some(previous) = self.graph.previous.get(&content).copied() {
                                return Ok(Asked::Before(previous));
                            }
                        }
                        // The value depends on more than one content.
                        Some(Overlap::Meet {
                            conditions,
                            meet: Meet::Equal | Meet::Below(_) | Meet::Stop,
                        }) if !conditions.is_empty() => return Ok(Asked::Value(self.values.intern(part))),
                        None => return Ok(Asked::Value(self.values.intern(part))),
                        _ => {}
                    }
                }
                self.begin_counting();
                let looked = self.look(content, path);
                self.end_counting();
                match looked? {
                    Looked::Through(previous) => return Ok(Asked::Before(previous)),
                    // The definition gives a value of its own.
                    Looked::Value(value)
                        if self.inputs(value).is_none()
                            && !matches!(self.node(value), Node::ReadBack { .. } | Node::OverCeiling(_)) =>
                    {
                        return Ok(Asked::Value(value));
                    }
                    Looked::Value(_) | Looked::Over => {}
                }
            }
            None => {}
        }
        Ok(Asked::Value(self.values.intern(part)))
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

    /// The part of `value` at `path`, formed only where no join or condition
    /// has to be read for it, what it was copied from followed as `copied`
    /// says.
    fn part_of(&mut self, mut value: ValueId, mut path: Path, copied: Copied) -> Result<ValueId, StateFailure> {
        loop {
            if path.is_empty() {
                return Ok(value);
            }
            match self.node(value).clone() {
                Node::Construct { .. } => match self.field(value, path[0]) {
                    Some(field) => {
                        value = field;
                        path.remove(0);
                    }
                    None => return self.sub(value, path),
                },
                Node::Leaf { content, path: base }
                | Node::Header { content, path: base }
                | Node::OverCeiling(Unread::Leaf { content, path: base }) => {
                    let path = joined_path(base, &path);
                    return match copied {
                        Copied::Followed => self.asked(content, &path, Copied::Named),
                        Copied::Named => Ok(self.values.intern(Node::OverCeiling(Unread::Leaf { content, path }))),
                    };
                }
                Node::OverCeiling(Unread::Below { value: whole, path: base }) => {
                    value = whole;
                    path = joined_path(base, &path);
                }
                Node::Select { .. }
                | Node::Cond { .. }
                | Node::ReadBack { .. }
                | Node::OverCeiling(Unread::Joined { .. } | Unread::Place(_) | Unread::Element { .. }) => {
                    return Ok(self.values.intern(Node::OverCeiling(Unread::Below { value, path })));
                }
                _ => return self.sub(value, path),
            }
        }
    }

    /// The value at `path` below the join `value`, which stopped at the
    /// ceiling: what the join gives where each input is asked for that part.
    pub(super) fn below_joined(
        &mut self,
        join: IrBlockId,
        arms: Vec<ValueId>,
        path: &[Step],
    ) -> Result<ValueId, StateFailure> {
        let mut below = Vec::with_capacity(arms.len());
        for arm in arms {
            below.push(self.part_of(arm, path.to_vec(), Copied::Followed)?);
        }
        let asked = self.joined(join.index(), below)?;
        self.formed(asked)
    }

    /// The join that gives `value` and each of its inputs' values: also where
    /// it stopped at the ceiling, since what a join records of its inputs
    /// opens none of them [STATE-4]. `None` where no join gives it.
    pub(crate) fn joined_inputs(&mut self, value: ValueId) -> Result<Option<(IrBlockId, Vec<ValueId>)>, StateFailure> {
        match self.node(value).clone() {
            Node::Select { join, arms } => Ok(Some((join, arms))),
            Node::OverCeiling(Unread::Joined { join, arms }) => {
                let mut inputs = Vec::with_capacity(arms.len());
                for arm in arms {
                    inputs.push(self.formed(arm)?);
                }
                Ok(Some((join, inputs)))
            }
            _ => Ok(None),
        }
    }

    /// The value of what was `asked`.
    fn formed(&mut self, asked: ValueId) -> Result<ValueId, StateFailure> {
        match self.node(asked).clone() {
            Node::OverCeiling(Unread::Below { value, path }) => self.sub(value, path),
            Node::OverCeiling(Unread::Leaf { content, path }) => self.leaf(content, path),
            Node::OverCeiling(Unread::Joined { join, arms }) => {
                if let Some(value) = self.formed_joins.get(&asked) {
                    return Ok(*value);
                }
                let mut inputs = Inputs::default();
                let mut over = false;
                for arm in arms {
                    let value = self.formed(arm)?;
                    over = self.gather(&mut inputs, value);
                    if over {
                        break;
                    }
                }
                let formed = inputs.formed();
                let named = formed.first().and_then(|first| self.values.named(*first));
                let value = if over { asked } else { self.select(join.index(), formed)? };
                if let Some(named) = named {
                    self.values.note_named(value, named)?;
                }
                self.formed_joins.insert(asked, value);
                Ok(value)
            }
            _ => Ok(asked),
        }
    }
}

fn joined_path(mut base: Path, path: &[Step]) -> Path {
    base.extend_from_slice(path);
    base
}
