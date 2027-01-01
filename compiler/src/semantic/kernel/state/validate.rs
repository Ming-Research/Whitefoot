//! The state's own checks: each selection has one arm per arm of its join,
//! a value has one checked type, which is both its IR value's type and the
//! type of each place it is held at, the root's type walked down the place's
//! path, every step of which selects a part of that type (checked as each
//! value is formed); each condition names an arm its join has or compares
//! integers of one known type, and a fact names only values defined where it holds.

use std::collections::HashSet;

use super::facts::Fact;
use super::graph::Def;
use super::values::{Condition, Node, Taken, Unread, ValueId};
use super::{State, StateFailure};
use crate::ir::IrValueId;
use crate::semantic::model::CheckedType;

/// What a value needs defined before it exists.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Anchor {
    Value(IrValueId),
    /// A selection exists where its join begins.
    Join(usize),
}

/// Where a fact is held: where a block begins, or where it ends.
#[derive(Clone, Copy)]
enum At {
    Entry(usize),
    End(usize),
}

impl State<'_> {
    /// Checks the state formed so far and every block's entry facts.
    pub(crate) fn validate(&mut self) -> Result<(), StateFailure> {
        for node in self.values.nodes() {
            match node {
                Node::Select { join, arms } | Node::OverCeiling(Unread::Joined { join, arms }) => {
                    let edges = self.graph.arms(join.index()).len();
                    if arms.len() != edges {
                        return Err(StateFailure(format!(
                            "a selection at block {} has {} arms for {edges} edges",
                            join.0,
                            arms.len()
                        )));
                    }
                }
                Node::Cond { conditions, .. } => {
                    for condition in conditions {
                        if let Condition::Taken { join, arm } = condition {
                            let edges = self.graph.arms(join.index()).len();
                            if *arm >= edges {
                                return Err(StateFailure(format!(
                                    "a condition names arm {arm} of the {edges} edges of block {}",
                                    join.0
                                )));
                            }
                        }
                        let mut integer = None;
                        for operand in condition.operands() {
                            match (self.values.ty(operand), integer) {
                                (None, _) => {
                                    return Err(StateFailure(format!(
                                        "a condition {condition:?} compares a value of no known type"
                                    )));
                                }
                                (Some(CheckedType::Integer(ty)), None) => integer = Some(ty),
                                (Some(CheckedType::Integer(ty)), Some(known)) if ty == known => {}
                                (Some(other), _) => {
                                    return Err(StateFailure(format!(
                                        "a condition {condition:?} compares a value of {other:?}"
                                    )));
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let entries = self.entry_facts()?;
        for block in self.graph.order.clone() {
            for fact in entries.get(block).into_iter().flatten() {
                self.check_fact(fact, At::Entry(block))?;
            }
        }
        Ok(())
    }

    fn check_fact(&self, fact: &Fact, at: At) -> Result<(), StateFailure> {
        let Fact::Guarded { condition, fact } = fact else {
            return self.check_named(fact, at);
        };
        let mut seen = HashSet::from([*condition]);
        let mut pending = vec![*condition];
        while let Some(condition) = pending.pop() {
            let condition = self.condition(condition)?;
            let edges = self.graph.arms(condition.join.index());
            for (arms, further) in &condition.alternatives {
                for arm in arms {
                    let edge = edges.get(*arm).ok_or_else(|| {
                        StateFailure(format!(
                            "a fact {fact:?} is under an arm the join {condition:?} lacks"
                        ))
                    })?;
                    if further.is_none() {
                        self.check_named(fact, At::End(edge.from))?;
                    }
                }
                pending.extend(further.filter(|further| seen.insert(*further)));
            }
        }
        Ok(())
    }

    /// Whether what `fact`, under no join's condition, names is defined at
    /// `at`.
    fn check_named(&self, fact: &Fact, at: At) -> Result<(), StateFailure> {
        for value in fact.values() {
            let mut anchors = Vec::new();
            self.anchors(value, &mut HashSet::new(), &mut anchors);
            for anchor in anchors {
                if !self.anchored(anchor, at) {
                    return Err(StateFailure(format!(
                        "a fact {fact:?} names {anchor:?}, which is not defined where it holds"
                    )));
                }
            }
        }
        Ok(())
    }

    /// What the definition of `value` names, each value in `seen` once.
    fn anchors(&self, value: ValueId, seen: &mut HashSet<ValueId>, anchors: &mut Vec<Anchor>) {
        if !seen.insert(value) {
            return;
        }
        let path_anchors = |path: &[super::values::Step],
                            seen: &mut HashSet<ValueId>,
                            anchors: &mut Vec<Anchor>| {
            for step in path {
                match *step {
                    super::values::Step::Index(index)
                    | super::values::Step::Key(index)
                    | super::values::Step::Entries(index)
                    | super::values::Step::Page(index)
                    | super::values::Step::Tail(index) => {
                        self.anchors(index, seen, anchors);
                    }
                    super::values::Step::Range { start, end } => {
                        self.anchors(start, seen, anchors);
                        self.anchors(end, seen, anchors);
                    }
                    super::values::Step::Part {
                        length: Some(length),
                        ..
                    } => self.anchors(length, seen, anchors),
                    _ => {}
                }
            }
        };
        match self.values.node(value) {
            Node::Opaque(value) => anchors.push(Anchor::Value(*value)),
            Node::Operation { operands, .. } => {
                for operand in operands {
                    self.anchors(*operand, seen, anchors);
                }
            }
            Node::Construct { fields, .. } => {
                for field in fields {
                    self.anchors(*field, seen, anchors);
                }
            }
            Node::Entry { path, .. } => path_anchors(path, seen, anchors),
            Node::Leaf { content, path }
            | Node::Header { content, path }
            | Node::Fresh { content, path } => {
                anchors.push(Anchor::Value(*content));
                path_anchors(path, seen, anchors);
            }
            Node::Sub { value, path } => {
                self.anchors(*value, seen, anchors);
                path_anchors(path, seen, anchors);
            }
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                for condition in conditions {
                    if let Condition::Taken { join, .. } = condition {
                        anchors.push(Anchor::Join(join.index()));
                    }
                    for operand in condition.operands() {
                        self.anchors(operand, seen, anchors);
                    }
                }
                self.anchors(*then, seen, anchors);
                self.anchors(*otherwise, seen, anchors);
            }
            Node::Target { content, .. } => anchors.push(Anchor::Value(*content)),
            Node::ReadBack { read, .. }
            | Node::OverCeiling(Unread::Place(read) | Unread::Element { window: read, .. }) => {
                self.anchors(read.reference, seen, anchors);
                path_anchors(&read.path, seen, anchors);
                anchors.extend(
                    read.contents
                        .iter()
                        .map(|(_, content)| Anchor::Value(*content)),
                );
                if let Node::OverCeiling(Unread::Element { taken, below, .. }) =
                    self.values.node(value)
                {
                    path_anchors(below, seen, anchors);
                    if let Taken::At(index) = taken {
                        self.anchors(*index, seen, anchors);
                    }
                }
            }
            Node::OverCeiling(Unread::Leaf { content, path }) => {
                anchors.push(Anchor::Value(*content));
                path_anchors(path, seen, anchors);
            }
            Node::OverCeiling(Unread::Below { value, path }) => {
                self.anchors(*value, seen, anchors);
                path_anchors(path, seen, anchors);
            }
            Node::OverCeiling(Unread::Joined { join, .. }) | Node::Select { join, .. } => {
                anchors.push(Anchor::Join(join.index()))
            }
            Node::Sum { terms, .. } => {
                for (value, _) in terms {
                    self.anchors(*value, seen, anchors);
                }
            }
            Node::Product(factors) => {
                for factor in factors {
                    self.anchors(*factor, seen, anchors);
                }
            }
            Node::InIteration { value, .. } => self.anchors(*value, seen, anchors),
            Node::Constant(_)
            | Node::ConstGeneric(_)
            | Node::Identity { .. }
            | Node::DerivedConst(_)
            | Node::NamedConst(_)
            | Node::Unspecified
            | Node::UnspecifiedEnd { .. }
            | Node::Iteration(_)
            | Node::Binder(_) => {}
            #[cfg(test)]
            Node::WaitParameter(_) => {}
        }
    }

    /// Whether `anchor` is defined where a fact is held.
    fn anchored(&self, anchor: Anchor, at: At) -> bool {
        let (block, entry) = match at {
            At::Entry(block) => (block, true),
            At::End(block) => (block, false),
        };
        match anchor {
            Anchor::Join(join) => self.reached_through(join, block),
            Anchor::Value(value) => match self.graph.defs.get(value.index()).copied().flatten() {
                Some(Def::Parameter { block: defined, .. }) => self.reached_through(defined, block),
                Some(Def::Instruction { block: defined, .. }) => {
                    self.reached_through(defined, block) && !(entry && defined == block)
                }
                None => false,
            },
        }
    }

    /// Whether every arrival at `block` passed `defined`: it dominates
    /// `block`, or every arm the joins on the way do not leave out [STATE-4]
    /// comes through it. Of the blocks that dominate `block`, the join asked
    /// is the first after the fork `defined` is below.
    fn reached_through(&self, defined: usize, block: usize) -> bool {
        let mut asked = HashSet::from([block]);
        let mut pending = vec![block];
        while let Some(block) = pending.pop() {
            if self.graph.dominates(defined, block) {
                continue;
            }
            if self.graph.dominates(block, defined) {
                return false;
            }
            let mut join = block;
            while let Some(fork) = self.graph.idom_of(join)
                && !self.graph.dominates(fork, defined)
            {
                join = fork;
            }
            let left_out =
                crate::ir::IrBlockId::from_index(join).map_or(&[][..], |join| self.left_out(join));
            let arms = self.graph.arms(join);
            let taken = arms
                .iter()
                .enumerate()
                .filter(|(arm, _)| !left_out.contains(arm));
            // A block asked before is one an arm of its own comes back to.
            pending.extend(
                taken
                    .map(|(_, edge)| edge.from)
                    .filter(|from| asked.insert(*from)),
            );
        }
        true
    }
}
