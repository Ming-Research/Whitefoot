//! What a call wrote over a place [DIAG-1, EFF-5]: the value the place held
//! before it, for a repair that names the call.

use std::collections::HashMap;

use super::compare::{Overlap, compare};
use super::values::{Node, Path, Step, ValueId};
use super::{State, StateFailure};
use crate::ir::{
    IrAnalysisCall, IrAnalysisInstruction, IrBlockId, IrInstruction, IrRootId, IrValueId,
};
use crate::semantic::calls::Entries;

/// The call whose declared row reaches a place, for which it leaves a value
/// only its type describes.
#[derive(Clone, Debug)]
pub(crate) struct Overwritten<'f> {
    pub(crate) call: &'f IrAnalysisCall,
    pub(crate) block: IrBlockId,
    /// The argument through which the row reaches the place.
    pub(crate) position: usize,
    /// The path the row writes below that argument's referent, as a read
    /// writes it.
    pub(crate) written: String,
    /// Whether the row of the callee's exhibited writes [EFF-2] leaves the
    /// place alone.
    pub(crate) narrowable: bool,
    /// What the place held before the call.
    before: ValueId,
}

/// The values some values stand for once every call between is taken to have
/// left the place alone.
#[derive(Debug, Default)]
pub(crate) struct Before<'f> {
    /// What decides each value: the call that left it, and the values it is
    /// one of.
    links: HashMap<ValueId, (Option<Overwritten<'f>>, Vec<ValueId>)>,
    /// The values in the order they were found.
    order: Vec<ValueId>,
    bases: HashMap<ValueId, ValueId>,
}

impl<'f> Before<'f> {
    /// The value `value` was before the calls, `value` itself where no call
    /// left it or where the paths to it do not agree on one.
    pub(crate) fn base(&self, value: ValueId) -> ValueId {
        self.bases.get(&value).copied().unwrap_or(value)
    }

    /// The calls that `values` are taken back over.
    pub(crate) fn calls(&self, values: &[ValueId]) -> Vec<&Overwritten<'f>> {
        let mut pending = values.to_vec();
        let mut walked = std::collections::HashSet::new();
        let mut calls = Vec::new();
        while let Some(value) = pending.pop() {
            if self.base(value) == value || !walked.insert(value) {
                continue;
            }
            if let Some((call, next)) = self.links.get(&value) {
                calls.extend(call);
                pending.extend(next);
            }
        }
        calls
    }

    /// Settles the value each stands for. A value is itself where the ones it
    /// is one of stand for different values, which holds for good once found,
    /// so this ends.
    fn settle(&mut self) {
        let mut own = std::collections::HashSet::new();
        for value in &self.order {
            if self.links[value].1.is_empty() {
                own.insert(*value);
                self.bases.insert(*value, *value);
            }
        }
        loop {
            let mut changed = false;
            for value in self.order.iter().rev() {
                if own.contains(value) {
                    continue;
                }
                // One not known yet is only reached again through a loop.
                let mut found = self.links[value]
                    .1
                    .iter()
                    .filter_map(|next| self.bases.get(next).copied())
                    .filter(|base| base != value);
                let Some(first) = found.next() else { continue };
                let base = if found.all(|base| base == first) {
                    first
                } else {
                    *value
                };
                if base == *value {
                    own.insert(*value);
                }
                changed |= self.bases.insert(*value, base) != Some(base);
            }
            if !changed {
                return;
            }
        }
    }
}

impl<'f> State<'f> {
    /// What each of `values` was before the calls that left it, over joins and
    /// loops where every path to it agrees; no call is taken back whose block
    /// dominates `since`, where one is given.
    pub(crate) fn before_calls(
        &mut self,
        values: &[ValueId],
        since: Option<IrBlockId>,
    ) -> Result<Before<'f>, StateFailure> {
        let mut before = Before::default();
        let mut pending = values.to_vec();
        while let Some(value) = pending.pop() {
            if before.links.contains_key(&value) {
                continue;
            }
            let (call, next) = match self.values.node(value).clone() {
                Node::Fresh { content, path } => {
                    match self
                        .overwritten(content, &path)?
                        .filter(|call| since.is_none_or(|since| !self.dominates(call.block, since)))
                    {
                        Some(call) => {
                            let next = vec![call.before];
                            (Some(call), next)
                        }
                        None => (None, Vec::new()),
                    }
                }
                Node::Select { arms, .. } => (None, arms),
                Node::Cond {
                    then, otherwise, ..
                } => (None, vec![then, otherwise]),
                Node::Header { content, path } => (None, self.entering_header(content, &path)?),
                _ => (None, Vec::new()),
            };
            pending.extend(&next);
            before.order.push(value);
            before.links.insert(value, (call, next));
        }
        before.settle();
        Ok(before)
    }

    /// What the loop header's `content` holds at `path` on each edge into the
    /// header; none where it is a reference, whose own length no call leaves.
    fn entering_header(
        &mut self,
        content: IrValueId,
        path: &Path,
    ) -> Result<Vec<ValueId>, StateFailure> {
        let (Some(root), Some((block, None))) =
            (self.content_root(content), self.definition(content))
        else {
            return Ok(Vec::new());
        };
        if self.root_named(root)?.is_none() {
            return Ok(Vec::new());
        }
        let Some(header) = IrBlockId::from_index(block) else {
            return Ok(Vec::new());
        };
        let mut values = Vec::new();
        for edge in self
            .arm_edges(header)
            .into_iter()
            .chain(self.back_edges(header))
        {
            match self.value_at(self.end(edge.from), root, path)? {
                Some(value) => values.push(value),
                None => return Ok(Vec::new()),
            }
        }
        Ok(values)
    }

    /// The call that defines `content`, where its row reaches `path` through
    /// arguments that each name one place.
    fn overwritten(
        &mut self,
        content: IrValueId,
        path: &[Step],
    ) -> Result<Option<Overwritten<'f>>, StateFailure> {
        let form = self.form;
        let (Some(root), Some((block, Some(index)))) =
            (self.content_root(content), self.definition(content))
        else {
            return Ok(None);
        };
        let Some(IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })) = form
            .blocks
            .get(block)
            .and_then(|block| block.instructions.get(index))
        else {
            return Ok(None);
        };
        let (Some(previous), Some(block)) = (
            self.graph.previous.get(&content).copied(),
            IrBlockId::from_index(block),
        ) else {
            return Ok(None);
        };
        let Some(arguments) = self.written_arguments(call, root)? else {
            return Ok(None);
        };
        let callees = self.callees;
        let Some(callee) = callees.get(call.callee.0 as usize) else {
            return Ok(None);
        };
        let mut reached = None;
        let mut narrowable = call.formal_effects.is_none();
        for (position, naming) in arguments {
            let Some(target) = self
                .placed(&[naming])?
                .and_then(|mut targets| targets.pop())
            else {
                return Ok(None);
            };
            if target.0 != root {
                continue;
            }
            let entries = call
                .row(callee, position, Entries::Writes)
                .unwrap_or_default();
            let Some(paths) = self.row_paths(call, &entries, &target, Some(previous))? else {
                return Ok(None);
            };
            let Some(written) = paths
                .iter()
                .find(|written| compare(path, written) != Overlap::Disjoint)
            else {
                continue;
            };
            // A row that writes nothing through the argument names it whole.
            let exhibited = callee
                .parameter_exhibited_writes
                .as_ref()
                .and_then(|exhibited| exhibited.get(position));
            narrowable &= match exhibited {
                None => false,
                Some(entries) if entries.is_empty() => true,
                Some(entries) => self
                    .row_paths(call, entries, &target, Some(previous))?
                    .is_some_and(|paths| {
                        paths
                            .iter()
                            .all(|written| compare(path, written) == Overlap::Disjoint)
                    }),
            };
            if reached.is_none() {
                let Some(text) = self.below_argument(root, &target, written)? else {
                    return Ok(None);
                };
                reached = Some((position, text));
            }
        }
        let Some((position, written)) = reached else {
            return Ok(None);
        };
        let before = self.leaf(previous, path.to_vec())?;
        Ok(Some(Overwritten {
            call,
            block,
            position,
            written,
            narrowable,
            before,
        }))
    }

    /// The steps `written` takes below the place `target`, as a read writes
    /// them; `None` where one is no step a row's reader can write by its name.
    fn below_argument(
        &mut self,
        root: IrRootId,
        target: &super::targets::Target,
        written: &[Step],
    ) -> Result<Option<String>, StateFailure> {
        let Some(whole) = self.target_path(target)? else {
            return Ok(None);
        };
        let Some(below) = written.strip_prefix(whole.as_slice()) else {
            return Ok(None);
        };
        if below.is_empty() {
            return Ok(Some(String::new()));
        }
        if !below.iter().all(|step| {
            matches!(
                step,
                Step::Field(_) | Step::Payload { .. } | Step::Deref | Step::Measure(_)
            )
        }) {
            return Ok(None);
        }
        let Some(start) = self.root_named(root)? else {
            return Ok(None);
        };
        let ty = self
            .types
            .walk(start, &whole, |value| self.values.named(value))?
            .ty();
        Ok(ty.map(|ty| self.path_text(ty, below)))
    }
}
