//! Instruction sources during representation. Moving an offset or a map
//! key to its point of use moves its source with it. Instructions built as
//! a group for later insertion take their source at the insertion site.

use crate::{IrBlock, IrInstruction, IrNodeId, IrValueId};

use super::RewriteFailure;

type Sourced = (IrInstruction, Option<IrNodeId>);

/// Each value with the instructions taken off the output to evaluate it.
pub(super) type Deferred = Vec<(IrValueId, Vec<Sourced>)>;

#[derive(Default)]
pub(super) struct Output {
    pub(super) instructions: Vec<IrInstruction>,
    pub(super) sources: Vec<Option<IrNodeId>>,
    pub(super) node: Option<IrNodeId>,
}

impl Output {
    pub(super) fn with_capacity(count: usize) -> Self {
        Self {
            instructions: Vec::with_capacity(count),
            sources: Vec::with_capacity(count),
            node: None,
        }
    }

    pub(super) fn push(&mut self, instruction: IrInstruction) {
        self.instructions.push(instruction);
        self.sources.push(self.node);
    }

    pub(super) fn pop(&mut self) -> Option<Sourced> {
        let instruction = self.instructions.pop()?;
        Some((
            instruction,
            self.sources
                .pop()
                .expect("each instruction has a source slot"),
        ))
    }

    pub(super) fn append(&mut self, deferred: &mut Vec<Sourced>) {
        for (instruction, node) in deferred.drain(..) {
            self.instructions.push(instruction);
            self.sources.push(node);
        }
    }

    pub(super) fn insert(&mut self, at: usize, group: Vec<IrInstruction>) {
        self.sources
            .splice(at..at, std::iter::repeat_n(self.node, group.len()));
        self.instructions.splice(at..at, group);
    }
}

/// Instructions emitted together for a split or its chunk's entry.
pub(in crate::lowering::rewrite) fn insert(
    block: &mut IrBlock,
    at: usize,
    node: IrNodeId,
    group: Vec<IrInstruction>,
) -> Result<(), RewriteFailure> {
    if at > block.instructions.len() || block.sources.len() != block.instructions.len() {
        return Err(RewriteFailure::malformed());
    }
    block
        .sources
        .splice(at..at, std::iter::repeat_n(Some(node), group.len()));
    block.instructions.splice(at..at, group);
    Ok(())
}
