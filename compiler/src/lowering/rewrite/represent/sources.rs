//! The run phase's instruction sources ([`crate::IrBlock::sources`]): the
//! representing step gives each instruction the source node of the value
//! it defines, by the expanded phase's origins. A value is followed rather
//! than an instruction's position, since the step reorders and inserts
//! instructions within a statement.

use std::collections::HashMap;

use crate::{IrAnalysisInstruction, IrBlock, IrFunction, IrInstruction, IrNodeId, IrValueId};

/// The source node of each value an instruction of `function`, in the
/// expanded phase, defines: the instruction's node, and for a call's result
/// the call's own node.
pub(super) fn defined(function: &IrFunction) -> HashMap<IrValueId, IrNodeId> {
    let mut nodes = HashMap::new();
    for block in &function.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            match instruction {
                IrInstruction::Analysis(analysis) => {
                    for result in analysis.results() {
                        nodes.insert(result, origin.node);
                    }
                    if let IrAnalysisInstruction::Call { result, call }
                    | IrAnalysisInstruction::GuardedCall { result, call, .. } = analysis
                    {
                        nodes.insert(*result, call.site);
                    }
                }
                IrInstruction::Define { result, .. } => {
                    nodes.insert(*result, origin.node);
                }
                _ => {}
            }
        }
    }
    nodes
}

/// Gives each instruction of `block`, in the run phase, the node `defined`
/// gives the value it defines, if any.
pub(super) fn stamp(block: &mut IrBlock, defined: &HashMap<IrValueId, IrNodeId>) {
    block.sources = block
        .instructions
        .iter()
        .map(|instruction| match instruction {
            IrInstruction::Define { result, .. } => defined.get(result).copied(),
            _ => None,
        })
        .collect();
}
