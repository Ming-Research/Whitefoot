//! [WAIT-3] Starts and deliveries are already in the analysis phase.
//! Keep permission sites tied to executable statements and join the
//! activation's contexts at each exit.

use std::collections::{HashMap, HashSet};

use super::{Regions, RewriteFailure, intern};
use crate::lowering::builder::permission_site;
use crate::semantic::{CheckedFunction, CheckedStatement, CheckedType};
use crate::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrNodeId, IrOrigin, IrRegionId,
    IrRegionKind, IrTerminator, IrType, IrValueId, NodePath,
};

/// Expands the joins the returns of `function`
/// owe. Gives the permission site of each statement an await precedes.
pub(super) fn contexts(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
) -> Result<HashSet<NodePath>, RewriteFailure> {
    let mut awaited = HashSet::new();
    let waiting = &checked.waiting;
    if waiting.context_starts.is_empty() {
        return Ok(awaited);
    }
    let mut by_path = HashMap::new();
    for (index, region) in function.analysis.regions.iter().enumerate() {
        if let Some(node) = region.node {
            let path = function
                .analysis
                .nodes
                .get(node.index())
                .ok_or(RewriteFailure::malformed())?
                .clone();
            by_path.insert(path, IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?);
        }
    }
    let mut expansion = Expansion {
        function,
        regions,
        statements,
    };
    for planned in &waiting.context_awaits {
        let Some(offset) = planned.before else { continue };
        let region = *by_path.get(&planned.statement).ok_or(RewriteFailure::malformed())?;
        let parent = expansion.function.analysis.regions[region.index()].parent.ok_or(RewriteFailure::malformed())?;
        let siblings = &regions.children[parent.index()];
        let index = siblings.iter().position(|child| *child == region).ok_or(RewriteFailure::malformed())?;
        let target = siblings.get(index + offset as usize).ok_or(RewriteFailure::malformed())?;
        if let Some(site) = permission_site(expansion.statement(*target)?) {
            awaited.insert(site.clone());
        }
    }
    for (index, region) in expansion.function.analysis.regions.clone().iter().enumerate() {
        let id = IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?;
        if !matches!(region.kind, IrRegionKind::Statement | IrRegionKind::Branch) {
            continue;
        }
        match (region.kind, expansion.statement(id)?) {
            (IrRegionKind::Statement, CheckedStatement::Return { .. }) => {
                let exit = expansion.origin(id)?.node;
                expansion.join(id, region.entry, exit)?;
            }
            // [OP-14] a propagation's `Err` block returns from the activation
            // at the `?` that propagates.
            (IrRegionKind::Branch, CheckedStatement::PropagateLet { context, .. }) => {
                let error = match expansion.regions.own[index].as_slice() {
                    [_, error] => *error,
                    _ => return Err(RewriteFailure::malformed()),
                };
                let exit = expansion.node_of(&context.node_path)?;
                expansion.join(id, error, exit)?;
            }
            _ => {}
        }
    }
    Ok(awaited)
}

struct Expansion<'a> {
    function: &'a mut IrFunction,
    regions: &'a Regions,
    statements: &'a HashMap<&'a NodePath, &'a CheckedStatement>,
}

impl<'a> Expansion<'a> {
    fn statement(&self, region: IrRegionId) -> Result<&'a CheckedStatement, RewriteFailure> {
        let node = self.function.analysis.regions[region.index()]
            .node
            .ok_or(RewriteFailure::malformed())?;
        let path = self
            .function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())?;
        self.statements
            .get(path)
            .copied()
            .ok_or(RewriteFailure::malformed())
    }

    /// A new value of the unit type.
    fn fresh_unit(&mut self) -> Result<IrValueId, RewriteFailure> {
        let ty = IrType::Checked(intern(self.function, CheckedType::Unit)?);
        let value = IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
        self.function.values.push(ty);
        Ok(value)
    }

    /// The origin of every instruction a statement region's own node gives.
    fn origin(&self, region: IrRegionId) -> Result<IrOrigin, RewriteFailure> {
        Ok(IrOrigin {
            node: self.function.analysis.regions[region.index()]
                .node
                .ok_or(RewriteFailure::malformed())?,
            statement: region,
        })
    }

    /// Joins every context before the statement `region` leaves the
    /// activation from `block`, at the source node `exit`.
    fn join(&mut self, region: IrRegionId, block: IrBlockId, exit: IrNodeId) -> Result<(), RewriteFailure> {
        let block = block.index();
        if !matches!(self.function.blocks[block].terminator, IrTerminator::Return { .. }) {
            return Err(RewriteFailure::malformed());
        }
        let result = self.fresh_unit()?;
        let origin = self.origin(region)?;
        let body = &mut self.function.blocks[block];
        body.instructions
            .push(IrInstruction::Analysis(IrAnalysisInstruction::ContextJoin { result, exit }));
        body.origins.push(origin);
        Ok(())
    }

    /// The node of source path `path`, which the function's node table gains
    /// if it lacks it.
    fn node_of(&mut self, path: &NodePath) -> Result<IrNodeId, RewriteFailure> {
        let nodes = &mut self.function.analysis.nodes;
        let index = match nodes.iter().position(|known| known == path) {
            Some(index) => index,
            None => {
                nodes.push(path.clone());
                nodes.len() - 1
            }
        };
        IrNodeId::from_index(index).ok_or(RewriteFailure::malformed())
    }
}
