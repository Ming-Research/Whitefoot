//! Contexts [WAIT-3]: the call of each spawn statement becomes the start of
//! a context, a bound spawn's binding is written where the checker's plan
//! awaits its context, and each return joins the activation's contexts
//! first.
//!
//! The plan names its await by statement position within the spawn's own
//! block, which the regions still give: the statements of a block are the
//! children of one region, in order.

use std::collections::{HashMap, HashSet};

use super::{Regions, RewriteFailure, intern};
use crate::lowering::builder::permission_site;
use crate::semantic::{CheckedExpression, CheckedFunction, CheckedStatement, CheckedType};
use crate::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrNodeId, IrOrigin, IrRegionId,
    IrRegionKind, IrTerminator, IrType, IrValueId, NodePath,
};

/// Expands every spawn statement of `function` and the joins its returns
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
    for start in &waiting.context_starts {
        let region = *by_path.get(start).ok_or(RewriteFailure::malformed())?;
        let before = waiting
            .context_awaits
            .iter()
            .find(|planned| planned.statement == *start)
            .map(|planned| planned.before);
        if let Some(site) = expansion.start(region, before)? {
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

/// Where a spawn's context is awaited: the block, the place in its body, and
/// the statement the await is placed before, if any.
type AwaitPoint<'a> = (IrBlockId, usize, Option<&'a NodePath>);

pub(super) struct Sites<'source, 'form> {
    pub(super) function: &'form IrFunction,
    pub(super) regions: &'source Regions,
    pub(super) statements: &'source HashMap<&'source NodePath, &'source CheckedStatement>,
}

struct Expansion<'a> {
    function: &'a mut IrFunction,
    regions: &'a Regions,
    statements: &'a HashMap<&'a NodePath, &'a CheckedStatement>,
}

impl<'a> Expansion<'a> {
    fn sites(&self) -> Sites<'a, '_> {
        Sites { function: self.function, regions: self.regions, statements: self.statements }
    }

    fn statement(&self, region: IrRegionId) -> Result<&'a CheckedStatement, RewriteFailure> {
        self.sites().statement(region)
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

    /// Replaces the spawned call of the statement `region` with the start of
    /// its context. A bound spawn's binding is written where `before` awaits
    /// it; an unbound one's context releases the result the statement
    /// discarded. Gives the permission site of the statement the await
    /// precedes, if it precedes one.
    fn start(
        &mut self,
        region: IrRegionId,
        before: Option<Option<u32>>,
    ) -> Result<Option<&'a NodePath>, RewriteFailure> {
        let (call_path, bound) = match self.statement(region)? {
            CheckedStatement::Let {
                value: CheckedExpression::UserCall { call, .. },
                ..
            } => (call, true),
            CheckedStatement::Evaluate {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::DropExpression {
                value: CheckedExpression::UserCall { call, .. },
                ..
            } => (call, false),
            _ => return Err(RewriteFailure::malformed()),
        };
        let block = self.function.analysis.regions[region.index()].entry.index();
        let nodes = &self.function.analysis.nodes;
        let position = self.function.blocks[block]
            .instructions
            .iter()
            .position(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                        if nodes.get(call.site.index()) == Some(call_path)
                )
            })
            .ok_or(RewriteFailure::malformed())?;
        let start = self.fresh_unit()?;
        let instructions = &mut self.function.blocks[block].instructions;
        let IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) =
            instructions[position].clone()
        else {
            return Err(RewriteFailure::malformed());
        };
        // The statement's own use of the result: the binding's write, or the
        // release of what it discards.
        let used = instructions[position + 1..]
            .iter()
            .position(|instruction| match instruction {
                IrInstruction::Analysis(
                    IrAnalysisInstruction::Write { value, .. }
                    | IrAnalysisInstruction::Discard { value, .. },
                ) => *value == result,
                _ => false,
            })
            .map(|offset| position + 1 + offset);
        let mut drops = Vec::new();
        let mut write = None;
        if let Some(used) = used {
            let origin = self.function.blocks[block].origins.remove(used);
            match self.function.blocks[block].instructions.remove(used) {
                IrInstruction::Analysis(IrAnalysisInstruction::Discard {
                    drops: discarded, ..
                }) if !bound => drops = discarded,
                instruction @ IrInstruction::Analysis(IrAnalysisInstruction::Write {
                    declares: true,
                    ..
                }) if bound => write = Some((instruction, origin)),
                _ => return Err(RewriteFailure::malformed()),
            }
        }
        self.function.blocks[block].instructions[position] =
            IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
                start,
                call,
                bound,
                drops,
            });
        if !bound {
            return Ok(None);
        }
        let (write, write_origin) = write.ok_or(RewriteFailure::malformed())?;
        let before = before.ok_or(RewriteFailure::malformed())?;
        // [WAIT-3] a context the plan joins at its block's end is awaited
        // only where control reaches that end, as today's lowering does: no
        // later statement names the binding, so its write goes with it.
        let Some((at_block, at, awaited)) = self.sites().await_point(region, before)? else {
            return Ok(None);
        };
        let origin = self.origin(region)?;
        let at_block = &mut self.function.blocks[at_block.index()];
        at_block.instructions.insert(at, write);
        at_block.origins.insert(at, write_origin);
        at_block.instructions.insert(
            at,
            IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait {
                result,
                start,
                statement: origin.node,
            }),
        );
        at_block.origins.insert(at, origin);
        Ok(awaited)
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

impl<'a> Sites<'a, '_> {
    pub(super) fn statement(&self, region: IrRegionId) -> Result<&'a CheckedStatement, RewriteFailure> {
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

    /// Whether the exit statement `inner` leaves the atomic statement
    /// `region`.
    pub(super) fn leaves_atomic(&self, inner: IrRegionId, region: IrRegionId) -> Result<bool, RewriteFailure> {
        match self.function.analysis.regions[inner.index()].kind {
            IrRegionKind::Statement => {}
            // [OP-14] a propagation's `Err` block returns.
            IrRegionKind::Branch => {
                return Ok(matches!(self.statement(inner)?, CheckedStatement::PropagateLet { .. }));
            }
            _ => return Ok(false),
        }
        match self.statement(inner)? {
            CheckedStatement::Return { .. } => Ok(true),
            // A loop exit leaves the statement when its loop encloses it.
            CheckedStatement::Break { target, .. } | CheckedStatement::Continue { target, .. } => {
                let inside = self
                    .function
                    .analysis
                    .regions
                    .iter()
                    .enumerate()
                    .any(|(index, candidate)| {
                        matches!(candidate.kind, IrRegionKind::Loop(id) | IrRegionKind::CountedLoop(id) if id == *target)
                            && IrRegionId::from_index(index).is_some_and(|id| self.within(id, region))
                    });
                Ok(!inside)
            }
            // A value initializer's `give` leaves the statement when the
            // initializer it ends encloses it.
            CheckedStatement::Give { .. } => {
                let mut enclosing = self.function.analysis.regions[inner.index()].parent;
                while let Some(candidate) = enclosing {
                    if matches!(self.function.analysis.regions[candidate.index()].kind, IrRegionKind::Initializer(_)) {
                        return Ok(!self.within(candidate, region));
                    }
                    enclosing = self.function.analysis.regions[candidate.index()].parent;
                }
                Err(RewriteFailure::malformed())
            }
            _ => Ok(false),
        }
    }

    /// Where the plan awaits the bound spawn `region`: before the statement
    /// `before` statements after it in its block, whose permission site is
    /// given, or at the block's end, ahead of the releases its block owes
    /// there; none where the block's last statement never reaches its end.
    pub(super) fn await_point(
        &self,
        region: IrRegionId,
        before: Option<u32>,
    ) -> Result<Option<AwaitPoint<'a>>, RewriteFailure> {
        let parent = self.function.analysis.regions[region.index()]
            .parent
            .ok_or(RewriteFailure::malformed())?;
        let siblings = &self.regions.children[parent.index()];
        let index = siblings
            .iter()
            .position(|sibling| *sibling == region)
            .ok_or(RewriteFailure::malformed())?;
        match before {
            Some(before) => {
                let target = *siblings
                    .get(index + before as usize)
                    .ok_or(RewriteFailure::malformed())?;
                let block = self.function.analysis.regions[target.index()].entry;
                let body = &self.function.blocks[block.index()];
                let at = body
                    .origins
                    .iter()
                    .position(|origin| self.within(origin.statement, target))
                    .unwrap_or(body.instructions.len());
                Ok(Some((block, at, permission_site(self.statement(target)?))))
            }
            None => {
                let last = *siblings.last().ok_or(RewriteFailure::malformed())?;
                let Some(block) = self.end(last)? else {
                    return Ok(None);
                };
                let body = &self.function.blocks[block.index()];
                let trailing = body
                    .origins
                    .iter()
                    .rev()
                    .take_while(|origin| origin.statement == parent)
                    .count();
                Ok(Some((block, body.instructions.len() - trailing, None)))
            }
        }
    }

    /// Whether `region` is `ancestor` or inside it.
    pub(super) fn within(&self, mut region: IrRegionId, ancestor: IrRegionId) -> bool {
        loop {
            if region == ancestor {
                return true;
            }
            match self.function.analysis.regions[region.index()].parent {
                Some(parent) => region = parent,
                None => return false,
            }
        }
    }

    /// The block control is in after the statement `region`, if it can
    /// reach the next statement.
    pub(super) fn end(&self, region: IrRegionId) -> Result<Option<IrBlockId>, RewriteFailure> {
        let own = &self.regions.own[region.index()];
        let entry = self.function.analysis.regions[region.index()].entry;
        match self.function.analysis.regions[region.index()].kind {
            IrRegionKind::Statement => match self.statement(region)? {
                CheckedStatement::Return { .. }
                | CheckedStatement::Break { .. }
                | CheckedStatement::Continue { .. } => Ok(None),
                _ if own.is_empty() => Ok(Some(entry)),
                _ => Err(RewriteFailure::Unsupported("blocks of a statement")),
            },
            IrRegionKind::Branch | IrRegionKind::Initializer(_) => match self.statement(region)? {
                CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                    Ok(own.get(arms.len()).copied())
                }
                // A propagation goes on in its `Ok` block.
                CheckedStatement::PropagateLet { .. } => Ok(own.first().copied()),
                _ => Err(RewriteFailure::malformed()),
            },
            IrRegionKind::Loop(_) => Ok(own.get(1).copied()),
            IrRegionKind::CountedLoop(_) => Ok(own.last().copied()),
            // An atomic statement's block ends where its last statement
            // does; its own releases follow there.
            IrRegionKind::Atomic => match self.regions.children[region.index()].last() {
                Some(last) => self.end(*last),
                None => Ok(Some(entry)),
            },
            IrRegionKind::Body | IrRegionKind::Arm => Err(RewriteFailure::malformed()),
        }
    }

}
