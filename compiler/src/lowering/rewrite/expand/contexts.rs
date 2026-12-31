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
            by_path.insert(
                path,
                IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?,
            );
        }
    }
    let mut expansion = Expansion {
        function,
        regions,
        statements,
    };
    for planned in &waiting.context_awaits {
        let region = *by_path
            .get(&planned.statement)
            .ok_or(RewriteFailure::malformed())?;
        if let Some(site) = expansion.sites().await_site(region, planned.before)? {
            awaited.insert(site.clone());
        }
    }
    for (index, region) in expansion
        .function
        .analysis
        .regions
        .clone()
        .iter()
        .enumerate()
    {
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
        Sites {
            function: self.function,
            regions: self.regions,
            statements: self.statements,
        }
    }

    fn statement(&self, region: IrRegionId) -> Result<&'a CheckedStatement, RewriteFailure> {
        self.sites().statement(region)
    }

    /// A new value of the unit type.
    fn fresh_unit(&mut self) -> Result<IrValueId, RewriteFailure> {
        let ty = IrType::Checked(intern(self.function, CheckedType::Unit)?);
        let value =
            IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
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
    fn join(
        &mut self,
        region: IrRegionId,
        block: IrBlockId,
        exit: IrNodeId,
    ) -> Result<(), RewriteFailure> {
        let block = block.index();
        if !matches!(
            self.function.blocks[block].terminator,
            IrTerminator::Return { .. }
        ) {
            return Err(RewriteFailure::malformed());
        }
        let result = self.fresh_unit()?;
        let origin = self.origin(region)?;
        let body = &mut self.function.blocks[block];
        body.instructions.push(IrInstruction::Analysis(
            IrAnalysisInstruction::ContextJoin { result, exit },
        ));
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
    pub(super) fn statement(
        &self,
        region: IrRegionId,
    ) -> Result<&'a CheckedStatement, RewriteFailure> {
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
    pub(super) fn leaves_atomic(
        &self,
        inner: IrRegionId,
        region: IrRegionId,
    ) -> Result<bool, RewriteFailure> {
        match self.function.analysis.regions[inner.index()].kind {
            IrRegionKind::Statement => {}
            // [OP-14] a propagation's `Err` block returns.
            IrRegionKind::Branch => {
                return Ok(matches!(
                    self.statement(inner)?,
                    CheckedStatement::PropagateLet { .. }
                ));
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
                    if matches!(
                        self.function.analysis.regions[candidate.index()].kind,
                        IrRegionKind::Initializer(_)
                    ) {
                        return Ok(!self.within(candidate, region));
                    }
                    enclosing = self.function.analysis.regions[candidate.index()].parent;
                }
                Err(RewriteFailure::malformed())
            }
            _ => Ok(false),
        }
    }

    /// The executable statement whose entry awaits this spawn. The IR
    /// already places the delivery, including those at block end.
    pub(super) fn await_site(
        &self,
        region: IrRegionId,
        before: Option<u32>,
    ) -> Result<Option<&'a NodePath>, RewriteFailure> {
        let Some(offset) = before else {
            return Ok(None);
        };
        let parent = self.function.analysis.regions[region.index()]
            .parent
            .ok_or(RewriteFailure::malformed())?;
        let siblings = &self.regions.children[parent.index()];
        let index = siblings
            .iter()
            .position(|child| *child == region)
            .ok_or(RewriteFailure::malformed())?;
        let target = siblings
            .get(index + offset as usize)
            .ok_or(RewriteFailure::malformed())?;
        Ok(permission_site(self.statement(*target)?))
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
                _ => Err(RewriteFailure::unsupported("blocks of a statement")),
            },
            IrRegionKind::Branch | IrRegionKind::Initializer(_) => match self.statement(region)? {
                CheckedStatement::Match { arms, .. }
                | CheckedStatement::ValueMatchLet { arms, .. } => Ok(own.get(arms.len()).copied()),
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
