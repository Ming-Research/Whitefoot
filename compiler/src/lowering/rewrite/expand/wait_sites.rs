//! Read-only locations for the wait restoration prototype's analysis walk.

use super::{Regions, RewriteFailure, contexts::Sites, statements};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrNodeId, IrRegionId, IrRegionKind};
use crate::semantic::{CheckedExpression, CheckedFunction, CheckedStatement};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum WaitSiteKind {
    Start { bound: bool },
    JoinBound,
    JoinActivation,
    AtomicExit { atomic: IrRegionId },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WaitSite {
    pub(crate) block: IrBlockId,
    pub(crate) index: usize,
    pub(crate) region: IrRegionId,
    pub(crate) node: IrNodeId,
    pub(crate) kind: WaitSiteKind,
}

pub(crate) fn wait_sites(form: &IrFunction, function: &CheckedFunction) -> Result<Vec<WaitSite>, RewriteFailure> {
    let regions = Regions::of(form)?;
    let statements = statements(function);
    let sites = Sites { function: form, regions: &regions, statements: &statements };
    let mut result = Vec::new();
    for (index, region) in form.analysis.regions.iter().enumerate() {
        let Some(node) = region.node else { continue };
        let id = IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?;
        let path = &form.analysis.nodes[node.index()];
        if function.waiting.context_starts.contains(path) {
            let (call, bound) = match sites.statement(id)? {
                CheckedStatement::Let { value: CheckedExpression::UserCall { call, .. }, .. } => (call, true),
                CheckedStatement::Evaluate { value: CheckedExpression::UserCall { call, .. }, .. }
                | CheckedStatement::DropExpression { value: CheckedExpression::UserCall { call, .. }, .. } => (call, false),
                _ => return Err(RewriteFailure::malformed()),
            };
            let body = &form.blocks[region.entry.index()];
            let index = body.instructions.iter().position(|instruction| {
                matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Call { call: emission, .. })
                    if form.analysis.nodes.get(emission.site.index()) == Some(call))
            }).ok_or(RewriteFailure::malformed())?;
            result.push(WaitSite { block: region.entry, index, region: id, node, kind: WaitSiteKind::Start { bound } });
            if bound {
                let plan = function.waiting.context_awaits.iter().find(|plan| plan.statement == *path)
                    .ok_or(RewriteFailure::Unsupported("bound context lacks its checked join plan"))?;
                if let Some((block, index, before)) = sites.await_point(id, plan.before)? {
                    let node = before.and_then(|path| form.analysis.nodes.iter().position(|other| other == path))
                        .and_then(IrNodeId::from_index).unwrap_or(node);
                    result.push(WaitSite { block, index, region: id, node, kind: WaitSiteKind::JoinBound });
                }
            }
        }
        if region.kind == IrRegionKind::Atomic {
            // A trailing `give` has only the transfer site recorded below.
            if let Some(last) = regions.children[index].last().copied()
                && form.analysis.regions[last.index()].kind == IrRegionKind::Statement
                && matches!(sites.statement(last)?, CheckedStatement::Give { .. })
            {
                continue;
            }
            if let Some(block) = sites.end(id)? {
                let body = &form.blocks[block.index()];
                let index = body.origins.iter().rposition(|origin| sites.within(origin.statement, id))
                    .map_or(0, |index| index + 1);
                result.push(WaitSite { block, index, region: id, node, kind: WaitSiteKind::AtomicExit { atomic: id } });
            }
            continue;
        }
        if !matches!(region.kind, IrRegionKind::Statement | IrRegionKind::Branch) {
            continue;
        }
        let checked = sites.statement(id)?;
        let (block, leaves_activation) = match checked {
            CheckedStatement::Return { .. } => (region.entry, true),
            CheckedStatement::PropagateLet { .. } => {
                let [_, error] = regions.own[id.index()].as_slice() else { return Err(RewriteFailure::malformed()) };
                (*error, true)
            }
            CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } | CheckedStatement::Give { .. } => {
                (region.entry, false)
            }
            _ => continue,
        };
        let body = &form.blocks[block.index()];
        let index = body.instructions.iter().zip(&body.origins).position(|(instruction, origin)| {
            origin.statement == id && matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Release { .. }))
        }).unwrap_or(body.instructions.len());
        let mut ancestor = region.parent;
        while let Some(candidate) = ancestor {
            let enclosing = &form.analysis.regions[candidate.index()];
            if enclosing.kind == IrRegionKind::Atomic && sites.leaves_atomic(id, candidate)? {
                result.push(WaitSite { block, index, region: id, node, kind: WaitSiteKind::AtomicExit { atomic: candidate } });
            }
            ancestor = enclosing.parent;
        }
        if leaves_activation {
            result.push(WaitSite { block, index, region: id, node, kind: WaitSiteKind::JoinActivation });
        }
    }
    Ok(result)
}
