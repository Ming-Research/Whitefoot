//! Where a function's contexts start and are joined and where control leaves
//! an atomic block, read from the analysis phase: the fact sources judge an
//! atomic statement's carried invariants at the edges [REL-3, SHARE-2].

use super::{Regions, RewriteFailure, contexts::Sites, statements};
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrNodeId, IrRegionId, IrRegionKind,
};
use crate::semantic::{CheckedFunction, CheckedStatement};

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

pub(crate) fn wait_sites(
    form: &IrFunction,
    function: &CheckedFunction,
) -> Result<Vec<WaitSite>, RewriteFailure> {
    let regions = Regions::of(form)?;
    let statements = statements(function);
    let sites = Sites {
        function: form,
        regions: &regions,
        statements: &statements,
    };
    let mut result = Vec::new();
    // [WAIT-3] Both instructions carry the starting statement's region.
    // Read the plan only for the executable site to cite at a delivery.
    for (block, body) in form.blocks.iter().enumerate() {
        let block = IrBlockId::from_index(block).ok_or(RewriteFailure::malformed())?;
        for (index, (instruction, origin)) in
            body.instructions.iter().zip(&body.origins).enumerate()
        {
            let region = origin.statement;
            let (node, kind) = match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::ContextStart { bound, .. }) => {
                    let node = form.analysis.regions[region.index()]
                        .node
                        .ok_or(RewriteFailure::malformed())?;
                    (node, WaitSiteKind::Start { bound: *bound })
                }
                IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait {
                    statement, ..
                }) => {
                    let path = &form.analysis.nodes[statement.index()];
                    let plan = function
                        .waiting
                        .context_awaits
                        .iter()
                        .find(|plan| plan.statement == *path)
                        .ok_or(RewriteFailure::unsupported(
                            "bound context lacks its checked join plan",
                        ))?;
                    let node = sites
                        .await_site(region, plan.before)?
                        .and_then(|site| form.analysis.nodes.iter().position(|other| other == site))
                        .and_then(IrNodeId::from_index)
                        .unwrap_or(*statement);
                    (node, WaitSiteKind::JoinBound)
                }
                _ => continue,
            };
            result.push(WaitSite {
                block,
                index,
                region,
                node,
                kind,
            });
        }
    }
    for (index, region) in form.analysis.regions.iter().enumerate() {
        let Some(node) = region.node else { continue };
        let id = IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?;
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
                let index = body
                    .origins
                    .iter()
                    .rposition(|origin| sites.within(origin.statement, id))
                    .map_or(0, |index| index + 1);
                result.push(WaitSite {
                    block,
                    index,
                    region: id,
                    node,
                    kind: WaitSiteKind::AtomicExit { atomic: id },
                });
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
                let [_, error] = regions.own[id.index()].as_slice() else {
                    return Err(RewriteFailure::malformed());
                };
                (*error, true)
            }
            CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. }
            | CheckedStatement::Give { .. } => (region.entry, false),
            _ => continue,
        };
        let body = &form.blocks[block.index()];
        let index = body
            .instructions
            .iter()
            .zip(&body.origins)
            .position(|(instruction, origin)| {
                origin.statement == id
                    && matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Release { .. })
                    )
            })
            .unwrap_or(body.instructions.len());
        let mut ancestor = region.parent;
        while let Some(candidate) = ancestor {
            let enclosing = &form.analysis.regions[candidate.index()];
            if enclosing.kind == IrRegionKind::Atomic && sites.leaves_atomic(id, candidate)? {
                result.push(WaitSite {
                    block,
                    index,
                    region: id,
                    node,
                    kind: WaitSiteKind::AtomicExit { atomic: candidate },
                });
            }
            ancestor = enclosing.parent;
        }
        if leaves_activation {
            result.push(WaitSite {
                block,
                index,
                region: id,
                node,
                kind: WaitSiteKind::JoinActivation,
            });
        }
    }
    Ok(result)
}
