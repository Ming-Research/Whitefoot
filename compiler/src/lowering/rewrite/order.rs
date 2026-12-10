//! Ordering: the blocks of a run-phase function in the order today's
//! lowering allocates them.
//!
//! Block order is not a name in the run phase: a counted loop's range is a
//! run of block indices, the work estimate and loop depths read index order,
//! and the backend emits blocks in it. The order the expanding step wrote
//! down ([`Layout`]) is restored here, and each counted loop's range is read
//! from it.
//!
//! The source calls are listed in the order of their sites in the source,
//! which is the order today's lowering meets them in its walk of the
//! statements; the representing step meets them in block order, which puts
//! a later arm's call before a call nested in an earlier arm.

use super::RewriteFailure;
use super::expand::Layout;
use crate::{IrBlockId, IrCountedRange, IrFunction, IrPhase, IrTerminator};

/// Puts `function`'s blocks in `layout`'s order and records its counted
/// loops' ranges.
pub(crate) fn order(function: &mut IrFunction, layout: &Layout) -> Result<(), RewriteFailure> {
    super::expect_phase(function, IrPhase::Run)?;
    let count = function.blocks.len();
    if layout.order.len() != count {
        return Err(RewriteFailure::malformed());
    }
    let mut position = vec![None; count];
    for (new, old) in layout.order.iter().enumerate() {
        let slot = position
            .get_mut(old.index())
            .ok_or(RewriteFailure::malformed())?;
        if slot.replace(IrBlockId::from_index(new).ok_or(RewriteFailure::malformed())?).is_some() {
            return Err(RewriteFailure::malformed());
        }
    }
    let position = position
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or(RewriteFailure::malformed())?;
    let renumber = |block: IrBlockId| position[block.index()];
    let mut blocks = std::mem::take(&mut function.blocks)
        .into_iter()
        .map(Some)
        .collect::<Vec<_>>();
    function.blocks = layout
        .order
        .iter()
        .map(|old| blocks[old.index()].take().ok_or(RewriteFailure::malformed()))
        .collect::<Result<Vec<_>, _>>()?;
    for block in &mut function.blocks {
        match &mut block.terminator {
            IrTerminator::Unreachable | IrTerminator::Return { .. } => {}
            IrTerminator::Jump { target, .. } => *target = renumber(*target),
            IrTerminator::Match { targets, .. } => {
                for target in targets {
                    target.block = renumber(target.block);
                }
            }
            IrTerminator::IntegerMatch {
                targets, default, ..
            } => {
                for target in targets {
                    target.block = renumber(target.block);
                }
                if let Some(default) = default {
                    *default = renumber(*default);
                }
            }
        }
    }
    // Each atomic statement's lock ledger reads the blocks in their final
    // order, as today's lowering renders it once the statement is lowered.
    let blocks = &function.blocks;
    for ledger in &layout.ledgers {
        let mut ledger = ledger.clone();
        ledger.renumber(renumber);
        function.lock_ledger.extend(ledger.render(&function.name, blocks.len(), |block| {
            blocks.get(block.index()).map(|block| &block.terminator)
        }));
    }
    // By the source of the call each defines, as today's lowering lists them.
    let sources = function
        .sourced_calls()
        .into_iter()
        .map(|(_, result, path)| (result, path.clone()))
        .collect::<std::collections::HashMap<_, _>>();
    let mut source_calls = std::mem::take(&mut function.source_calls);
    source_calls.sort_by(|first, second| sources.get(&first.result).cmp(&sources.get(&second.result)));
    function.source_calls = source_calls;
    function.counted_ranges = layout
        .counted
        .iter()
        .filter(|counted| counted.ranged)
        .map(|counted| IrCountedRange {
            blocks: counted.blocks.clone(),
            continuation: renumber(counted.continuation),
            lower: counted.lower,
            upper: counted.upper,
        })
        .collect();
    Ok(())
}
