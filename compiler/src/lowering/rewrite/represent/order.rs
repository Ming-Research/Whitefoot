//! The order a function's blocks are rewritten in, and which of them a jump
//! enters or dominates.

use std::collections::HashSet;

use crate::{IrBlock, IrBlockId, IrTerminator};

/// The blocks a terminator may enter, in its order.
pub(super) fn successors(terminator: &IrTerminator) -> Vec<IrBlockId> {
    match terminator {
        IrTerminator::Unreachable | IrTerminator::Return { .. } => Vec::new(),
        IrTerminator::Jump { target, .. } => vec![*target],
        IrTerminator::Match { targets, .. } => targets.iter().map(|target| target.block).collect(),
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => targets
            .iter()
            .map(|target| target.block)
            .chain(*default)
            .collect(),
    }
}

/// Every block, each after the blocks that reach it other than by a back
/// edge: the reverse postorder of a walk that takes each block's successors
/// last first, which keeps a branch's arms in order, then the blocks no
/// edge from the entry reaches, in index order.
pub(super) fn processing_order(blocks: &[IrBlock]) -> Vec<usize> {
    let count = blocks.len();
    let mut order = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    if count > 0 {
        let mut stack = vec![(0_usize, successors(&blocks[0].terminator))];
        visited[0] = true;
        while let Some((block, next)) = stack.last_mut() {
            if let Some(successor) = next.pop().map(|target| target.index()) {
                if successor < count && !visited[successor] {
                    visited[successor] = true;
                    stack.push((successor, successors(&blocks[successor].terminator)));
                }
            } else {
                order.push(*block);
                stack.pop();
            }
        }
    }
    order.reverse();
    order.extend((0..count).filter(|block| !visited[*block]));
    order
}

/// The blocks reachable from the entry, in reverse postorder.
pub(super) fn reverse_postorder(blocks: &[IrBlock]) -> Vec<usize> {
    let count = blocks.len();
    let mut order = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    if count == 0 {
        return order;
    }
    let mut stack = vec![(0_usize, 0_usize)];
    visited[0] = true;
    while let Some((block, cursor)) = stack.last_mut() {
        let next = successors(&blocks[*block].terminator);
        if let Some(successor) = next.get(*cursor).map(|target| target.index()) {
            *cursor += 1;
            if successor < count && !visited[successor] {
                visited[successor] = true;
                stack.push((successor, 0));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    order
}

/// Whether each block, or a block that dominates it, is entered by a jump:
/// a join or a loop header, past which a binding is taken to no longer hold
/// the function's own parameter. A block an expansion `added` is not one.
pub(super) fn rejoined(blocks: &[IrBlock], added: &HashSet<IrBlockId>) -> Vec<bool> {
    let count = blocks.len();
    let order = reverse_postorder(blocks);
    let mut position = vec![usize::MAX; count];
    for (index, block) in order.iter().enumerate() {
        position[*block] = index;
    }
    let mut predecessors = vec![Vec::new(); count];
    let mut jumped = vec![false; count];
    for (block, body) in blocks.iter().enumerate() {
        if let IrTerminator::Jump { target, .. } = &body.terminator
            && !added.contains(target)
            && let Some(entered) = jumped.get_mut(target.index())
        {
            *entered = true;
        }
        for successor in successors(&body.terminator) {
            if let Some(list) = predecessors.get_mut(successor.index()) {
                list.push(block);
            }
        }
    }
    // Immediate dominators (Cooper, Harvey and Kennedy), the entry its own.
    let mut dominator: Vec<Option<usize>> = vec![None; count];
    if let Some(entry) = dominator.first_mut() {
        *entry = Some(0);
    }
    let intersect = |dominator: &[Option<usize>], mut first: usize, mut second: usize| {
        while first != second {
            while position[first] > position[second] {
                first = dominator[first].unwrap_or(0);
            }
            while position[second] > position[first] {
                second = dominator[second].unwrap_or(0);
            }
        }
        first
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &block in order.iter().skip(1) {
            let mut found = None;
            for &predecessor in &predecessors[block] {
                if dominator[predecessor].is_none() {
                    continue;
                }
                found = Some(match found {
                    None => predecessor,
                    Some(other) => intersect(&dominator, predecessor, other),
                });
            }
            if found != dominator[block] {
                dominator[block] = found;
                changed = true;
            }
        }
    }
    let mut rejoined = vec![false; count];
    for &block in &order {
        let above = match dominator[block] {
            Some(parent) if parent != block => rejoined[parent],
            _ => false,
        };
        rejoined[block] = jumped[block] || above;
    }
    rejoined
}
