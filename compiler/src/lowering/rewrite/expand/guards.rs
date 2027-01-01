//! Guarded calls [PAR-1]: a conditional statement whose one call a
//! permitted run or pair has beside another call is handed out as a call of
//! a guard function, which takes the condition and the call's arguments
//! ([`guarded_call`]). Its arms and join go: the arguments are evaluated
//! after the condition, where the statement stands, a placeholder makes the
//! guarded call, and what followed the join goes on in the same block.

use std::collections::{HashMap, HashSet};

use super::{Regions, RewriteFailure};
use crate::lowering::builder::guarded_call;
use crate::semantic::{CheckedStatement, FunctionOverlap};
use crate::{
    IrAnalysisInstruction, IrBlock, IrBlockId, IrInstruction, IrParameterOf, IrRegionId,
    IrRegionKind, IrTerminator, IrValueId, NodePath, OverlapLowering,
};

/// The guarded calls of a function: the statement regions they replaced,
/// whose blocks are placed nowhere, and the blocks that went with them.
#[derive(Default)]
pub(super) struct Guards {
    pub(super) regions: HashSet<IrRegionId>,
    pub(super) removed: HashSet<IrBlockId>,
}

/// Expands every conditional statement of `function` that is handed out as a
/// guarded call under `overlap` and `permissions` ([`guarded_call`]).
pub(super) fn guards(
    function: &mut crate::IrFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    overlap: OverlapLowering,
    permissions: Option<&FunctionOverlap>,
) -> Result<Guards, RewriteFailure> {
    let mut guards = Guards::default();
    if overlap != OverlapLowering::On {
        return Ok(guards);
    }
    for index in 0..function.analysis.regions.len() {
        let region = &function.analysis.regions[index];
        if region.kind != IrRegionKind::Branch {
            continue;
        }
        let Some(node) = region.node else {
            continue;
        };
        let path = function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())?;
        let Some(statement) = statements.get(path).copied() else {
            continue;
        };
        let id = IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?;
        let Some(conditional) =
            guarded_call(statement, overlap, in_atomic(function, id), permissions)
        else {
            continue;
        };
        guard(
            function,
            regions,
            id,
            conditional.site,
            conditional.tag,
            &mut guards,
        )?;
        guards.regions.insert(id);
    }
    Ok(guards)
}

/// An empty block no edge reaches, which the removal of a guarded call's
/// blocks then drops.
const fn emptied() -> IrBlock {
    IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        instructions: Vec::new(),
        terminator: IrTerminator::Unreachable,
        origins: Vec::new(),
        parameter_roles: Vec::new(),
    }
}

/// Whether `region` is inside an atomic statement's block.
fn in_atomic(function: &crate::IrFunction, region: IrRegionId) -> bool {
    let regions = &function.analysis.regions;
    let mut parent = regions[region.index()].parent;
    while let Some(enclosing) = parent {
        if regions[enclosing.index()].kind == IrRegionKind::Atomic {
            return true;
        }
        parent = regions[enclosing.index()].parent;
    }
    false
}

/// Replaces the conditional statement `region`, whose call occurrence is
/// `site` and which calls where its condition has the tag `tag`, with its
/// guarded call.
fn guard(
    function: &mut crate::IrFunction,
    regions: &Regions,
    region: IrRegionId,
    site: &NodePath,
    tag: u32,
    guards: &mut Guards,
) -> Result<(), RewriteFailure> {
    let entry = function.analysis.regions[region.index()].entry;
    let own = &regions.own[region.index()];
    // The two arms' blocks, then the join.
    let [first, second, join] = own.as_slice() else {
        return Err(RewriteFailure::unsupported(
            "a guarded call no arm continues from",
        ));
    };
    // The condition is evaluated in the statement's first block, which
    // dispatches on it to the arms.
    let dispatch = match &function.blocks[entry.index()].terminator {
        IrTerminator::Match {
            scrutinee, targets, ..
        } if targets.len() == 2
            && targets
                .iter()
                .all(|target| target.block == *first || target.block == *second) =>
        {
            Some(*scrutinee)
        }
        _ => None,
    };
    let condition = dispatch.ok_or(RewriteFailure::unsupported("a guarded call's condition"))?;
    let nodes = &function.analysis.nodes;
    let is_call = |instruction: &IrInstruction| {
        matches!(
            instruction,
            IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                if nodes.get(call.site.index()) == Some(site)
        )
    };
    let (calling, other) = if function.blocks[first.index()]
        .instructions
        .iter()
        .any(is_call)
    {
        (*first, *second)
    } else {
        (*second, *first)
    };
    let arm = &function.blocks[calling.index()];
    let at = arm
        .instructions
        .iter()
        .position(is_call)
        .ok_or(RewriteFailure::malformed())?;
    if at + 1 != arm.instructions.len() || !function.blocks[other.index()].instructions.is_empty() {
        return Err(RewriteFailure::unsupported("a guarded call's arm"));
    }
    let carried = |block: IrBlockId| match &function.blocks[block.index()].terminator {
        IrTerminator::Jump {
            target,
            arguments,
            drops,
        } if target == join && drops.is_empty() => Ok(arguments.clone()),
        _ => Err(RewriteFailure::unsupported("a guarded call's arm")),
    };
    // After the guard the call may have written what it writes, so each
    // content the join takes is the one the calling arm gives it.
    let given = carried(calling)?;
    carried(other)?;
    let joined = &function.blocks[join.index()];
    if joined.parameters.len() != given.len()
        || joined
            .parameter_roles
            .iter()
            .any(|role| !matches!(role.of, IrParameterOf::Content(_)))
    {
        return Err(RewriteFailure::malformed());
    }
    let substitute = joined
        .parameters
        .iter()
        .map(|(value, _)| *value)
        .zip(given)
        .collect::<HashMap<IrValueId, IrValueId>>();

    let mut arm = std::mem::replace(&mut function.blocks[calling.index()], emptied());
    let mut joined = std::mem::replace(&mut function.blocks[join.index()], emptied());
    function.blocks[other.index()] = emptied();
    let IrInstruction::Analysis(IrAnalysisInstruction::Call { result, call }) =
        arm.instructions.pop().ok_or(RewriteFailure::malformed())?
    else {
        return Err(RewriteFailure::malformed());
    };
    let call_origin = arm.origins.pop().ok_or(RewriteFailure::malformed())?;
    let body = &mut function.blocks[entry.index()];
    body.instructions.append(&mut arm.instructions);
    body.origins.append(&mut arm.origins);
    body.instructions.push(IrInstruction::Analysis(
        IrAnalysisInstruction::GuardedCall {
            result,
            condition,
            tag,
            call,
        },
    ));
    body.origins.push(call_origin);
    body.instructions.append(&mut joined.instructions);
    body.origins.append(&mut joined.origins);
    body.terminator = joined.terminator;
    guards.removed.extend([*first, *second, *join]);
    // The statements after the conditional began in its join.
    for described in &mut function.analysis.regions {
        if described.entry == *join || described.entry == calling || described.entry == other {
            described.entry = entry;
        }
    }
    let remap = |value: IrValueId| substitute.get(&value).copied().unwrap_or(value);
    for block in &mut function.blocks {
        for instruction in &mut block.instructions {
            instruction.remap_operands(remap);
        }
        block.terminator.remap_operands(remap);
    }
    Ok(())
}
