//! Attaching: from the analysis phase to the attached phase.
//!
//! A function's proof instructions run nothing; once its analysis has
//! discharged them they are erased, each with its origin, along with the loop
//! proof inputs. With those gone, the binder of a counted loop no backedge
//! returns to is a parameter of one definition like any other, and is
//! replaced by it.
//!
//! What an atomic statement holds is storage of its own to the checker, with
//! the target's binding a reference to it. A run reaches it only through the
//! address the binding holds [SHARE-2], so from here on the hold gives the
//! binding that address, the borrow and the rebinding that gave it the path
//! are erased, and no join carries that storage's content. Nothing else
//! changes, so every invariant of the analysis phase still holds.

use std::collections::HashSet;

use super::{RewriteFailure, expect_phase};
use crate::ir::{IrAnalysisInstruction, IrParameterOf};
use crate::semantic::remove_parameters_of_one_definition;
use crate::{IrFunction, IrInstruction, IrPhase, IrRootId, IrTerminator};

/// Erases `function`'s proof instructions, gives each atomic target's binding
/// the address of its state and marks the function attached.
pub(crate) fn attach(function: &mut IrFunction) -> Result<(), RewriteFailure> {
    expect_phase(function, IrPhase::Analysis)?;
    function.analysis.loops.clear();
    function.analysis.returns.clear();
    let mut held = HashSet::new();
    for block in &mut function.blocks {
        let mut origins = std::mem::take(&mut block.origins).into_iter();
        let mut instructions = std::mem::take(&mut block.instructions).into_iter();
        while let Some(mut instruction) = instructions.next() {
            let origin = origins.next();
            if matches!(&instruction, IrInstruction::Analysis(analysis) if analysis.is_proof()) {
                continue;
            }
            if let IrInstruction::Analysis(IrAnalysisInstruction::Hold {
                root, new_content, ..
            }) = &mut instruction
            {
                held.insert(*root);
                (*root, *new_content) = bound(instructions.next(), instructions.next())?;
                origins.nth(1);
            }
            block.instructions.push(instruction);
            block.origins.extend(origin);
        }
    }
    if !held.is_empty() {
        remove_contents(function, &held);
    }
    remove_parameters_of_one_definition(function);
    function.phase = IrPhase::Attached;
    Ok(())
}

/// The root and the content of the reference variable `rebinding` gives the
/// path `borrow` forms, which follow every hold in the analysis phase.
fn bound(
    borrow: Option<IrInstruction>,
    rebinding: Option<IrInstruction>,
) -> Result<(IrRootId, crate::IrValueId), RewriteFailure> {
    match (borrow, rebinding) {
        (
            Some(IrInstruction::Analysis(IrAnalysisInstruction::Borrow { result, .. })),
            Some(IrInstruction::Analysis(IrAnalysisInstruction::Rebind {
                root,
                value,
                new_content,
                ..
            })),
        ) if value == result => Ok((root, new_content)),
        _ => Err(RewriteFailure::malformed()),
    }
}

/// Removes the block parameters that carry a content of a root of `held`,
/// with their arguments.
fn remove_contents(function: &mut IrFunction, held: &HashSet<IrRootId>) {
    let kept = function
        .blocks
        .iter()
        .map(|block| {
            block
                .parameter_roles
                .iter()
                .map(
                    |role| !matches!(role.of, IrParameterOf::Content(root) if held.contains(&root)),
                )
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    for (block, own) in function.blocks.iter_mut().zip(&kept) {
        retain(&mut block.parameters, own);
        retain(&mut block.parameter_roles, own);
        if let IrTerminator::Jump {
            target, arguments, ..
        } = &mut block.terminator
            && let Some(kept) = kept.get(target.index())
        {
            retain(arguments, kept);
        }
    }
}

fn retain<T>(list: &mut Vec<T>, kept: &[bool]) {
    let mut kept = kept.iter();
    list.retain(|_| kept.next().is_none_or(|kept| *kept));
}
