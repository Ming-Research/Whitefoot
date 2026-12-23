//! Attaching: from the analysis phase to the attached phase.
//!
//! A function's proof instructions run nothing; once its analysis has
//! discharged them they are erased, each with its origin, along with the loop
//! proof inputs. With those gone, the binder of a counted loop no backedge
//! returns to is a parameter of one definition like any other, and is
//! replaced by it. Nothing else changes, so every invariant of the analysis
//! phase still holds.

use super::{RewriteFailure, expect_phase};
use crate::semantic::remove_parameters_of_one_definition;
use crate::{IrFunction, IrInstruction, IrPhase};

/// Erases `function`'s proof instructions and marks it attached.
pub(crate) fn attach(function: &mut IrFunction) -> Result<(), RewriteFailure> {
    expect_phase(function, IrPhase::Analysis)?;
    function.analysis.loops.clear();
    function.analysis.returns.clear();
    for block in &mut function.blocks {
        let mut origins = std::mem::take(&mut block.origins).into_iter();
        let instructions = std::mem::take(&mut block.instructions);
        for instruction in instructions {
            let origin = origins.next();
            if matches!(&instruction, IrInstruction::Analysis(analysis) if analysis.is_proof()) {
                continue;
            }
            block.instructions.push(instruction);
            block.origins.extend(origin);
        }
    }
    remove_parameters_of_one_definition(function);
    function.phase = IrPhase::Attached;
    Ok(())
}
