//! The numbering pass: every lowered function's values are numbered in
//! definition order, and its values table holds no id nothing defines.

#![allow(clippy::panic)]

use crate::OverlapLowering;
use crate::ir::{IrFunction, IrValueId};
use crate::lowering::tests::with_ir_mode;

/// A loop that carries one binding and passes another through unchanged,
/// and a branch that changes a binding in one arm only: the loop header and
/// the join get a block parameter for every binding in scope, and the passes
/// after lowering remove those whose incoming values agree or nobody reads.
const FIXTURE: &[u8] = br#"fn sum(limit: u64, step: u64) -> result: u64 pure {
  let total = 0_u64;
  let unused = step;
  for (i in 0_u64..limit) {
    set total = total +wrap step;
  }
  let flag = total > 10_u64;
  let chosen = 1_u64;
  if flag {
    set chosen = 2_u64;
  }
  return total +wrap chosen;
}

fn main() -> status: std::process::ExitStatus pure {
  let value = sum(limit: 5_u64, step: 3_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Checks that `function`'s parameters, then each block's parameters and
/// instruction results, are numbered 0, 1, 2, ... in that order, that the
/// values table has exactly those ids, and that every operand names one.
fn assert_numbered(function: &IrFunction) {
    let mut next = 0_u32;
    let mut defined = |value: IrValueId, place: &str| {
        assert_eq!(
            value.0, next,
            "{}: {place} defines {value:?} where definition order gives {next}",
            function.name
        );
        next += 1;
    };
    for (value, _) in &function.parameters {
        defined(*value, "a parameter");
    }
    for (index, block) in function.blocks.iter().enumerate() {
        for (value, _) in &block.parameters {
            defined(*value, &format!("block {index}'s parameter"));
        }
        for instruction in &block.instructions {
            if let crate::ir::IrInstruction::Define { result, .. } = instruction {
                defined(*result, &format!("an instruction of block {index}"));
            }
        }
    }
    assert_eq!(
        function.values.len(),
        next as usize,
        "{}: the values table holds ids nothing defines",
        function.name
    );
    for block in &function.blocks {
        for instruction in &block.instructions {
            for operand in instruction.operands() {
                assert!(
                    operand.0 < next,
                    "{}: {operand:?} is used but not defined",
                    function.name
                );
            }
        }
        for operand in block.terminator.operands() {
            assert!(
                operand.0 < next,
                "{}: {operand:?} is used but not defined",
                function.name
            );
        }
    }
}

#[test]
fn a_lowered_function_has_no_undefined_value_slots_and_is_numbered_in_definition_order() {
    for (source, overlap) in [
        (FIXTURE, OverlapLowering::Off),
        (FIXTURE, OverlapLowering::On),
        (
            include_bytes!("../../../../tests/programs/compute/stencil.wf").as_slice(),
            OverlapLowering::On,
        ),
        (
            include_bytes!("../../../../tests/programs/bound_context_block_end.wf").as_slice(),
            OverlapLowering::Off,
        ),
    ] {
        with_ir_mode(source, overlap, |program| {
            for function in program.functions() {
                assert_numbered(function);
            }
        });
    }
}
