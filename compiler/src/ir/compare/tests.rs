//! The comparison of two run-phase programs: equal under renumbering, and a
//! reported first difference for each kind of change one side can make.

#![allow(clippy::panic)]

use super::{IrFunctionComparison, IrNormalization, compare_functions, compare_programs};
use crate::OverlapLowering;
use crate::ir::{
    IrBlockId, IrConstant, IrFunction, IrInstruction, IrOperation, IrProgram, IrTerminator, IrType,
    IrValueId,
};
use crate::lowering::tests::with_ir_mode;

/// A counted loop, a split loop over reference formals with whole-state rows,
/// source calls and two independent calls that form an overlap group.
const FIXTURE: &[u8] = br#"fn count_work(upper: u64) -> result: u64 pure {
  let total = 0_u64;
  for (i in 0_u64..upper) {
    set total = total +wrap i;
  }
  return total;
}

fn write_work(input: &[u64], output: &[u64]) -> result: unit reads(input), writes(output) contract {
  requires input^.len <= 1024_u64;
  requires output^.len >= input^.len;
} {
  let count = input^.len;
  for (i in 0_u64..count) {
    let upper = input^[i];
    set output^[i] = count_work(upper: upper);
  }
  return unit;
}

fn pair(first: u64, second: u64) -> result: u64 pure {
  let left = count_work(upper: first);
  let right = count_work(upper: second);
  return left +wrap right;
}

fn main() -> status: std::process::ExitStatus pure {
  let total = pair(first: 3_u64, second: 4_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;

/// Programs whose lowering holds the value-indexed tables, loop splits with
/// runtime work estimates, indexed families, contexts, atomic statements and
/// wake tests, with the lowering mode each is built in.
fn fixtures() -> Vec<(&'static [u8], OverlapLowering)> {
    vec![
        (FIXTURE, OverlapLowering::On),
        (FIXTURE, OverlapLowering::Off),
        (
            include_bytes!("../../../../tests/programs/compute/stencil.wf"),
            OverlapLowering::On,
        ),
        (
            include_bytes!("../../../../tests/programs/compute/histogram.wf"),
            OverlapLowering::On,
        ),
        (
            include_bytes!("../../../../tests/programs/parallel/indexed_marks_fields.wf"),
            OverlapLowering::On,
        ),
        (
            include_bytes!("../../../../tests/programs/bound_context_block_end.wf"),
            OverlapLowering::Off,
        ),
        (
            include_bytes!("../../../../tests/programs/helper_guard_wake.wf"),
            OverlapLowering::Off,
        ),
    ]
}

/// The fixture built without overlap, where each source function keeps its
/// own loops and calls.
fn with_fixture<T>(run: impl FnOnce(&IrProgram) -> T) -> T {
    with_ir_mode(FIXTURE, OverlapLowering::Off, run)
}

fn function_index(program: &IrProgram, name: &str) -> usize {
    program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("fixture function {name}"))
}

/// The value ids the function's values table has room for.
fn value_count(function: &IrFunction) -> u32 {
    u32::try_from(function.values.len()).expect("value count")
}

/// A copy of `function` whose value ids are renumbered by `permute`, a
/// bijection on `0..values.len()`, with its values table permuted to match.
fn renumbered(function: &IrFunction, permute: impl Fn(u32) -> u32) -> IrFunction {
    let mut copy = function.clone();
    copy.remap_values(|value| IrValueId(permute(value.0)));
    let mut values = vec![IrType::Unit; function.values.len()];
    for (old, ty) in function.values.iter().enumerate() {
        let old = u32::try_from(old).expect("value index");
        values[permute(old) as usize] = *ty;
    }
    copy.values = values;
    copy
}

fn failed(old: &IrFunction, new: &IrFunction) -> super::IrDifference {
    match compare_functions(old, new) {
        IrFunctionComparison::Failed(difference) => difference,
        other => panic!("a changed function must fail, got {other:?}"),
    }
}

fn assert_fails_at(old: &IrFunction, new: &IrFunction, place: &str) {
    let difference = failed(old, new);
    assert!(
        difference.place.starts_with(place),
        "expected a difference at {place}, got {difference}"
    );
}

/// The first block and instruction index whose instruction `select` accepts.
fn find_instruction(
    function: &IrFunction,
    select: impl Fn(&IrInstruction) -> bool,
) -> Option<(usize, usize)> {
    function
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block, body)| {
            body.instructions
                .iter()
                .position(&select)
                .map(|index| (block, index))
        })
}

#[test]
fn a_program_equals_itself_and_a_copy_with_its_values_renumbered() {
    for (source, overlap) in fixtures() {
        with_ir_mode(source, overlap, |program| {
            let comparison = compare_programs(program, program);
            assert_eq!(comparison.failure(), None);
            for (name, result) in &comparison.functions {
                assert_eq!(result, &IrFunctionComparison::Equal, "{name}");
            }
            for function in &program.functions {
                let count = value_count(function);
                let reversed = renumbered(function, |value| count - 1 - value);
                assert_eq!(
                    compare_functions(function, &reversed),
                    IrFunctionComparison::Equal,
                    "{}",
                    function.name
                );
            }
        });
    }
}

/// The renumbering reaches every value id a run-phase function holds: mapped
/// to one sentinel, the function's text names no other value id. A field the
/// renumbering missed would keep each side's own numbers, which the equality
/// would then compare as they stand.
#[test]
fn renumbering_reaches_every_value_id_of_a_function() {
    const SENTINEL: u32 = 4_000_000_000;
    for (source, overlap) in fixtures() {
        with_ir_mode(source, overlap, |program| {
            for function in &program.functions {
                let mut copy = function.clone();
                copy.remap_values(|_| IrValueId(SENTINEL));
                let text = format!("{copy:?}");
                let mut rest = text.as_str();
                while let Some(at) = rest.find("IrValueId(") {
                    rest = &rest[at + "IrValueId(".len()..];
                    let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
                    assert_eq!(
                        digits,
                        SENTINEL.to_string(),
                        "{}: a value id the renumbering does not reach",
                        function.name
                    );
                }
            }
        });
    }
}

#[test]
fn a_swapped_operand_is_reported_at_its_instruction() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let (block, index) = find_instruction(function, |instruction| {
            let operands = instruction.operands();
            matches!(
                instruction,
                IrInstruction::Define {
                    operation: IrOperation::Integer { .. },
                    ..
                }
            ) && operands.len() == 2
                && operands[0] != operands[1]
        })
        .expect("a binary integer operation");
        let mut changed = function.clone();
        let IrInstruction::Define { operation, .. } =
            &mut changed.blocks[block].instructions[index]
        else {
            panic!("selected a definition");
        };
        let mut operands = operation.operands_mut();
        let first = *operands[0];
        let second = *operands[1];
        *operands[0] = second;
        *operands[1] = first;
        assert_fails_at(
            function,
            &changed,
            &format!("block {block} instruction {index}"),
        );
    });
}

#[test]
fn a_changed_constant_is_reported_at_its_instruction() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let (block, index) = find_instruction(function, |instruction| {
            matches!(
                instruction,
                IrInstruction::Define {
                    operation: IrOperation::Constant(IrConstant::Integer { .. }),
                    ..
                }
            )
        })
        .expect("an integer constant");
        let mut changed = function.clone();
        let IrInstruction::Define {
            operation: IrOperation::Constant(IrConstant::Integer { bits, .. }),
            ..
        } = &mut changed.blocks[block].instructions[index]
        else {
            panic!("selected a constant");
        };
        *bits ^= 1;
        assert_fails_at(
            function,
            &changed,
            &format!("block {block} instruction {index}"),
        );
    });
}

#[test]
fn a_changed_value_type_is_reported_in_the_value_types() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let (block, index) = find_instruction(function, |instruction| {
            matches!(instruction, IrInstruction::Define { .. })
        })
        .expect("a definition");
        let IrInstruction::Define { result, ty, .. } = &function.blocks[block].instructions[index]
        else {
            panic!("selected a definition");
        };
        let mut changed = function.clone();
        changed.values[result.index()] = if *ty == IrType::Bool {
            IrType::Unit
        } else {
            IrType::Bool
        };
        assert_fails_at(function, &changed, "value type");
    });
}

#[test]
fn an_extra_block_parameter_is_reported_at_its_block() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let block = function.blocks.len() - 1;
        let mut changed = function.clone();
        let extra = IrValueId(value_count(function));
        changed.values.push(IrType::Bool);
        changed.blocks[block].parameters.push((extra, IrType::Bool));
        assert_fails_at(
            function,
            &changed,
            &format!("block {block} parameter count"),
        );
    });
}

#[test]
fn a_changed_jump_target_is_reported_at_its_terminator() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let block = function
            .blocks
            .iter()
            .position(|block| matches!(block.terminator, IrTerminator::Jump { .. }))
            .expect("a jump");
        let mut changed = function.clone();
        let IrTerminator::Jump { target, .. } = &mut changed.blocks[block].terminator else {
            panic!("selected a jump");
        };
        let other = (target.index() + 1) % function.blocks.len();
        *target = IrBlockId(u32::try_from(other).expect("block index"));
        assert_fails_at(
            function,
            &changed,
            &format!("block {block} terminator target"),
        );
    });
}

fn remap_targets(terminator: &mut IrTerminator, remap: impl Fn(IrBlockId) -> IrBlockId) {
    match terminator {
        IrTerminator::Jump { target, .. } => *target = remap(*target),
        IrTerminator::Match { targets, .. } => {
            for target in targets {
                target.block = remap(target.block);
            }
        }
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => {
            for target in targets {
                target.block = remap(target.block);
            }
            if let Some(default) = default {
                *default = remap(*default);
            }
        }
        IrTerminator::Return { .. } | IrTerminator::Unreachable => {}
    }
}

/// Swapping two blocks and every edge to them changes no path through the
/// function, but block order is compared: it is what loop depths, counted
/// ranges and the emitter read.
#[test]
fn two_swapped_blocks_are_reported_at_the_first_of_them() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        assert!(function.blocks.len() >= 3, "a loop has several blocks");
        let swap = |block: IrBlockId| match block.0 {
            1 => IrBlockId(2),
            2 => IrBlockId(1),
            other => IrBlockId(other),
        };
        let mut changed = function.clone();
        changed.blocks.swap(1, 2);
        for block in &mut changed.blocks {
            remap_targets(&mut block.terminator, swap);
        }
        for range in &mut changed.counted_ranges {
            range.continuation = swap(range.continuation);
        }
        // The edges into the swapped blocks change with them, so the first
        // difference is the first block that reaches either, or one of them.
        assert_fails_at(function, &changed, "block ");
    });
}

/// Swapping two functions and every call of them is compared by position:
/// function order is what call indices name.
#[test]
fn two_swapped_functions_are_reported_by_name() {
    with_fixture(|program| {
        let first = function_index(program, "count_work");
        let second = function_index(program, "pair");
        let swap = |index: u32| {
            if index as usize == first {
                u32::try_from(second).expect("function index")
            } else if index as usize == second {
                u32::try_from(first).expect("function index")
            } else {
                index
            }
        };
        let mut changed = program.clone();
        changed.functions.swap(first, second);
        for function in &mut changed.functions {
            for block in &mut function.blocks {
                for instruction in &mut block.instructions {
                    if let IrInstruction::Define { operation, .. } = instruction {
                        match operation {
                            IrOperation::Call { function, .. }
                            | IrOperation::ContextStart { function, .. }
                            | IrOperation::ContextStartBound { function, .. } => {
                                *function = swap(*function);
                            }
                            IrOperation::LoopSplit {
                                splitter, chunk, ..
                            } => {
                                *splitter = swap(*splitter);
                                *chunk = swap(*chunk);
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        let comparison = compare_programs(program, &changed);
        let Some((Some(name), difference)) = comparison.failure() else {
            panic!("swapped functions must fail: {comparison:?}");
        };
        assert_eq!(name, program.functions[first.min(second)].name);
        assert!(difference.place.starts_with("name"), "{difference}");
    });
}

#[test]
fn a_missing_function_is_reported_in_the_program() {
    with_fixture(|program| {
        let mut changed = program.clone();
        changed.functions.pop();
        let comparison = compare_programs(program, &changed);
        let Some((None, difference)) = comparison.failure() else {
            panic!("a missing function must fail the program: {comparison:?}");
        };
        assert_eq!(difference.place, "program functions");
    });
}

/// The first function that `has` selects.
fn with_table_function(program: &IrProgram, has: impl Fn(&IrFunction) -> bool) -> &IrFunction {
    program
        .functions
        .iter()
        .find(|function| has(function))
        .expect("a fixture function holds the table")
}

/// A value id other than `except`: another defined value where the function
/// has one, else an id nothing defines, which the renumbering still tells
/// apart from `except`.
fn other_value(function: &IrFunction, except: IrValueId) -> IrValueId {
    function
        .parameters
        .iter()
        .map(|(value, _)| *value)
        .chain(function.blocks.iter().flat_map(|block| {
            block
                .instructions
                .iter()
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define { result, .. } => Some(*result),
                    _ => None,
                })
        }))
        .find(|value| *value != except)
        .unwrap_or(IrValueId(except.0.wrapping_add(1)))
}

fn assert_list_entry_fails(
    list: impl Fn(&IrFunction) -> &Vec<IrValueId>,
    list_mut: impl Fn(&mut IrFunction) -> &mut Vec<IrValueId>,
    place: &str,
) {
    with_fixture(|program| {
        let function = with_table_function(program, |function| !list(function).is_empty());
        let mut changed = function.clone();
        let entry = list(function)[0];
        list_mut(&mut changed)[0] = other_value(function, entry);
        assert_fails_at(function, &changed, place);
    });
}

#[test]
fn a_changed_read_only_reference_parameter_is_reported() {
    assert_list_entry_fails(
        |function| &function.readonly_reference_parameters,
        |function| &mut function.readonly_reference_parameters,
        "read-only reference parameter",
    );
}

#[test]
fn a_changed_whole_read_reference_parameter_is_reported() {
    assert_list_entry_fails(
        |function| &function.whole_read_reference_parameters,
        |function| &mut function.whole_read_reference_parameters,
        "whole-read reference parameter",
    );
}

#[test]
fn a_changed_whole_write_reference_parameter_is_reported() {
    assert_list_entry_fails(
        |function| &function.whole_write_reference_parameters,
        |function| &mut function.whole_write_reference_parameters,
        "whole-write reference parameter",
    );
}

#[test]
fn a_changed_box_keeping_reference_parameter_is_reported() {
    assert_list_entry_fails(
        |function| &function.box_keeping_reference_parameters,
        |function| &mut function.box_keeping_reference_parameters,
        "box-keeping reference parameter",
    );
}

#[test]
fn a_changed_source_call_result_is_reported() {
    with_fixture(|program| {
        let function = with_table_function(program, |function| !function.source_calls.is_empty());
        let mut changed = function.clone();
        let result = function.source_calls[0].result;
        changed.source_calls[0].result = other_value(function, result);
        assert_fails_at(function, &changed, "source call");
    });
}

#[test]
fn a_changed_counted_range_endpoint_is_reported() {
    with_fixture(|program| {
        let function = with_table_function(program, |function| {
            function
                .counted_ranges
                .iter()
                .any(|range| range.lower != range.upper)
        });
        let mut changed = function.clone();
        let range = changed
            .counted_ranges
            .iter_mut()
            .find(|range| range.lower != range.upper)
            .expect("a range with two endpoints");
        range.lower = range.upper;
        assert_fails_at(function, &changed, "counted range");
    });
}

#[test]
fn a_changed_overlap_member_is_reported() {
    with_ir_mode(FIXTURE, OverlapLowering::On, |program| {
        let function = with_table_function(program, |function| {
            function
                .overlaps
                .iter()
                .any(|overlap| overlap.members.len() > 1)
        });
        let mut changed = function.clone();
        let overlap = changed
            .overlaps
            .iter_mut()
            .find(|overlap| overlap.members.len() > 1)
            .expect("a group of two calls");
        overlap.members.reverse();
        assert_fails_at(function, &changed, "overlap");
    });
}

#[test]
fn a_changed_loop_split_estimate_is_reported_at_its_instruction() {
    with_ir_mode(
        include_bytes!("../../../../tests/programs/compute/stencil.wf"),
        OverlapLowering::On,
        |program| {
            let (function, block, index) = program
                .functions
                .iter()
                .find_map(|function| {
                    find_instruction(function, |instruction| {
                        matches!(
                            instruction,
                            IrInstruction::Define {
                                operation: IrOperation::LoopSplit { work: Some(_), .. },
                                ..
                            }
                        )
                    })
                    .map(|(block, index)| (function, block, index))
                })
                .expect("a split with a work estimate");
            let mut changed = function.clone();
            let IrInstruction::Define {
                operation: IrOperation::LoopSplit { work, .. },
                ..
            } = &mut changed.blocks[block].instructions[index]
            else {
                panic!("selected a split");
            };
            *work = Some(crate::ir::IrWorkEstimate::Value(other_value(
                function,
                IrValueId(u32::MAX),
            )));
            assert_fails_at(
                function,
                &changed,
                &format!("block {block} instruction {index}"),
            );
        },
    );
}

/// A copy whose defined values are renumbered to the even ids, with an unused
/// slot of another type at every odd id and two more at the end: the shape
/// the rewrites leave when they do not renumber.
fn with_undefined_slots(function: &IrFunction) -> IrFunction {
    let count = value_count(function);
    let mut copy = function.clone();
    copy.remap_values(|value| IrValueId(value.0 * 2));
    let mut values = Vec::new();
    for ty in &function.values {
        values.push(*ty);
        values.push(IrType::Bool);
    }
    values.push(IrType::Unit);
    values.push(IrType::Bool);
    assert_eq!(values.len(), count as usize * 2 + 2);
    copy.values = values;
    copy
}

#[test]
fn undefined_value_slots_alone_compare_equal_under_their_normalization() {
    with_fixture(|program| {
        for function in &program.functions {
            let slotted = with_undefined_slots(function);
            assert_eq!(
                compare_functions(function, &slotted),
                IrFunctionComparison::EqualUnder(vec![IrNormalization::UndefinedValueSlots]),
                "{}",
                function.name
            );
        }
    });
}

#[test]
fn undefined_value_slots_with_another_difference_still_fail() {
    with_fixture(|program| {
        let function = &program.functions[function_index(program, "count_work")];
        let mut slotted = with_undefined_slots(function);
        let (block, index) = find_instruction(&slotted, |instruction| {
            matches!(
                instruction,
                IrInstruction::Define {
                    operation: IrOperation::Constant(IrConstant::Integer { .. }),
                    ..
                }
            )
        })
        .expect("an integer constant");
        let IrInstruction::Define {
            operation: IrOperation::Constant(IrConstant::Integer { bits, .. }),
            ..
        } = &mut slotted.blocks[block].instructions[index]
        else {
            panic!("selected a constant");
        };
        *bits ^= 1;
        assert_fails_at(
            function,
            &slotted,
            &format!("block {block} instruction {index}"),
        );
    });
}
