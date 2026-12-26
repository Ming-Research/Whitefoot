//! Typed-IR tests for ordinary calls, source ownership and proof erasure.

#![allow(clippy::panic)]

mod atomic_groups;
mod contexts;
mod merged_parameters;
pub(crate) mod overlap_storage;
mod overlap_table;
mod property_layout;
mod wake;

use crate::lexer::{LexLimits, LexOutcome, lex};
use crate::{
    CallGrain, CanonicalLimits, CanonicalOutcome, FinalizeLimits,
    FinalizeOutcome, OverlapLowering, ParseLimits, ParseOutcome, RecursionBudget,
    ResolutionOutcome, SemanticOutcome, SourceBundle, SourceInput, SourceLimits, TerminalLimits,
    TerminalOutcome, audit_canonical, check_semantics, classify_terminals, finalize, parse, resolve,
};

use super::{
    IrAddressed, IrBlock, IrDrop, IrDropSubject, IrFunction, IrInstruction, IrIntegerOperation,
    IrNominalKind, IrOperation, IrProgram, IrSourceArgument, IrSourceCall, IrSourceMode,
    IrTerminator, IrType, IrValueId, lower_checked,
};

/// The driver and rewrite tests cover plain calls, both call grains under
/// `--par` and the sequential-refusal and recursion-budget controls.
pub(crate) const OVERLAP_MODES: [OverlapLowering; 6] = [
    OverlapLowering::Off,
    OverlapLowering::On,
    OverlapLowering::OnWithCallGrain,
    OverlapLowering::OnWithSequentialRefusal {
        call_grain: CallGrain::WorkUnit,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::Off,
        call_grain: CallGrain::Every,
        sequential_refusal: true,
    },
    OverlapLowering::OnWithRecursionBudget {
        budget: RecursionBudget::RuntimeDerived,
        call_grain: CallGrain::WorkUnit,
        sequential_refusal: false,
    },
];

const SOURCE_LIMITS: SourceLimits = SourceLimits {
    max_sources: 1_024,
    max_logical_path_bytes: 128,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_binding_bytes: 1_048_576,
};

const LEX_LIMITS: LexLimits = LexLimits {
    max_sources: 1_024,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_token_bytes: 16_384,
    max_tokens: 131_072,
    max_lexemes: 262_144,
};

const PARSE_LIMITS: ParseLimits = ParseLimits {
    max_work: 8_000_000,
    max_tasks: 131_072,
    max_frames: 8_192,
    max_elements: 262_144,
};

const FINALIZE_LIMITS: FinalizeLimits = FinalizeLimits {
    max_work: 8_000_000,
    max_roots: 131_072,
    max_shape_tasks: 131_072,
    max_nodes: 131_072,
    max_child_edges: 131_072,
    max_terminals: 131_072,
    max_sources: 1_024,
};

const CANONICAL_LIMITS: CanonicalLimits = CanonicalLimits {
    max_work: 8_000_000,
    max_source_bytes: 262_144,
    max_total_source_bytes: 524_288,
    max_gaps: 131_072,
    max_path_components: 8_192,
};

/// An ordinary function selected by executable fixtures.
const PLAIN_ENTRY: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

#[test]
fn a_split_captures_an_array_payload_but_keeps_owner_and_inline_storage_addressed() {
    let source = br#"nocopy struct Inline {
  values: Array<u8, 16>;
}

fn make_inline() -> result: Inline pure {
  let values = array_filled::<u8, 16>(value: 0_u8);
  let result = Inline(values: values);
  return move result;
}

fn mapped() -> result: Box<Array<u8>> pure {
  let output = box_array_filled::<u8>(count: 16_u64, value: 0_u8);
  let inline = make_inline();
  for @fill (i in 0_u64..16_u64) {
    set output.inner[i] = 1_u8;
    set inline.values[i] = 2_u8;
  }
  return move output;
}

fn main() -> status: std::process::ExitStatus pure {
  let output = mapped();
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir_mode(source, OverlapLowering::On, |program| {
        let function = program
            .functions()
            .iter()
            .find(|function| function.name() == "mapped")
            .expect("mapped function");
        let (captures, chunk) = function
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
            .find_map(|instruction| match instruction {
                IrInstruction::Define {
                    operation:
                        IrOperation::LoopSplit {
                            captures, chunk, ..
                        },
                    ..
                } => Some((captures, *chunk)),
                _ => None,
            })
            .expect("the independent element writes must remain a split loop");

        let mut payload_capture = None;
        let mut inline_addresses = 0;
        for capture in captures {
            match function.value_type(*capture).expect("capture type") {
                IrType::RuntimeBoxPayload { nominal } => {
                    assert!(
                        matches!(
                            program
                                .nominal(nominal)
                                .expect("payload owner nominal")
                                .kind(),
                            IrNominalKind::Box {
                                referent: IrType::Buffer { .. },
                                ..
                            }
                        ),
                        "only a Box<Array<T>> payload may use the internal capture type"
                    );
                    assert!(payload_capture.replace((*capture, nominal)).is_none());
                }
                IrType::Address(IrAddressed::Nominal(nominal))
                    if matches!(
                        program.nominal(nominal).expect("nominal").kind(),
                        IrNominalKind::Struct { .. }
                    ) =>
                {
                    inline_addresses += 1;
                }
                _ => {}
            }
        }
        let (payload, nominal) = payload_capture.expect("one projected Box<Array<T>> capture");
        assert_eq!(
            inline_addresses, 1,
            "an inline nocopy aggregate must retain its addressed representation"
        );

        let forward = function
            .blocks()
            .iter()
            .flat_map(IrBlock::instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::RuntimeBoxPayload {
                            nominal: operation_nominal,
                            owner,
                        },
                    ..
                } if *result == payload => Some((*operation_nominal, *owner)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(forward.len(), 1, "the parent must derive the payload once");
        assert_eq!(forward[0].0, nominal);
        assert_eq!(
            function.value_type(forward[0].1),
            Some(IrType::Nominal(nominal)),
            "the forward projection must read the real source-owned Box value"
        );

        let chunk = &program.functions()[chunk as usize];
        let payload_parameter = chunk
            .parameters()
            .iter()
            .find_map(|(value, ty)| {
                (*ty == IrType::RuntimeBoxPayload { nominal }).then_some(*value)
            })
            .expect("the chunk must take the projected payload in its one-word frame");
        let inverse = chunk
            .blocks()
            .iter()
            .flat_map(IrBlock::instructions)
            .filter_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::RuntimeBoxOwner {
                            nominal: operation_nominal,
                            payload,
                        },
                    ..
                } => Some((*result, *operation_nominal, *payload)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [inverse] = inverse.as_slice() else {
            panic!("the chunk must reconstruct exactly one local Box value: {inverse:?}");
        };
        assert_eq!(
            (inverse.1, inverse.2),
            (nominal, payload_parameter),
            "the chunk must reconstruct exactly one local Box value from the captured payload"
        );
        assert_eq!(
            chunk.value_type(inverse.0),
            Some(IrType::Nominal(nominal)),
            "the inverse exists only to feed ordinary Box projection lowering"
        );
    });
}

fn with_ir<ResultValue>(source: &[u8], run: impl FnOnce(&IrProgram) -> ResultValue) -> ResultValue {
    with_ir_mode(source, OverlapLowering::Off, run)
}

#[test]
fn runtime_work_keeps_data_dependent_inner_extents_static() {
    let source = br#"fn count_work(upper: u64) -> result: u64 pure {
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

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir_mode(source, OverlapLowering::On, |program| {
        let function = program
            .functions()
            .iter()
            .find(|function| function.name() == "write_work")
            .expect("data-dependent consumer");
        let mut splits = 0;
        for instruction in function
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
        {
            if let IrInstruction::Define {
                operation: IrOperation::LoopSplit { work, .. },
                ..
            } = instruction
            {
                assert!(
                    matches!(work, Some(super::IrWorkEstimate::Constant(value)) if *value > 0),
                    "{work:?}"
                );
                splits += 1;
            }
        }
        assert_eq!(splits, 1);
    });
}

#[test]
fn runtime_helper_extents_reach_the_outer_split_estimate() {
    fn evaluate(work: &super::IrWorkEstimate, extent: u64) -> u64 {
        use super::IrWorkEstimate as Work;
        match work {
            Work::Constant(value) => *value,
            Work::Value(_) | Work::Length(_) | Work::BoxArrayLength(_) => extent,
            Work::Sum(parts) => parts.iter().fold(0_u64, |total, part| {
                total.saturating_add(evaluate(part, extent))
            }),
            Work::Product(left, right) => {
                evaluate(left, extent).saturating_mul(evaluate(right, extent))
            }
            Work::Difference(left, right) => {
                evaluate(left, extent).saturating_sub(evaluate(right, extent))
            }
            Work::Quotient(value, divisor) => evaluate(value, extent) / divisor,
        }
    }
    for (source, name) in [
        (
            include_bytes!("../../../tests/programs/compute/prefix.wf").as_slice(),
            "prefix",
        ),
        (
            include_bytes!("../../../tests/programs/compute/stencil.wf").as_slice(),
            "stencil",
        ),
        (
            include_bytes!("../../../tests/programs/compute/histogram.wf").as_slice(),
            "histogram",
        ),
    ] {
        with_ir_mode(source, OverlapLowering::On, |program| {
            let function = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("consumer function");
            let weights: Vec<_> = function
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| {
                    if let IrInstruction::Define {
                        operation:
                            IrOperation::LoopSplit {
                                work: Some(work), ..
                            },
                        ..
                    } = instruction
                    {
                        Some(work)
                    } else {
                        None
                    }
                })
                .collect();
            assert!(!weights.is_empty(), "{name}: no split");
            assert!(
                weights
                    .iter()
                    .any(|work| evaluate(work, 1024) > evaluate(work, 17).saturating_mul(10)),
                "{name}: helper extent not priced: {weights:?}"
            );
        });
    }
}

/// Each loop really needs all 32 scalars, so capture selection cannot rescue
/// any frame. The source grows linearly with depth; final IR alone would not
/// reveal repeated construction discarded by a refusing ancestor.
fn nested_wide_frame_source(depth: usize) -> String {
    use std::fmt::Write;

    let parameters = (0..32)
        .map(|index| format!("a{index}: u64"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut source = format!(
        "fn folded(source: &Box<Array<u64>>, {parameters}) -> result: u64 reads(source) {{\n"
    );
    for level in 0..depth {
        let indent = "  ".repeat(level + 1);
        writeln!(source, "{indent}let total{level} = 0_u64;").expect("write fixture");
        writeln!(
            source,
            "{indent}for @level{level} (i{level} in 0_u64..2_u64) {{"
        )
        .expect("write fixture");
    }
    let indent = "  ".repeat(depth + 1);
    writeln!(source, "{indent}let bias1 = a0 +wrap a1;").expect("write fixture");
    for index in 2..32 {
        writeln!(
            source,
            "{indent}let bias{index} = bias{} +wrap a{index};",
            index - 1
        )
        .expect("write fixture");
    }
    writeln!(source, "{indent}let extent = source^.inner.len;").expect("write fixture");
    writeln!(source, "{indent}let combined = bias31 +wrap extent;").expect("write fixture");
    for level in (0..depth).rev() {
        let indent = "  ".repeat(level + 1);
        let contribution = if level + 1 == depth {
            "combined".to_owned()
        } else {
            format!("total{}", level + 1)
        };
        writeln!(
            source,
            "{indent}  set total{level} = total{level} +wrap {contribution};"
        )
        .expect("write fixture");
        writeln!(source, "{indent}}}").expect("write fixture");
    }
    source
        .push_str("  return total0;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n");
    source.push_str("  let input = box_array_filled::<u64>(count: 1_u64, value: 0_u64);\n");
    let arguments = (0..32)
        .map(|index| format!("a{index}: {index}_u64"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        source,
        "  let observed = folded(source: &input, {arguments});"
    )
    .expect("write fixture");
    writeln!(source, "  if observed == {}_u64 {{", 497_u64 << depth).expect("write fixture");
    source.push_str("    return std::process::exit_status(code: 0_u8);\n  } else {\n    return std::process::exit_status(code: 1_u8);\n  }\n}\n");
    source
}

#[test]
fn nested_frame_refusals_lower_each_candidate_once() {
    for depth in [1, 2, 4, 6] {
        let source = nested_wide_frame_source(depth);
        with_ir_mode(source.as_bytes(), OverlapLowering::On, |program| {
            assert_eq!(
                program.loop_candidate_constructions, depth,
                "count construction before refusal, including work absent from final IR"
            );
            assert_eq!(
                program
                    .actualization_ledger()
                    .iter()
                    .filter(|row| row.contains("declined:"))
                    .count(),
                depth,
                "every genuinely wide loop must decline once"
            );
            assert!(
                program
                    .functions()
                    .iter()
                    .all(|function| function.synthesis().is_none())
            );
            let function = function(program, "folded");
            assert_eq!(function.counted_ranges.len(), depth);
            assert_eq!(
                function.readonly_reference_parameters,
                [function.parameters[0].0]
            );
            let u64_type = IrType::Integer {
                width: 64,
                signed: false,
            };
            for range in &function.counted_ranges {
                assert!(range.blocks.end <= function.blocks.len());
                assert!(range.blocks.contains(&range.continuation.index()));
                assert_eq!(function.value_type(range.lower), Some(u64_type));
                assert_eq!(function.value_type(range.upper), Some(u64_type));
            }
            crate::emit_llvm(program).expect("the reused ordinary graph must emit");
        });
    }
}

#[test]
fn a_fitting_loop_retains_its_interface_and_one_extra_field_triggers_rescue() {
    for (capture_count, retained) in [(27, 27), (28, 1)] {
        let parameters = (0..capture_count)
            .map(|index| format!("a{index}: u64"))
            .collect::<Vec<_>>()
            .join(", ");
        let arguments = (0..capture_count)
            .map(|index| format!("a{index}: {index}_u64"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!(
            "fn folded({parameters}) -> result: u64 pure {{\n  let total = 0_u64;\n  for @items (i in 0_u64..2_u64) {{\n    set total = total +wrap a0;\n  }}\n  return total;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let total = folded({arguments});\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        with_ir_mode(source.as_bytes(), OverlapLowering::On, |program| {
            assert_eq!(program.loop_candidate_constructions, 1);
            let source = function(program, "folded");
            let (chunk, captures) = source
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation:
                            IrOperation::LoopSplit {
                                chunk, captures, ..
                            },
                        ..
                    } => Some((*chunk, captures)),
                    _ => None,
                })
                .expect("the fitting or rescued loop must split");
            assert_eq!(captures.len(), retained);
            assert_eq!(
                program.functions()[chunk as usize].parameters.len(),
                retained + 3
            );
            // Observe the frame actually requested by this one split through
            // the public emitter, without reaching into target-private layout.
            let module = crate::emit_llvm(program)
                .expect("the fitting or rescued graph must emit")
                .into_string();
            let frame_bytes = module
                .lines()
                .filter_map(|line| line.split_once("call ptr @wf__par_acquire_lane(i64 "))
                .map(|(_, call)| {
                    call.split_once(')')
                        .expect("closed lane-acquisition call")
                        .0
                        .parse::<u64>()
                        .expect("the emitted frame has a constant byte count")
                })
                .collect::<Vec<_>>();
            assert_eq!(frame_bytes, [if capture_count == 27 { 256 } else { 48 }]);
        });
    }
}

/// A live array capture must be measured after pruning. The u64 seed, two
/// bounds, allowance and result occupy 40 bytes; a 216-byte payload fills the
/// lane exactly. One more byte needs alignment padding and makes 264 bytes.
#[test]
fn aggregate_loop_frames_fit_the_selected_target_before_outlining() {
    use crate::backend::emitter::emit_llvm_with_layout;
    use crate::target::TargetLayout;

    for target in [
        TargetLayout::host().expect("supported test target"),
        TargetLayout::for_triple(crate::target::WINDOWS_X86_64_TRIPLE)
            .expect("supported selected target"),
    ] {
        for (length, expected_bytes) in [(1, Some(48)), (216, Some(256)), (217, None)] {
            let source = format!(
                "fn folded(values: Array<u8, {length}>) -> result: u64 pure {{\n  let total = 7_u64;\n  for (i in 0_u64..2_u64) {{\n    let copied = values;\n    let byte = copied[0_u64];\n    let word = cvt::<u8, u64>(byte);\n    set total = total +wrap word;\n  }}\n  return total;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  let values = array_filled::<u8, {length}>(value: 19_u8);\n  let total = folded(values: values);\n  return std::process::exit_status(code: 0_u8);\n}}\n"
            );
            with_checked(source.as_bytes(), |checked| {
                let program =
                    super::lower_checked_with_layout(checked, OverlapLowering::On, target)
                        .expect("array capture lowering must fit or reuse its ordinary body");
                assert_eq!(program.loop_candidate_constructions, 1);
                let parent = function(&program, "folded");
                let split = parent
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .find_map(|instruction| match instruction {
                        IrInstruction::Define {
                            operation:
                                IrOperation::LoopSplit {
                                    splitter, captures, ..
                                },
                            ..
                        } => Some((*splitter, captures)),
                        _ => None,
                    });
                assert_eq!(split.is_some(), expected_bytes.is_some());
                if let Some((_, captures)) = split {
                    assert_eq!(captures.len(), 1);
                    assert!(
                        matches!(parent.value_type(captures[0]), Some(IrType::Array { length: n, .. }) if n == length)
                    );
                } else {
                    assert_eq!(
                        parent.counted_ranges.len(),
                        1,
                        "the ordinary loop stays at its source site"
                    );
                    assert!(
                        program
                            .functions()
                            .iter()
                            .all(|function| function.synthesis().is_none())
                    );
                    assert!(
                        program
                            .actualization_ledger()
                            .iter()
                            .any(|row| row.contains("declined:")
                                && row.contains("conservative estimate"))
                    );
                }
                let module = emit_llvm_with_layout(&program, target)
                    .expect("lowering and emission must use the same target")
                    .into_string();
                let frames = module
                    .lines()
                    .filter_map(|line| line.split_once("call ptr @wf__par_acquire_lane(i64 "))
                    .map(|(_, tail)| {
                        tail.split_once(')')
                            .expect("closed frame-size argument")
                            .0
                            .parse::<u64>()
                            .expect("constant frame size")
                    })
                    .collect::<Vec<_>>();
                assert_eq!(frames, expected_bytes.into_iter().collect::<Vec<_>>());
            });
        }
    }
}

pub(crate) fn with_ir_mode<ResultValue>(
    source: &[u8],
    overlap: OverlapLowering,
    run: impl FnOnce(&IrProgram) -> ResultValue,
) -> ResultValue {
    with_checked(source, |checked| {
        let ir = lower_checked(checked, overlap).expect("checked system program must lower");
        for function in ir.functions() {
            for source in &function.source_calls {
                let (target, arguments) = call_definition(function, source.result);
                let signature = ir.functions()[target as usize]
                    .source_signature
                    .as_ref()
                    .expect("a source call retains a source callee");
                assert_eq!(source.arguments.len(), arguments.len());
                assert_eq!(signature.parameters.len(), arguments.len());
                if let Some(argument) = source.returned_borrow_argument {
                    assert!(argument < arguments.len());
                    assert_ne!(signature.parameters[argument], IrSourceMode::Own);
                    assert_ne!(signature.result, IrSourceMode::Own);
                }
            }
        }
        run(&ir)
    })
}

pub(crate) fn with_checked<ResultValue>(
    source: &[u8],
    run: impl FnOnce(crate::semantic::CheckedProgram) -> ResultValue,
) -> ResultValue {
    let inputs = [SourceInput::new("test.wf", source)];
    let Ok(bundle) = SourceBundle::with_prelude(&inputs, SOURCE_LIMITS) else {
        panic!("lowering test bundle must be valid");
    };
    let LexOutcome::Complete(lexed) = lex(&bundle, LEX_LIMITS) else {
        panic!("lowering test source must lex");
    };
    let TerminalOutcome::Complete(classified) = classify_terminals(
        &lexed,
        lexed.source_bundle().rule_set().grammar_hash(),
        TerminalLimits {
            max_tokens: LEX_LIMITS.max_tokens,
        },
    ) else {
        panic!("lowering test source must classify");
    };
    let ParseOutcome::Complete(parsed) = parse(classified, PARSE_LIMITS) else {
        panic!("lowering test source must parse");
    };
    let FinalizeOutcome::Complete(finalized) = finalize(parsed, FINALIZE_LIMITS) else {
        panic!("lowering test derivation must finalize");
    };
    let CanonicalOutcome::Complete(canonical) = audit_canonical(*finalized, CANONICAL_LIMITS)
    else {
        panic!("lowering test source must be canonical");
    };
    let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
        panic!("lowering test source must resolve");
    };
    let outcome = check_semantics(&resolved, crate::VerdictScope::Bundle);
    let SemanticOutcome::Complete(checked) = outcome else {
        panic!("lowering test source must check: {outcome:?}");
    };
    run(*checked)
}

fn call_definition(function: &IrFunction, result: IrValueId) -> (u32, &[IrValueId]) {
    function
        .blocks()
        .iter()
        .flat_map(IrBlock::instructions)
        .find_map(|instruction| match instruction {
            IrInstruction::Define {
                result: defined,
                operation:
                    IrOperation::Call {
                        function,
                        arguments,
                    },
                ..
            } if *defined == result => Some((*function, arguments.as_slice())),
            _ => None,
        })
        .expect("source metadata must name an actual IR call")
}

/// Retired subject: physical release specialization over the store axis, which
/// the two `physical_call_inventory_*` tests drove with `Heap<'s>`, `region`
/// blocks, `arena_frame` and `Box<'s, T>`; v0.60 has one heap [STOR-8], no
/// region and no store parameter, so a `Box` has exactly one release and the
/// axis those tests measured no longer exists. Successor: this test, which
/// states the consequence -- one physical variant per source function, with
/// the calls of each variant closed inside the inventory.
#[test]
fn physical_call_inventory_gives_one_variant_per_function_under_one_heap() {
    let source = br#"fn pass<T>(value: T) -> result: T pure {
  return move value;
}

fn observe(cell: &Box<u64>, witness: &Box<u64>) -> result: unit pure {
  return unit;
}

fn relay(cell: Box<u64>) -> result: Box<u64> pure {
  return pass::<Box<u64>>(value: move cell);
}

fn main() -> status: std::process::ExitStatus pure {
  let first = box_new::<u64>(value: 1_u64);
  let second = box_new::<u64>(value: 2_u64);
  let first_decision = decision_cell_new();
  let second_decision = decision_cell_new();
  let ready = relay(cell: move first);
  observe(cell: &ready, witness: &second);
  observe(cell: &second, witness: &ready);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_checked(source, |checked| {
        let plan = super::specialize::PhysicalFunctions::build(&checked.data)
            .expect("accepted call inventory must close");
        // This fixture calls both constructors twice. PRE-1's ordinary ABI
        // needs one definition per reached instance, not one for every
        // available declaration. The remaining compiler-owned records have
        // no call here and must not introduce runtime link dependencies.
        // These expectations come from the source above, not the plan.
        let called_records = ["box_new", "decision_cell_new"];
        let expected_emitted = |function: &crate::semantic::CheckedFunction| {
            function.body.is_some()
                || !crate::lowering::COMPILER_OWNED_PRELUDE_ROWS
                    .contains(&function.name.as_str())
                || called_records.contains(&function.name.as_str())
        };
        for function in checked.data.executable_functions() {
            let variants = plan
                .variants
                .iter()
                .filter(|variant| variant.source == function.id)
                .count();
            let expected = usize::from(expected_emitted(function));
            assert_eq!(
                variants, expected,
                "{}: one heap leaves one release environment, and every ordinary \
                 definition is still emitted",
                function.name
            );
        }
        for variant in &plan.variants {
            assert!(
                variant
                    .calls
                    .iter()
                    .all(|(_, target)| (*target as usize) < plan.variants.len()),
                "every call names a variant of this inventory"
            );
        }
        assert_eq!(
            plan.variants
                .iter()
                .map(|variant| variant.source)
                .collect::<Vec<_>>(),
            checked
                .data
                .executable_functions
                .iter()
                .copied()
                .filter(|source| {
                    let function = &checked.data.functions[source.0 as usize];
                    expected_emitted(function)
                })
                .collect::<Vec<_>>(),
            "physical order follows ordinary discovery order"
        );
    });
}

/// Retired subject: `physical_call_inventory_closes_captured_regions_and_recursive_edges`,
/// whose first half measured two release classes over the store axis. That
/// axis is gone with regions and store parameters [STOR-8]. Its second half is
/// not: a recursive source function's own call still has to name a variant of
/// this inventory, and under one heap that variant is the caller's own, so the
/// edge closes on itself. A `Box` release is "its content's compiler-derived
/// release followed by one compiler-derived heap free" [STOR-3] with nothing
/// left for a second environment to vary.
#[test]
fn physical_call_inventory_closes_a_recursive_edge_on_its_own_variant() {
    let source = br#"fn descend(cell: &Box<u64>, again: Bool) -> result: unit reads(cell) {
  if again {
    let stop = False();
    descend(cell: cell, again: stop);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let observed_state = box_new::<u64>(value: 1_u64);
  let start = True();
  descend(cell: &observed_state, again: start);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_checked(source, |checked| {
        let plan = super::specialize::PhysicalFunctions::build(&checked.data)
            .expect("accepted recursive call inventory must close");
        let recursive = checked
            .data
            .functions
            .iter()
            .find(|function| function.name == "descend")
            .expect("recursive source declaration")
            .id;
        let variants = plan
            .variants
            .iter()
            .enumerate()
            .filter(|(_, variant)| variant.source == recursive)
            .collect::<Vec<_>>();
        let [(index, variant)] = variants.as_slice() else {
            panic!("one heap leaves one variant of a recursive function: {variants:?}");
        };
        let [(_, target)] = variant.calls.as_slice() else {
            panic!("the body's one call must be retained: {:?}", variant.calls);
        };
        assert_eq!(
            *target as usize, *index,
            "the recursive call names the caller's own variant"
        );
        for variant in &plan.variants {
            assert!(
                variant
                    .calls
                    .iter()
                    .all(|(_, target)| (*target as usize) < plan.variants.len()),
                "every call names a variant of this inventory"
            );
        }
    });
}

fn source_call<'program>(
    program: &'program IrProgram,
    caller: &str,
    callee: &str,
) -> (&'program IrSourceCall, &'program [IrValueId]) {
    let caller = function(program, caller);
    caller
        .source_calls
        .iter()
        .find_map(|source| {
            let (target, arguments) = call_definition(caller, source.result);
            (program.functions()[target as usize].name() == callee).then_some((source, arguments))
        })
        .expect("the source call must have retained use metadata")
}

fn function<'program>(program: &'program IrProgram, name: &str) -> &'program IrFunction {
    program
        .functions()
        .iter()
        .find(|function| function.name() == name)
        .unwrap_or_else(|| panic!("lowered program must contain {name}"))
}

/// The one block of a straight-line function.
fn only_block(function: &IrFunction) -> &IrBlock {
    let [block] = function.blocks() else {
        panic!("expected one block, got {}", function.blocks().len());
    };
    block
}

fn return_drops(function: &IrFunction) -> &[IrDrop] {
    let IrTerminator::Return { drops, .. } = only_block(function).terminator() else {
        panic!("expected a return terminator");
    };
    drops
}

/// Retired subject: `&uniq` against `&` over one descriptor representation,
/// which v0.60 removed with the second reference kind [REF-1]; successor:
/// this test over the three modes v0.60 does have.
#[test]
fn source_signature_modes_distinguish_the_three_parameter_modes() {
    let source = format!(
        "fn owned(value: Box<u64>) -> result: unit pure {{\n  return unit;\n}}\n\nfn referenced(value: &Box<u64>) -> result: unit pure {{\n  return unit;\n}}\n\nfn ranged(value: &[u8]) -> result: unit pure {{\n  return unit;\n}}\n\n{PLAIN_ENTRY}"
    );
    with_ir(source.as_bytes(), |program| {
        for (name, mode) in [
            ("owned", IrSourceMode::Own),
            ("referenced", IrSourceMode::Reference),
            ("ranged", IrSourceMode::Range),
        ] {
            let lowered = function(program, name);
            let signature = lowered
                .source_signature
                .as_ref()
                .expect("a source signature");
            assert_eq!(signature.parameters, [mode]);
            assert_eq!(signature.result, IrSourceMode::Own);
            assert_eq!(
                return_drops(lowered).len(),
                usize::from(mode == IrSourceMode::Own),
                "only an owned parameter carries a compiler-derived release"
            );
        }
    });
}

/// Retired subject: a borrow-mode *result*, which [REF-3] removed when it
/// forbade returning a reference; successor: this test, which states that the
/// declared result mode of every v0.60 function is `own`.
#[test]
fn source_signature_results_are_owned_because_no_reference_escapes() {
    let source = format!(
        "fn owned(value: u64) -> result: u64 pure {{\n  return value;\n}}\n\nfn read(value: &u64) -> result: u64 reads(value) {{\n  return value^;\n}}\n\n{PLAIN_ENTRY}"
    );
    with_ir(source.as_bytes(), |program| {
        for (name, mode) in [
            ("owned", IrSourceMode::Own),
            ("read", IrSourceMode::Reference),
        ] {
            let lowered = function(program, name);
            let signature = lowered
                .source_signature
                .as_ref()
                .expect("a source signature");
            assert_eq!(signature.parameters, [mode]);
            assert_eq!(signature.result, IrSourceMode::Own);
            assert!(!matches!(lowered.result(), IrType::Address(_)));
        }
    });
}

#[test]
fn source_signature_modes_are_not_invented_for_synthesized_functions() {
    let source = format!(
        "fn folded(lo: u64, hi: u64) -> result: u64 pure {{\n  let total = 0_u64;\n  for @points (i in lo..hi) {{\n    set total = total +wrap i;\n  }}\n  return total;\n}}\n\n{PLAIN_ENTRY}"
    );
    with_ir_mode(source.as_bytes(), OverlapLowering::On, |program| {
        let generated = program
            .functions()
            .iter()
            .filter(|function| function.synthesis().is_some())
            .collect::<Vec<_>>();
        assert!(
            !generated.is_empty(),
            "the reduction must exercise synthesized signatures: {:?}",
            program.actualization_ledger()
        );
        for function in generated {
            assert_eq!(function.source_signature, None);
        }
        let source = function(program, "folded");
        assert_eq!(
            source
                .source_signature
                .as_ref()
                .expect("a source signature")
                .parameters,
            [IrSourceMode::Own, IrSourceMode::Own]
        );
    });
}

/// The subject is the use record each source call retains: a borrow and a
/// consume of one binding are distinguished by their argument kinds.
/// Whether the two calls receive the same IR operand is the lowering's own
/// representation choice (a reference argument is the address of the owner's
/// slot, a consumed Box is the pointer loaded from it) and is pinned by no
/// rule and no design decision, so this test does not assert it (owner,
/// 2026-09-20: the specification does not govern the IR).
#[test]
fn source_call_uses_distinguish_borrow_and_consume_of_one_binding() {
    let source = format!(
        "fn inspect(value: &Box<Array<u8>>) -> result: u64 reads(value) {{\n  return value^.inner.len;\n}}\n\nfn consume(value: Box<Array<u8>>) -> result: u64 pure {{\n  return value.inner.len;\n}}\n\nfn run() -> result: u64 pure {{\n  let data = box_array_filled::<u8>(count: 2_u64, value: 7_u8);\n  let before = inspect(value: &data);\n  let after = consume(value: move data);\n  return after;\n}}\n\n{PLAIN_ENTRY}"
    );
    with_ir(source.as_bytes(), |program| {
        let (borrow, _borrowed_values) = source_call(program, "run", "inspect");
        let (consume, _consumed_values) = source_call(program, "run", "consume");
        assert_ne!(borrow.result, consume.result);
        assert_eq!(borrow.arguments, [IrSourceArgument::Borrow]);
        assert_eq!(
            consume.arguments,
            [IrSourceArgument::Binding { consume_root: true }]
        );
    });
}

// Retired test: `source_call_uses_keep_unique_holder_transfer_distinct_from_owning_storage`,
// whose subject was the transfer of a `&uniq` holder out of a callee; v0.60
// has one reference kind [REF-1] and returns none of them [REF-3], and its
// successor is `source_signature_results_are_owned_because_no_reference_escapes`.

#[test]
fn source_call_uses_retain_projected_root_consumption() {
    let source = format!(
        "struct Packet {{\n  first: Box<u64>;\n  second: Box<u64>;\n}}\n\nfn consume(value: Box<u64>) -> result: unit pure {{\n  return unit;\n}}\n\nfn run() -> result: unit pure {{\n  let first = box_new::<u64>(value: 3_u64);\n  let second = box_new::<u64>(value: 5_u64);\n  let packet = Packet(first: move first, second: move second);\n  return consume(value: move packet.first);\n}}\n\n{PLAIN_ENTRY}"
    );
    with_ir(source.as_bytes(), |program| {
        let (call, _) = source_call(program, "run", "consume");
        assert_eq!(
            call.arguments,
            [IrSourceArgument::Projection { consume_root: true }]
        );
        assert_eq!(call.returned_borrow_argument, None);
    });
}

/// Retired subject: the returned-borrow candidate of a call, which [REF-3]
/// removed when it forbade returning a reference; successor: this test, which
/// keeps the indexed-borrow *argument* half of the same question.
#[test]
fn source_call_uses_retain_the_actual_indexed_borrow_candidate() {
    let source = br#"struct Row {
  value: u64;
}

fn select(stamp: u64, value: &Row) -> result: u64 reads(value) {
  return value^.value;
}

fn main() -> status: std::process::ExitStatus pure {
  let rows = slots_new::<Row, 2>();
  let first = Row(value: 3_u64);
  place_back(window: &rows, value: first);
  let second = Row(value: 5_u64);
  place_back(window: &rows, value: second);
  let observed = select(stamp: 7_u64, value: &rows[1_u64]);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let (call, arguments) = source_call(program, "main", "select");
        assert_eq!(call.returned_borrow_argument, None);
        assert_eq!(
            call.arguments,
            [IrSourceArgument::Value, IrSourceArgument::Borrow]
        );
        assert!(
            function(program, "main")
                .blocks()
                .iter()
                .flat_map(IrBlock::instructions)
                .any(|instruction| matches!(
                    instruction,
                    IrInstruction::Define {
                        result,
                        operation: IrOperation::ProjectAddress {
                            projection: super::IrPlaceStep::RunElement { .. },
                            ..
                        },
                        ..
                    } if *result == arguments[1]
                ))
        );
    });
}

#[test]
fn counted_range_cfg_emits_with_distinct_header_update_and_exit_interfaces() {
    let source = br#"fn count() -> result: u64 pure {
  let total = 0_u64;
  for @items (i in 18446744073709551614_u64..18446744073709551615_u64) {
    set total = i;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let counted = function(program, "count");
        if let Err(error) = crate::emit_llvm(program) {
            panic!("counted IR must emit: {error:?}\n{counted:#?}");
        }
        assert!(counted.blocks().len() >= 6);
        assert!(counted.blocks().iter().any(|block| {
            matches!(
                block.terminator(),
                IrTerminator::Match {
                    enum_type: super::IrEnumType::Bool,
                    ..
                }
            )
        }));
        let hidden_updates = counted
            .blocks()
            .iter()
            .flat_map(IrBlock::instructions)
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::Integer {
                            operation: IrIntegerOperation::AddExact,
                            operand_type: IrType::Integer {
                                width: 64,
                                signed: false,
                            },
                            ..
                        },
                        ..
                    }
                )
            })
            .count();
        assert_eq!(
            hidden_updates, 1,
            "MAX-1..MAX must retain exactly the compiler-owned unit update"
        );
    });
}

#[test]
fn counted_break_and_return_edges_do_not_enter_the_hidden_update() {
    let source = br#"fn leave_by_break(stop: Bool) -> result: u64 pure {
  for @scan (i in 0_u64..2_u64) {
    if stop {
      break @scan;
    }
  }
  return 7_u64;
}

fn leave_by_return(stop: Bool) -> result: u64 pure {
  for @scan (i in 0_u64..2_u64) {
    if stop {
      return 9_u64;
    }
  }
  return 7_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let hidden_update_count = |function: &IrFunction| {
            function
                .blocks()
                .iter()
                .flat_map(IrBlock::instructions)
                .filter(|instruction| {
                    matches!(
                        instruction,
                        IrInstruction::Define {
                            operation: IrOperation::Integer {
                                operation: IrIntegerOperation::AddExact,
                                operand_type: IrType::Integer {
                                    width: 64,
                                    signed: false,
                                },
                                ..
                            },
                            ..
                        }
                    )
                })
                .count()
        };

        let breaking = function(program, "leave_by_break");
        assert_eq!(
            hidden_update_count(breaking),
            1,
            "the normal fallthrough keeps one hidden update"
        );
        let exit_blocks = breaking
            .blocks()
            .iter()
            .enumerate()
            .filter_map(|(index, block)| {
                matches!(block.terminator(), IrTerminator::Return { .. }).then_some(index)
            })
            .collect::<Vec<_>>();
        assert_eq!(
            exit_blocks.len(),
            1,
            "the break fixture has one final return"
        );
        let exit = exit_blocks[0];
        let jumps_to_exit = breaking
            .blocks()
            .iter()
            .filter(|block| {
                matches!(
                    block.terminator(),
                    IrTerminator::Jump { target, .. } if target.index() == exit
                )
            })
            .count();
        assert_eq!(
            jumps_to_exit, 2,
            "the false header and break edge must reach the exit directly"
        );

        let returning = function(program, "leave_by_return");
        assert_eq!(
            hidden_update_count(returning),
            1,
            "the non-returning branch keeps one hidden update"
        );
        let returns = returning
            .blocks()
            .iter()
            .filter(|block| matches!(block.terminator(), IrTerminator::Return { .. }))
            .count();
        assert_eq!(
            returns, 2,
            "the body return must remain a return edge beside the false-header exit"
        );
    });
}

#[test]
fn counted_range_carries_one_stable_binder_address_for_body_local_shared_borrows() {
    let source = br#"fn count() -> result: u64 pure {
  let total = 0_u64;
  let upper = 2_u64;
  for @items (i in 0_u64..upper) {
    let observed_state = &i;
    let seen = observed_state^;
    set total = total +wrap seen;
    set upper = 0_u64;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let counted = function(program, "count");
        if let Err(error) = crate::emit_llvm(program) {
            panic!("addressed counted binder IR must emit: {error:?}\n{counted:#?}");
        }
        let address_count = counted
            .blocks()
            .iter()
            .flat_map(IrBlock::instructions)
            .filter(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::AddressOf { .. },
                        ..
                    }
                )
            })
            .count();
        assert_eq!(address_count, 1, "the binder storage is allocated once");
    });
}

/// Every block parameter of `function` whose incoming `Jump` edges all carry
/// one value, written independently of the lowering's merge: either the
/// arguments are all one value or the parameter itself, or following
/// parameter-to-parameter forwarding ends in a single non-parameter value.
fn redundant_block_parameters(function: &IrFunction) -> Vec<IrValueId> {
    use std::collections::{HashMap, HashSet};
    let mut incoming: HashMap<IrValueId, Vec<IrValueId>> = HashMap::new();
    for block in function.blocks() {
        if let IrTerminator::Jump {
            target, arguments, ..
        } = block.terminator()
        {
            for ((parameter, _), argument) in function.blocks()[target.index()]
                .parameters()
                .iter()
                .zip(arguments)
            {
                incoming.entry(*parameter).or_default().push(*argument);
            }
        }
    }
    let mut found = Vec::new();
    for (parameter, arguments) in &incoming {
        let others: HashSet<_> = arguments
            .iter()
            .filter(|argument| *argument != parameter)
            .collect();
        let mut terminals = HashSet::new();
        let mut seen = HashSet::from([*parameter]);
        let mut pending = arguments.clone();
        while let Some(value) = pending.pop() {
            match incoming.get(&value) {
                Some(forwarded) if seen.insert(value) => pending.extend(forwarded.iter().copied()),
                Some(_) => {}
                None => {
                    terminals.insert(value);
                }
            }
        }
        if others.len() == 1 || terminals.len() == 1 {
            found.push(*parameter);
        }
    }
    found.sort();
    found
}

/// Every value `function` reads, and every value a table of it names, is a
/// function parameter, a remaining block parameter or an instruction result,
/// and its definition dominates the reader.
fn assert_uses_follow_definitions(function: &IrFunction) {
    let blocks = function.blocks();
    let successors = |block: &IrBlock| -> Vec<usize> {
        match block.terminator() {
            IrTerminator::Jump { target, .. } => vec![target.index()],
            IrTerminator::Match { targets, .. } => targets
                .iter()
                .map(|target| target.block().index())
                .collect(),
            IrTerminator::IntegerMatch {
                targets, default, ..
            } => targets
                .iter()
                .map(|target| target.block().index())
                .chain(default.iter().map(|block| block.index()))
                .collect(),
            IrTerminator::Return { .. } | IrTerminator::Unreachable => Vec::new(),
        }
    };
    if blocks.is_empty() {
        // A bodiless function (a host or runtime entry) has nothing to read.
        return;
    }
    let mut reachable = vec![false; blocks.len()];
    let mut pending = vec![0];
    while let Some(index) = pending.pop() {
        if !std::mem::replace(&mut reachable[index], true) {
            pending.extend(successors(&blocks[index]));
        }
    }
    // dominators[b][d]: block d dominates reachable block b.
    let mut dominators = vec![vec![true; blocks.len()]; blocks.len()];
    dominators[0] = (0..blocks.len()).map(|index| index == 0).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for index in (1..blocks.len()).filter(|index| reachable[*index]) {
            let mut next = vec![true; blocks.len()];
            for (predecessor, block) in blocks.iter().enumerate() {
                if reachable[predecessor] && successors(block).contains(&index) {
                    for (flag, other) in next.iter_mut().zip(&dominators[predecessor]) {
                        *flag &= *other;
                    }
                }
            }
            next[index] = true;
            if next != dominators[index] {
                dominators[index] = next;
                changed = true;
            }
        }
    }
    // Where each value is defined: (block, position), parameters at position 0.
    let mut defined = std::collections::HashMap::new();
    for (parameter, _) in function.parameters() {
        defined.insert(*parameter, (0, 0));
    }
    for (index, block) in blocks.iter().enumerate() {
        for (parameter, _) in block.parameters() {
            assert!(
                defined.insert(*parameter, (index, 0)).is_none(),
                "{}: {parameter:?} is defined twice",
                function.name()
            );
        }
        for (position, instruction) in block.instructions().iter().enumerate() {
            if let IrInstruction::Define { result, .. } = instruction {
                assert!(
                    defined.insert(*result, (index, position + 1)).is_none(),
                    "{}: {result:?} is defined twice",
                    function.name()
                );
            }
        }
    }
    let defined_before = |value: IrValueId, block: usize, position: usize| {
        let Some(&(home, at)) = defined.get(&value) else {
            return false;
        };
        if home == block {
            at < position || at == 0
        } else {
            dominators[block][home]
        }
    };
    for (index, block) in blocks
        .iter()
        .enumerate()
        .filter(|(index, _)| reachable[*index])
    {
        for (position, instruction) in block.instructions().iter().enumerate() {
            for operand in instruction.operands() {
                assert!(
                    defined_before(operand, index, position + 1),
                    "{}: {operand:?} is read in block {index} before a dominating definition",
                    function.name()
                );
            }
        }
        for operand in block.terminator().operands() {
            assert!(
                defined_before(operand, index, block.instructions().len() + 1),
                "{}: {operand:?} is read by block {index}'s terminator before a dominating definition",
                function.name()
            );
        }
    }
    let named = function
        .counted_ranges
        .iter()
        .flat_map(|range| [range.lower, range.upper])
        .chain(function.source_calls.iter().map(|call| call.result))
        .chain(
            function
                .overlaps
                .iter()
                .flat_map(|group| group.members.clone()),
        );
    for value in named {
        assert!(
            defined.contains_key(&value),
            "{}: a table names {value:?}, which nothing defines",
            function.name()
        );
    }
}

/// Fills a gap the hand-built tests of `merge_equal_block_parameters` leave:
/// they cannot show the shapes the builder really produces. No existing test
/// asserts, on lowered source, that a join leaves no parameter carrying one
/// value or that a counted range's bounds name values that survive. It lowers
/// without running, in the one source with nested counted loops and a join
/// that the old test already compiled, plus a nest whose inner bound is a
/// binding the outer loop carries, and a loop that sets a carried variable back
/// to its pre-loop value on one arm.
#[test]
fn nested_counted_breaks_keep_each_exit_interface_local_to_its_range() {
    let source = br#"fn count() -> result: u64 pure {
  let total = 0_u64;
  for @outer (i in 0_u64..4_u64) {
    for @inner (j in 0_u64..4_u64) {
      set total = total +wrap 1_u64;
      break @inner;
    }
    if i == 1_u64 {
      break @outer;
    }
  }
  return total;
}

fn nest() -> result: u64 pure {
  let bound = 4_u64;
  let total = 0_u64;
  for @rows (i in 0_u64..4_u64) {
    for @columns (j in 0_u64..bound) {
      set total = total +wrap 1_u64;
    }
  }
  return total;
}

fn restore() -> result: u64 pure {
  let base = 7_u64;
  let carried = base;
  let steps = 0_u64;
  for @trips (i in 0_u64..4_u64) {
    if i == 2_u64 {
      set steps = steps +wrap 1_u64;
    } else {
      set carried = base;
    }
  }
  return carried +wrap steps;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let counted = function(program, "count");
        if let Err(error) = crate::emit_llvm(program) {
            panic!("nested counted IR must emit: {error:?}\n{counted:#?}");
        }
        // Every function is checked before one assertion reports, so a failure
        // names all the functions that keep a redundant parameter, not the
        // first one the iteration reaches.
        let redundant: Vec<(String, Vec<IrValueId>)> = program
            .functions()
            .iter()
            .map(|function| {
                (
                    function.name().to_owned(),
                    redundant_block_parameters(function),
                )
            })
            .filter(|(_, parameters)| !parameters.is_empty())
            .collect();
        assert!(
            redundant.is_empty(),
            "no join or loop header may carry one value as a parameter: {redundant:?}"
        );
        for function in program.functions() {
            assert_uses_follow_definitions(function);
        }
        // The inner loop's bound is the outer loop's carried `bound`: the
        // table check above is vacuous unless `nest` really has two ranges.
        assert_eq!(function(program, "nest").counted_ranges.len(), 2);
    });
}

/// Retired subject: the `dispose` statement's explicit release edge, which
/// v0.60 has no spelling for -- an affine value is released early by moving it
/// into a function that consumes it [PROV-6]; successor: this test, which
/// keeps the addressed-cleanup half, that a release names its place instead of
/// loading a second whole-owner snapshot.
#[test]
fn addressed_cleanup_keeps_places_instead_of_whole_owner_snapshots() {
    let source = format!(
        r#"struct Holder {{
  bytes: Box<u64>;
  stamp: u64;
}}

fn touch(value: &Holder) -> result: unit writes(value.stamp) {{
  set value^.stamp = 41_u64;
  return unit;
}}

fn release_holder(value: Holder) -> result: unit pure {{
  touch(value: &value);
  return unit;
}}

{PLAIN_ENTRY}"#
    );
    with_ir(source.as_bytes(), |program| {
        let function = function(program, "release_holder");
        let mut groups = Vec::new();
        for block in function.blocks() {
            for instruction in block.instructions() {
                assert!(
                    !matches!(
                        instruction,
                        IrInstruction::Define {
                            operation: IrOperation::Load {
                                referent: super::IrAddressed::Nominal(_),
                                ..
                            },
                            ..
                        }
                    ),
                    "cleanup must not capture a second aggregate owner"
                );
                if let IrInstruction::Drops(drops) = instruction {
                    groups.push(drops.as_slice());
                }
            }
            if let IrTerminator::Return { drops, .. } = block.terminator()
                && !drops.is_empty()
            {
                groups.push(drops.as_slice());
            }
        }
        assert_eq!(groups.len(), 1, "one scope exit, one release group");
        for drops in groups {
            let [field, owner] = drops else {
                panic!("field release then owner node, got {drops:?}");
            };
            // The cell is the field that derives release work; the owner node
            // is the struct the walk runs over [PROV-6].
            assert!(matches!(field.ty(), IrType::Nominal(_)));
            assert!(matches!(owner.ty(), IrType::Nominal(_)));
            assert_ne!(field.ty(), owner.ty());
            for drop in drops {
                let IrDropSubject::Place(address) = drop.subject() else {
                    panic!("an addressed owner keeps its cleanup place");
                };
                let Some(IrType::Address(referent)) = function.value_type(address) else {
                    panic!("cleanup place must retain its content type");
                };
                assert_eq!(referent.ty(), drop.ty());
            }
        }
    });
}

#[test]
fn an_unused_state_writing_call_reaches_ir() {
    let source = format!(
        "struct Pair {{\n  left: u64;\n}}\n\n\
         fn mutate(pair: &Pair) -> result: unit writes(pair.left) {{\n  \
         set pair^.left = 1_u64;\n  return unit;\n}}\n\n\
         fn wrapper(pair: &Pair) -> result: unit writes(pair.left) {{\n  \
         mutate(pair: pair);\n  return unit;\n}}\n\n\
         {PLAIN_ENTRY}"
    );
    with_ir(source.as_bytes(), |program| {
        let wrapper = function(program, "wrapper");
        assert!(wrapper.blocks().iter().any(|block| {
            block.instructions().iter().any(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::Call { function: 0, .. },
                        ..
                    }
                )
            })
        }));
    });
}

#[test]
fn ordinary_requires_is_not_lowered_as_a_callee_prologue() {
    let source = br#"fn bounded(value: u64) -> result: u64 pure contract {
  requires value < 8_u64;
} {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  let value = 4_u64;
  let result = bounded(value: value);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let bounded = function(program, "bounded");
        assert!(
            bounded
                .blocks()
                .iter()
                .flat_map(IrBlock::instructions)
                .next()
                .is_none(),
            "an ordinary requirement is a call-site obligation and contributes no executable callee prologue"
        );
    });
}

#[test]
fn source_proof_is_erased_before_typed_ir() {
    // The entering state alone does not order the two products [DER-3], so
    // the certificate is needed.
    let source = br#"fn plain(scale: u64, low: u64, high: u64) -> result: u64 pure contract {
  requires scale <= 1000_u64;
  requires high <= 1000_u64;
  requires low <= high;
} {
  let bottom = scale * low;
  let top = scale * high;
  return bottom +wrap top;
}

fn prove_only(scale: u64, low: u64, high: u64) -> result: u64 pure contract {
  requires scale <= 1000_u64;
  requires high <= 1000_u64;
  requires low <= high;
} {
  let bottom = scale * low;
  let top = scale * high;
  invariant ordered: bottom <= top {
    use scale times (low <= high);
  }
  return bottom +wrap top;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let plain = function(program, "plain");
        let proved = function(program, "prove_only");
        assert_eq!(
            proved.parameters(),
            plain.parameters(),
            "the erased proof contributes no parameter or value dependency"
        );
        assert_eq!(proved.result(), plain.result());
        // Each instruction's source names the statement it came from, which
        // the proof statement before it moves; a source is no instruction.
        let without_sources = |function: &crate::IrFunction| {
            let mut blocks = function.blocks().to_vec();
            for block in &mut blocks {
                block.sources.clear();
            }
            blocks
        };
        assert_eq!(
            without_sources(proved),
            without_sources(plain),
            "PRF-1 contributes no instruction, effect, branch, runtime check, or terminator change"
        );
        assert_eq!(proved.overlaps(), plain.overlaps());
    });
}

/// The shared constructor body must retain the OP-9 ceiling of its stored
/// type, including empty repeated pairs and a fixed type deeper than the
/// former lowering-only limit of 64. Expected sizes come from OP-9's
/// sequence rule, independently of the implementation.
#[test]
fn stored_layout_ceilings_agree_across_lowering() {
    let mut declarations =
        "struct Giant {\n  words: Array<u64, 2305843009213693952>;\n}\n\n".to_owned();
    declarations.push_str("struct Layer0 {\n  value: u64;\n}\n\n");
    for depth in 1..=66 {
        declarations.push_str(&format!(
            "struct Layer{depth} {{\n  value: Layer{};\n}}\n\n",
            depth - 1
        ));
    }
    for (stored, size, align) in [
        ("Array<Array<u64, 0>, 4>", 0_u64, 1_u64),
        ("Slots<Array<u64, 0>, 4>", 8, 8),
        ("Ring<Array<u64, 0>, 4>", 16, 8),
        ("Array<Giant, 0>", 0, 1),
        ("Slots<Giant, 0>", 8, 8),
        ("Ring<Giant, 0>", 16, 8),
        ("Layer66", 8, 8),
    ] {
        let source = format!(
            "{declarations}fn main() -> status: std::process::ExitStatus pure {{\n  let cells = box_slots_new::<{stored}>(capacity: 0_u64);\n  free_empty(window: move cells);\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        with_ir(source.as_bytes(), |program| {
            let expected = super::IrLayoutCeiling {
                size: super::IrLayoutMagnitude::Finite(size),
                align,
                stride: super::IrLayoutMagnitude::Finite(size.max(1)),
            };
            let body_ceilings = program
                .functions()
                .iter()
                .flat_map(IrFunction::blocks)
                .flat_map(IrBlock::instructions)
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation: IrOperation::WindowBlockNew { obligations, .. },
                        ..
                    } => Some(obligations.layout_ceiling),
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(body_ceilings, vec![expected], "lowered {stored}");
        });
    }
}

// Retired: buffer_allocations_lower_the_source_proved_length_ceiling_into_target_obligations.
// Its subject, each allocation site's proved [OP-9] count bound carried on
// its own call into target qualification, retired with v0.87's [OP-9]: a
// count carries no static bound, and the emitted operation checks the size it
// computes, which the backend exhaustion tests observe at run time.

#[test]
fn an_uninhabited_function_keeps_its_abi_and_lowers_to_one_unreachable_block() {
    let source = br#"fn impossible(value: i32) -> out: i32 pure contract {
  requires value == 0_i32;
  requires value != 0_i32;
} {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let impossible = function(program, "impossible");
        assert_eq!(impossible.parameters().len(), 1);
        assert_eq!(
            impossible.result(),
            IrType::Integer {
                width: 32,
                signed: true,
            }
        );
        let [entry] = impossible.blocks() else {
            panic!("an uninhabited function must lower to exactly one block");
        };
        assert!(entry.instructions().is_empty());
        assert_eq!(entry.terminator(), &IrTerminator::Unreachable);
    });
}

#[test]
fn physical_call_inventory_omits_proof_closed_body_edges() {
    let source = br#"fn child() -> result: unit pure {
  return unit;
}

fn impossible(value: i32) -> result: unit pure contract {
  requires value == 0_i32;
  requires value != 0_i32;
} {
  child();
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_checked(source, |checked| {
        let impossible = checked
            .data
            .functions
            .iter()
            .find(|function| function.name == "impossible")
            .expect("impossible declaration");
        assert!(matches!(
            impossible.body_disposition,
            crate::semantic::CheckedBodyDisposition::Uninhabited { .. }
        ));
        assert!(impossible.body.iter().flatten().any(|statement| matches!(
            statement,
            crate::semantic::CheckedStatement::Evaluate {
                value: crate::semantic::CheckedExpression::UserCall { .. },
                ..
            }
        )));
        let plan = super::specialize::PhysicalFunctions::build(&checked.data)
            .expect("proof-closed functions retain their physical signature");
        let variant = plan
            .variants
            .iter()
            .find(|variant| variant.source == impossible.id)
            .expect("unreferenced source definition still emitted");
        assert!(
            variant.calls.is_empty(),
            "a proof-closed body has no executable calls"
        );
    });
}

#[test]
fn a_buffer_release_retains_its_owned_storage_type() {
    // STOR-3 release names ordinary owned storage; opaque drops are empty.
    // A runtime-capacity `Array<u8>` exists only as `Box` content [TYPE-9],
    // so the owner released here is the cell.
    with_ir(
        b"fn drop_buffer(values: Box<Array<u8>>) -> result: unit pure {\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        |program| {
            let [drop] = return_drops(function(program, "drop_buffer")) else {
                panic!("the buffer owner must be released once");
            };
            let IrType::Nominal(cell) = drop.ty() else {
                panic!("the released owner is the cell, got {:?}", drop.ty());
            };
            let super::IrNominalKind::Box { referent, .. } =
                program.nominal(cell).expect("cell nominal").kind()
            else {
                panic!("the released owner is a cell");
            };
            assert!(matches!(referent, IrType::Buffer { .. }));
        },
    );
}

/// The recognized byte-walk loop for the wide-probe tests, with `{MIDDLE}`
/// and `{STEP}` varied per case.
pub(crate) fn byte_walk_source(middle: &str, step: &str) -> Vec<u8> {
    format!(
        "fn main() -> status: std::process::ExitStatus pure {{\n  let fill = opaque_u8(value: 97_u8);\n  let data = box_array_filled::<u8>(count: 64_u64, value: fill);\n  let mark = 88_u8;\n  let seen = 0_u64;\n  let stop = data.inner.len;\n  let cursor = 0_u64;\n  loop @walk {{\n    let done = cursor >= stop;\n    if done {{\n      break @walk;\n    }}\n    let byte = data.inner[cursor];\n{middle}    set cursor = cursor +wrap {step};\n  }}\n  return std::process::exit_status(code: 0_u8);\n}}\n\nfn opaque_u8(value: u8) -> result: u8 pure {{\n  return value;\n}}\n"
    )
    .into_bytes()
}

pub(crate) const NEUTRAL_MIDDLE: &str = "    let newline = byte == 10_u8;\n    if newline {\n      set seen = seen +wrap 1_u64;\n    }\n    let lead = byte == mark;\n    if lead {\n      set seen = seen +wrap 2_u64;\n    }\n";

fn probe_needle_counts(program: &IrProgram) -> Vec<usize> {
    program
        .functions()
        .iter()
        .flat_map(IrFunction::blocks)
        .flat_map(IrBlock::instructions)
        .filter_map(|instruction| {
            let IrInstruction::Define {
                operation: IrOperation::BufferProbeSkip { needles, .. },
                ..
            } = instruction
            else {
                return None;
            };
            Some(needles.len())
        })
        .collect()
}

#[test]
fn indexed_aliases_select_one_private_family_and_one_block_per_resolved_root() {
    let source = crate::backend::tests::indexed_reductions::aliased_updates_of_one_operation();
    with_ir_mode(source.as_bytes(), OverlapLowering::On, |program| {
        for (name, count, blocked) in [
            ("calls", 1, true),
            ("direct", 1, false),
            ("fields", 2, true),
            ("fields_reversed", 2, true),
            ("mixed", 1, true),
        ] {
            let parent = function(program, name);
            let (chunk, families) = parent
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation: IrOperation::LoopSplit { chunk, indexed, .. },
                        ..
                    } if !indexed.is_empty() => Some((*chunk, indexed)),
                    _ => None,
                })
                .expect("compatible aliases must split");
            assert_eq!(families.len(), count, "{name}");
            assert!(
                families
                    .iter()
                    .all(|family| family.root.is_some() == blocked),
                "{name}"
            );
            assert!(
                families
                    .iter()
                    .all(|family| family.capture == families[0].capture),
                "{name}: one storage capture"
            );
            assert!(
                families
                    .iter()
                    .all(|family| family.count == families[0].count),
                "{name}: one resolved root length"
            );
            let chunk = &program.functions()[chunk as usize];
            let definitions = chunk
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define {
                        result, operation, ..
                    } => Some((*result, operation)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if name == "calls" {
                let blocks = definitions
                    .iter()
                    .filter_map(|(result, operation)| {
                        matches!(operation, IrOperation::IndexedBlock { .. }).then_some(*result)
                    })
                    .collect::<Vec<_>>();
                assert_eq!(blocks.len(), 1);
                let arguments = definitions
                    .iter()
                    .filter_map(|(_, operation)| match operation {
                        IrOperation::Call {
                            function,
                            arguments,
                        } if program.functions()[*function as usize].name() == "add_one" => {
                            Some(arguments[0])
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    arguments,
                    vec![blocks[0], blocks[0]],
                    "both aliases call with the same private block"
                );
            } else if name == "direct" {
                let slice = chunk.parameters()[3 + families[0].capture].0;
                let addresses = definitions
                    .iter()
                    .filter_map(|(_, operation)| match operation {
                        IrOperation::IndexedAddress { slice, .. } => Some(*slice),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    addresses,
                    vec![slice; 4],
                    "both reads and both writes use the same dense family"
                );
            }
        }
        if let Err(failure) = crate::emit_llvm(program) {
            panic!("resolved alias storage must emit: {failure:?}");
        }
    });
}

#[test]
fn nested_indexed_aliases_capture_enclosing_blocks_and_dense_families() {
    let source = include_bytes!("../../../tests/programs/parallel/indexed_calls.wf");
    with_ir_mode(source, OverlapLowering::On, |program| {
        for (name, blocked) in [("nested_alias_blocks", true), ("nested_alias_dense", false)] {
            let mut parent = function(program, name);
            let mut enclosing_storage = None;
            let mut enclosing_private = None;
            let mut enclosing_root = None;
            for depth in 0..2 {
                let splits = parent
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .filter_map(|instruction| match instruction {
                        IrInstruction::Define {
                            operation:
                                IrOperation::LoopSplit {
                                    chunk,
                                    captures,
                                    indexed,
                                    ..
                                },
                            ..
                        } => Some((*chunk, captures, indexed)),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(splits.len(), 1, "{name}: split at depth {depth}");
                let (chunk, captures, families) = splits[0];
                assert_eq!(families.len(), 1, "{name}: one resolved family");
                let family = &families[0];
                assert_eq!(family.root.is_some(), blocked, "{name}");
                assert_eq!(family.projection.fields, vec![0]);
                if let Some(storage) = enclosing_storage {
                    assert_eq!(
                        captures[family.capture], storage,
                        "{name}: inner join must target the outer leaf's storage"
                    );
                    assert_eq!(
                        family.root, enclosing_root,
                        "{name}: the inner array alias must retain the Holder owner"
                    );
                    if !blocked {
                        assert_eq!(
                            Some(captures[family.private]),
                            enclosing_private,
                            "the dense inner join must inherit the outer storage mode"
                        );
                    }
                }
                let chunk = &program.functions()[chunk as usize];
                let storage = chunk.parameters()[3 + family.capture].0;
                let private = chunk.parameters()[3 + family.private].0;
                let definitions = chunk
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .filter_map(|instruction| match instruction {
                        IrInstruction::Define {
                            result, operation, ..
                        } => Some((*result, operation)),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                let blocks = definitions
                    .iter()
                    .filter_map(|(result, operation)| match operation {
                        IrOperation::IndexedBlock { blocks } => Some((*result, *blocks)),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    blocks.len(),
                    usize::from(blocked),
                    "{name}: one block per root"
                );
                let slice = if blocked {
                    let root = family.root.as_ref().expect("root-shaped storage");
                    assert_eq!(root.fields, vec![0], "the block owns Holder.cells");
                    let (block, directory) = blocks[0];
                    assert_eq!(directory, storage);
                    let cells = definitions
                        .iter()
                        .find_map(|(result, operation)| match operation {
                            IrOperation::ProjectAddress {
                                address,
                                projection: crate::IrPlaceStep::Field { field: 0, .. },
                            } if *address == block => Some(*result),
                            _ => None,
                        })
                        .expect("cells project from the leaf's Holder block");
                    if depth == 0 {
                        let argument = definitions
                            .iter()
                            .find_map(|(_, operation)| match operation {
                                IrOperation::Call {
                                    function,
                                    arguments,
                                } if program.functions()[*function as usize].name()
                                    == "add_field" =>
                                {
                                    Some(arguments[0])
                                }
                                _ => None,
                            })
                            .expect("outer helper call");
                        assert_eq!(argument, block, "the helper borrows the same Holder block");
                    }
                    definitions
                        .iter()
                        .find_map(|(result, operation)| {
                            matches!(operation, IrOperation::SliceFromRun { run, .. } if *run == cells)
                                .then_some(*result)
                        })
                        .expect("the indexed range comes from the leaf's cells")
                } else {
                    storage
                };
                if depth == 1 || !blocked {
                    let addresses = definitions
                        .iter()
                        .filter_map(|(_, operation)| match operation {
                            IrOperation::IndexedAddress { slice, .. } => Some(*slice),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(
                        addresses,
                        vec![slice; 2],
                        "{name}: the read and write must use the remapped family at depth {depth}"
                    );
                }
                enclosing_storage = Some(storage);
                enclosing_private = Some(private);
                enclosing_root = family.root.clone();
                parent = chunk;
            }
        }
    });
}

#[test]
fn a_recognized_byte_walk_gains_one_wide_probe_with_its_needles() {
    with_ir(&byte_walk_source(NEUTRAL_MIDDLE, "1_u64"), |program| {
        assert_eq!(probe_needle_counts(program), vec![2]);
    });
}

#[test]
fn an_effect_on_the_quiet_path_declines_the_wide_probe() {
    let middle = format!("{NEUTRAL_MIDDLE}    set seen = seen +wrap 1_u64;\n");
    with_ir(&byte_walk_source(&middle, "1_u64"), |program| {
        assert_eq!(probe_needle_counts(program), Vec::<usize>::new());
    });
}

#[test]
fn a_non_single_step_increment_declines_the_wide_probe() {
    with_ir(&byte_walk_source(NEUTRAL_MIDDLE, "2_u64"), |program| {
        assert_eq!(probe_needle_counts(program), Vec::<usize>::new());
    });
}

#[test]
fn a_needle_declared_inside_the_loop_declines_the_wide_probe() {
    let middle = "    let inner_mark = 88_u8;\n    let lead = byte == inner_mark;\n    if lead {\n      set seen = seen +wrap 2_u64;\n    }\n";
    with_ir(&byte_walk_source(middle, "1_u64"), |program| {
        assert_eq!(probe_needle_counts(program), Vec::<usize>::new());
    });
}

/// A field read through a reference loads that field alone, never the whole
/// referent: a copy of a large referent made to project one field stays a
/// copy of every byte in the optimized program, as firn's client did inside
/// its atomic statements.
#[test]
fn a_field_read_through_a_reference_loads_the_field_alone() {
    let source = format!(
        r#"struct Wide {{
  first: u64;
  second: u64;
  third: u64;
  fourth: u64;
}}

struct Outer {{
  stamp: u64;
  wide: Wide;
}}

fn third_of(outer: &Outer) -> result: u64 reads(outer) {{
  return outer^.wide.third;
}}

{PLAIN_ENTRY}"#
    );
    with_ir(source.as_bytes(), |program| {
        let function = function(program, "third_of");
        let mut field_loads = 0;
        for block in function.blocks() {
            for instruction in block.instructions() {
                let IrInstruction::Define { operation, .. } = instruction else {
                    continue;
                };
                match operation {
                    IrOperation::Load {
                        referent: IrAddressed::Nominal(_),
                        ..
                    } => panic!("a field read loaded a whole aggregate: {operation:?}"),
                    IrOperation::ProjectStruct { .. } => {
                        panic!("a field read projected a loaded aggregate: {operation:?}")
                    }
                    IrOperation::Load { .. } => field_loads += 1,
                    _ => {}
                }
            }
        }
        assert_eq!(field_loads, 1, "one load, of the field itself");
    });
}

/// Source presentation is optional: removing either an atomic location or
/// its first-use location must preserve every lowered function and lock.
#[test]
fn missing_lock_ledger_locations_preserve_lowering() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure waits {
  let counter = shared_new::<u64>(value: 1_u64);
  atomic cell = &counter {
    set cell^ = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let mut expected = with_ir(source, |program| {
        let ledger = &function(program, "main").lock_ledger;
        assert_eq!(ledger.len(), 1, "one lazy target group");
        assert!(
            ledger[0]
                .to_string()
                .contains("targets(cell): u64  on every path; first use test.wf:"),
            "the witness reaches its lazy acquisition: {ledger:?}"
        );
        program.functions().to_vec()
    });
    for function in &mut expected {
        function.lock_ledger.clear();
    }
    for (missing_atomic, missing_first_use) in [(true, false), (false, true), (true, true)] {
        with_checked(source, |mut checked| {
            let (atomic, first_use) = checked
                .data
                .executable_functions()
                .filter(|function| function.name == "main")
                .flat_map(|function| function.body.as_deref().unwrap_or_default())
                .find_map(|statement| {
                    if let crate::semantic::CheckedStatement::Atomic {
                        node_path, body, ..
                    } = statement
                    {
                        Some((
                            node_path.clone(),
                            body[0].ledger_path().expect("the set has a site").clone(),
                        ))
                    } else {
                        None
                    }
                })
                .expect("the witness contains an atomic statement");
            let atomic_site = checked.data.lock_ledger_sources[&atomic].to_string();
            let first_use_site = checked.data.lock_ledger_sources[&first_use].to_string();
            if missing_atomic && missing_first_use {
                checked.data.lock_ledger_sources.clear();
            } else if missing_atomic {
                assert!(checked.data.lock_ledger_sources.remove(&atomic).is_some());
            } else {
                assert!(checked.data.lock_ledger_sources.remove(&first_use).is_some());
            }
            let mut lowered = lower_checked(checked, OverlapLowering::Off)
                .expect("missing report locations cannot prevent lowering");
            let atomic_site = if missing_atomic {
                "<unknown site>"
            } else {
                &atomic_site
            };
            let first_use_site = if missing_first_use {
                "<unknown site>"
            } else {
                &first_use_site
            };
            assert_eq!(
                function(&lowered, "main")
                    .lock_ledger
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>(),
                [format!(
                    "LOCK main  {atomic_site}  targets(cell): u64  on every path; first use {first_use_site}"
                )]
            );
            for function in &mut lowered.functions {
                function.lock_ledger.clear();
            }
            assert_eq!(lowered.functions(), expected.as_slice());
        });
    }
}

/// Payload writes preserve None; whole writes (including aliases and call
/// rows) must retain the inserting path. A row naming only a payload field of
/// the whole entry, passed on through a second helper, is a payload write:
/// firn's GET reaches its access stamp that way. The dynamic key prefix must not
/// erase the payload evidence, and unioning a whole write must not lose it.
#[test]
fn keyed_atomic_insertion_flags_follow_resolved_writes() {
    let source = br#"struct Counter {
  stamp: u64;
}

struct Stores {
  counters: ConcurrentHashMap<Counter>;
  wrappers: ConcurrentHashMap<Option<Counter>>;
}

const key: Array<u8, 1> =[97_u8];

fn replace(slot: &Option<Counter>) -> result: unit writes(slot) {
  set slot^ = None<Counter>();
  return unit;
}

fn payload(value: &Counter) -> result: unit writes(value.stamp) {
  set value^.stamp = 3_u64;
  return unit;
}

fn bump(slot: &Option<Counter>) -> result: unit reads(slot), writes(slot.Some.value.stamp) {
  match slot^ {
    Some(value: v) => {
      set v^.stamp = 1_u64;
    }
    None() => {
    }
  }
  return unit;
}

fn bump_through(slot: &Option<Counter>) -> result: unit reads(slot), writes(slot.Some.value.stamp) {
  bump(slot: slot);
  return unit;
}

fn present(slot: &Option<Counter>) -> result: Bool reads(slot) {
  match slot^ {
    Some(value: unused) => {
      return True();
    }
    None() => {
      return False();
    }
  }
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<Counter>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<Counter>>(value: move store_map);
  let k = &key[0_u64..1_u64];
  atomic t = &store {
    match t^[k] {
      Some(value: v) => {
        set v^.stamp = v^.stamp +wrap 1_u64;
      }
      None() => {
      }
    }
  }
  atomic t = &store {
    let value = Counter(stamp: 0_u64);
    set t^[k] = Some<Counter>(value: value);
  }
  atomic t = &store {
    set t^[k] = None<Counter>();
  }
  atomic t = &store {
    replace(slot: &t^[k]);
  }
  atomic t = &store {
    let ref_value = &t^[k];
    set ref_value^ = None<Counter>();
  }
  atomic t = &store {
    match t^[k] {
      Some(value: v) => {
        let stamp = v^.stamp;
      }
      None() => {
      }
    }
  }
  atomic t = &store {
    match t^[k] {
      Some(value: v) => {
        let ref_value = &v^.stamp;
        set ref_value^ = 2_u64;
      }
      None() => {
        let value = Counter(stamp: 0_u64);
        set t^[k] = Some<Counter>(value: value);
      }
    }
  }
  atomic t = &store {
    match t^[k] {
      Some(value: v) => {
        let ref_value = &v^.stamp;
        set ref_value^ = 2_u64;
      }
      None() => {
      }
    }
  }
  atomic t = &store {
    match t^[k] {
      Some(value: v) => {
        payload(value: v);
      }
      None() => {
      }
    }
  }
  atomic t = &store {
    bump_through(slot: &t^[k]);
  }
  return std::process::exit_status(code: 0_u8);
}

fn guarded(store: &Shared<ConcurrentHashMap<Counter>>, k: &[u8]) -> result: unit reads(store), reads(k) waits {
  atomic t = &store^ when present(slot: &t^[k]) {
    let ref_value = &t^[k];
  }
  return unit;
}

fn rebound(k: &[u8]) -> result: unit reads(k) waits {
  let counters = map_new::<Counter>(capacity: 1_u64);
  let wrappers = map_new::<Option<Counter>>(capacity: 1_u64);
  let stores = Stores(counters: move counters, wrappers: move wrappers);
  let both = shared_new::<Stores>(value: move stores);
  atomic s = &both {
    let slot = &s^.counters[k];
    let value = Counter(stamp: 1_u64);
    set slot^ = Some<Counter>(value: value);
    match s^.wrappers[k] {
      Some(value: v) => {
        set slot = &v^;
        set slot^ = None<Counter>();
      }
      None() => {
        return unit;
      }
    }
  }
  return unit;
}
"#;
    with_ir(source, |program| {
        let flags = |name: &str| {
            function(program, name)
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation: IrOperation::TableLockEntry { read, inserts, .. },
                        ..
                    } => Some((*read, *inserts)),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        // The statement that matches the entry and inserts one where there is
        // none selects it twice, and both selections may insert.
        assert_eq!(
            flags("main"),
            [
                (false, false),
                (false, true),
                (false, true),
                (false, true),
                (false, true),
                (true, false),
                (false, true),
                (false, true),
                (false, false),
                (false, false),
                (false, false),
            ]
        );
        // A wait on a key the map does not hold takes the entry's place in it.
        let guarded = flags("guarded");
        assert!(!guarded.is_empty() && guarded.iter().all(|flags| *flags == (false, true)), "{guarded:?}");
        // A map whose entry reference the body rebinds keeps the whole-entry
        // write made through it before; the other map's write stays in its
        // entry's payload.
        let locks = function(program, "rebound")
            .blocks()
            .iter()
            .enumerate()
            .flat_map(|(block, body)| {
                body.instructions().iter().zip(&body.sources).filter_map(move |(instruction, source)| match instruction {
                    IrInstruction::Define { operation: operation @ IrOperation::TableLockEntry { .. }, .. } => {
                        Some(format!("block {block} node {source:?} {operation:?}\n"))
                    }
                    IrInstruction::Define { result, operation: operation @ IrOperation::ProjectAddress { .. }, .. } => {
                        Some(format!("block {block} node {source:?} {result:?} {operation:?}\n"))
                    }
                    _ => None,
                })
            })
            .collect::<String>();
        assert_eq!(flags("rebound"), [(false, true), (false, false)], "{locks}");
    });
}

/// Whether each selection of a map's entry, or of a key set's entries, in
/// `function` is made to write, in order.
fn map_selections(function: &IrFunction) -> Vec<bool> {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .filter_map(|instruction| match instruction {
            IrInstruction::Define {
                operation: IrOperation::MapOwnEntry { .. } | IrOperation::MapOwnEntries { .. },
                ..
            } => Some(true),
            IrInstruction::Define {
                operation: IrOperation::TableHeldEntry { write, .. } | IrOperation::TableHeldEntries { write, .. },
                ..
            } => Some(*write),
            _ => None,
        })
        .collect()
}

/// [SHARE-2] in a function that may write a map, a selection formed as the
/// argument of a call that writes nothing through it makes no cell and notes
/// no key, for one entry and for a key set's, and so does one bound to a name
/// only calls that read use. One handed to a call that writes, or bound to a
/// name such a call uses, selects to write.
#[test]
fn a_selection_handed_to_a_reading_call_writes_nothing_of_the_map() {
    let source = br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn look(slot: &Option<u8>) -> found: u8 reads(slot) {
  match slot^ {
    Some(value: seen) => {
      return seen^;
    }
    None() => {
      return 0_u8;
    }
  }
}

fn put(slot: &Option<u8>) -> result: unit writes(slot) {
  set slot^ = Some<u8>(value: 1_u8);
  return unit;
}

fn count(entries: &Entries<u8>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn put_all(entries: &Entries<u8>) -> result: unit writes(entries) {
  for (i in 0_u64..entries^.len) {
    set entries^[i] = Some<u8>(value: 2_u8);
  }
  return unit;
}

fn one_entry(map: &ConcurrentHashMap<u8>) -> result: unit writes(map) {
  let key = &names[0_u64..1_u64];
  let first = look(slot: &map^[key]);
  put(slot: &map^[key]);
  let named = &map^[key];
  let second = look(slot: named);
  put(slot: named);
  return unit;
}

fn key_set(map: &ConcurrentHashMap<u8>, keys: &KeySet) -> result: unit reads(keys), writes(map) {
  let read = count(entries: &map^[keys^]);
  let named = &map^[keys^];
  let again = count(entries: named);
  put_all(entries: named);
  map_clear::<u8>(map: map);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 2_u64);
  atomic t = &store {
    one_entry(map: t);
    key_set(map: t, keys: &keys);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        let selections = |name| map_selections(function(program, name));
        assert_eq!(selections("one_entry"), [false, true, true]);
        assert_eq!(selections("key_set"), [false, true]);
    });
}

#[test]
fn table_reads_and_borrows_materialize_only_writable_roots() {
    let source = br#"const names: Array<u8, 2> =[97_u8, 98_u8];

fn read(store: &Shared<ConcurrentHashMap<u8>>, keys: &KeySet) -> result: unit reads(store), reads(keys) waits {
  doc "Reads entries by reference and value without materializing cells.";
  let first = &names[0_u64..1_u64];
  let second = &names[1_u64..2_u64];
  atomic t = &store^ {
    let a = &t^[first];
    let b = &t^[second];
    let through_first = a^;
    let through_second = b^;
    let copied = t^[first];
    let es = &t^[keys^];
    let unused = es^.len;
  }
  return unit;
}

fn write(map: &ConcurrentHashMap<u8>, key: &[u8]) -> result: unit reads(key), writes(map) {
  doc "A write of a whole entry through a map reference selects it to write.";
  set map^[key] = Some<u8>(value: 8_u8);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 2_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let keys = key_set_new(capacity: 2_u64);
  let first = &names[0_u64..1_u64];
  key_set_insert(keys: &keys, key: first);
  atomic t = &store {
    write(map: t, key: first);
  }
  read(store: &store, keys: &keys);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        assert_eq!(
            map_selections(function(program, "read")),
            [false, false, false, false],
            "readers of a whole map must never materialize cells"
        );
        assert_eq!(map_selections(function(program, "write")), [true]);
    });
}

#[test]
fn map_borrows_follow_parameter_rows_and_rebinding() {
    let source = br#"const names: Array<u8, 1> =[97_u8];

fn reader(env: &ConcurrentHashMap<u8>, key: &[u8]) -> result: unit reads(env), reads(key) {
  let copied = env;
  let slot = &copied^[key];
  let value = slot^;
  return unit;
}

fn writer(env: &ConcurrentHashMap<u8>, key: &[u8]) -> result: unit reads(key), writes(env) {
  let copied = env;
  let slot = &copied^[key];
  set slot^ = Some<u8>(value: 7_u8);
  return unit;
}

fn other_writer(env: &ConcurrentHashMap<u8>, count: &u8, key: &[u8]) -> result: unit reads(env), reads(key), writes(count) {
  let slot = &env^[key];
  let value = slot^;
  set count^ = 1_u8;
  return unit;
}

fn rebound(table: &ConcurrentHashMap<u8>, replacement: &ConcurrentHashMap<u8>, key: &[u8]) -> result: unit reads(table), reads(key), writes(replacement) {
  let selected = table;
  let old = &selected^[key];
  let old_value = old^;
  set selected = replacement;
  let slot = &selected^[key];
  set slot^ = Some<u8>(value: 4_u8);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let store_map = map_new::<u8>(capacity: 1_u64);
  let store = shared_new::<ConcurrentHashMap<u8>>(value: move store_map);
  let count = 0_u8;
  let key = &names[0_u64..1_u64];
  atomic t = &store {
    let slot = &t^[key];
    set slot^ = Some<u8>(value: 3_u8);
    reader(env: t, key: key);
    writer(env: t, key: key);
    other_writer(env: t, count: &count, key: key);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        for (name, expected) in [
            ("reader", vec![false]),
            ("writer", vec![true]),
            ("other_writer", vec![false]),
            ("rebound", vec![false, true]),
            ("main", vec![true]),
        ] {
            assert_eq!(
                map_selections(function(program, name)),
                expected,
                "{name}: materialization follows the selection root"
            );
        }
    });
    let source = String::from_utf8(source.to_vec()).unwrap();
    let readonly_write = source.replace("reads(key), writes(env)", "reads(env), reads(key)");
    assert_ne!(readonly_write, source);
    assert_eq!(
        crate::compile(
            &[SourceInput::new(
                "readonly-write.wf",
                readonly_write.as_bytes()
            )],
            crate::CompilerLimits::default()
        )
        .expect_err("a reads row cannot authorize a write through its borrowed entry")
        .rule_id(),
        Some("SET-1")
    );
}

/// [SHARE-1, SHARE-2] an atomic statement counts a handle of its own, one
/// `SharedRetain` and its release, only when its block may write or move a
/// place it read the handle from. A local, a value parameter, a field beside
/// a written sibling and a reference parameter whose row writes another field
/// keep the object live themselves; a move, an assignment, an assignment of
/// the enclosing value, an exchange, a callee's row, an alias, a write on a
/// path that returns from the block, a write through a written reference
/// parameter, a callee's write of an element not proved apart from the
/// handle's and a window operation that takes the handle's element back each
/// still count it. So does a consume of a sibling field, by a move, a `match`
/// or a destructuring `let`, which releases the handle's field with the rest
/// of the owner [WIN-3]. A handle to a linear state is never counted, even
/// when the block moves it away: it ends only in a `shared_close`, which no
/// block contains, so wherever it goes it still names the object [PROV-6].
#[test]
fn atomic_statements_count_a_handle_only_when_the_block_may_lose_it() {
    let source = br#"nodrop struct Pen {
  strokes: u64;
}

struct Holder {
  count: u64;
  cell: Shared<u64>;
}

struct Pair {
  cell: Shared<u64>;
  other: Shared<u64>;
}

struct Spare {
  cell: Shared<u64>;
  spare: Option<Shared<u64>>;
}

struct Inner {
  first: Shared<u64>;
  count: u64;
}

struct Nested {
  cell: Shared<u64>;
  inner: Inner;
}

fn replace_handle(cell: &Shared<u64>) -> result: unit writes(cell) {
  let fresh = shared_new::<u64>(value: 2_u64);
  set cell^ = move fresh;
  return unit;
}

fn local_handle() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let seen = 0_u64;
  atomic state = &cell {
    set state^ = state^ +wrap 1_u64;
    set seen = state^;
  }
  return seen;
}

fn value_parameter(cell: Shared<u64>) -> result: u64 pure waits {
  let seen = 0_u64;
  atomic state = &cell {
    set seen = state^;
  }
  return seen;
}

fn sibling_field() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let holder = Holder(count: 0_u64, cell: move cell);
  let seen = 0_u64;
  atomic state = &holder.cell {
    set holder.count = state^;
    set seen = holder.count;
  }
  return seen;
}

fn writable_reference(holder: &Holder) -> result: u64 reads(holder.cell), writes(holder.count) waits {
  let seen = 0_u64;
  atomic state = &holder^.cell {
    set holder^.count = state^;
    set seen = state^;
  }
  return seen;
}

fn read_only_reference(cell: &Shared<u64>) -> result: u64 reads(cell) waits {
  let seen = 0_u64;
  atomic state = &cell^ {
    set seen = state^;
  }
  return seen;
}

fn moved_in_block() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let seen = 0_u64;
  atomic state = &cell {
    let gone = move cell;
    set seen = state^;
  }
  return seen;
}

fn assigned_in_block() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let seen = 0_u64;
  atomic state = &cell {
    let fresh = shared_new::<u64>(value: 2_u64);
    set cell = move fresh;
    set seen = state^;
  }
  return seen;
}

fn enclosing_assigned() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let holder = Holder(count: 0_u64, cell: move cell);
  let seen = 0_u64;
  atomic state = &holder.cell {
    let fresh = shared_new::<u64>(value: 2_u64);
    let replacement = Holder(count: 0_u64, cell: move fresh);
    set holder = move replacement;
    set seen = state^;
  }
  return seen;
}

fn swapped_in_block() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let other = shared_new::<u64>(value: 2_u64);
  let seen = 0_u64;
  atomic state = &cell {
    swap(first: &cell, second: &other);
    set seen = state^;
  }
  return seen;
}

fn replaced_by_callee() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let seen = 0_u64;
  atomic state = &cell {
    replace_handle(cell: &cell);
    set seen = state^;
  }
  return seen;
}

fn replaced_through_alias() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let seen = 0_u64;
  atomic state = &cell {
    let other = &cell;
    let fresh = shared_new::<u64>(value: 2_u64);
    set other^ = move fresh;
    set seen = state^;
  }
  return seen;
}

fn replaced_before_return(flag: Bool) -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  atomic state = &cell {
    if flag {
      let fresh = shared_new::<u64>(value: 2_u64);
      set cell = move fresh;
      return state^;
    }
    set state^ = 3_u64;
  }
  return 0_u64;
}

fn replaced_through_parameter(cell: &Shared<u64>) -> result: u64 writes(cell) waits {
  let seen = 0_u64;
  atomic state = &cell^ {
    let fresh = shared_new::<u64>(value: 9_u64);
    set cell^ = move fresh;
    set seen = state^;
  }
  return seen;
}

fn sibling_moved() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let other = shared_new::<u64>(value: 2_u64);
  let pair = Pair(cell: move cell, other: move other);
  let seen = 0_u64;
  atomic state = &pair.cell {
    let gone = move pair.other;
    set seen = state^;
  }
  return seen;
}

fn sibling_matched() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let other = shared_new::<u64>(value: 2_u64);
  let spare = Some<Shared<u64>>(value: move other);
  let slot = Spare(cell: move cell, spare: move spare);
  let seen = 0_u64;
  atomic state = &slot.cell {
    match move slot.spare {
      Some(value: taken) => {
        set seen = state^;
      }
      None() => {
        set seen = state^;
      }
    }
  }
  return seen;
}

fn sibling_destructured() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let first = shared_new::<u64>(value: 2_u64);
  let inner = Inner(first: move first, count: 3_u64);
  let nested = Nested(cell: move cell, inner: move inner);
  let seen = 0_u64;
  atomic state = &nested.cell {
    let Inner(first: taken, count: number) = move nested.inner;
    set seen = state^;
  }
  return seen;
}

fn element_replaced(shards: &[Shared<u64>], from: u64, into: u64) -> result: u64 writes(shards) waits contract {
  requires from < shards^.len;
  requires into < shards^.len;
} {
  let seen = 0_u64;
  atomic state = &shards^[from] {
    replace_handle(cell: &shards^[into]);
    set seen = state^;
  }
  return seen;
}

fn element_taken_back() -> result: u64 pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let slots = slots_new::<Shared<u64>, 4>();
  place_back(window: &slots, value: move cell);
  let seen = 0_u64;
  atomic state = &slots[0_u64] {
    let taken = take_back(window: &slots);
    set seen = state^;
  }
  return seen;
}

fn linear_moved_in_block() -> result: u64 pure waits {
  let pen = Pen(strokes: 1_u64);
  let desk = shared_new::<Pen>(value: move pen);
  let out = slots_new::<Shared<Pen>, 1>();
  let seen = 0_u64;
  atomic state = &desk {
    set seen = state^.strokes;
    place_back(window: &out, value: move desk);
  }
  let moved = take_back(window: &out);
  free_empty(window: move out);
  match shared_close::<Pen>(shared: move moved) {
    Some(value: returned) => {
      let Pen(strokes: last) = move returned;
      set seen = seen +wrap last;
    }
    None() => {
    }
  }
  return seen;
}

fn main() -> status: std::process::ExitStatus pure waits {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir(source, |program| {
        for (name, expected) in [
            ("local_handle", 0),
            ("value_parameter", 0),
            ("sibling_field", 0),
            ("writable_reference", 0),
            ("read_only_reference", 0),
            ("moved_in_block", 1),
            ("assigned_in_block", 1),
            ("enclosing_assigned", 1),
            ("swapped_in_block", 1),
            ("replaced_by_callee", 1),
            ("replaced_through_alias", 1),
            ("replaced_before_return", 1),
            ("replaced_through_parameter", 1),
            ("sibling_moved", 1),
            ("sibling_matched", 1),
            ("sibling_destructured", 1),
            ("element_replaced", 1),
            ("element_taken_back", 1),
            ("linear_moved_in_block", 0),
        ] {
            let mut retains = 0;
            for block in function(program, name).blocks() {
                for instruction in block.instructions() {
                    if let IrInstruction::Define {
                        operation: IrOperation::SharedRetain { .. },
                        ..
                    } = instruction
                    {
                        retains += 1;
                    }
                }
            }
            assert_eq!(retains, expected, "{name}: counted handles");
        }
    });
}

/// [REF-1, SHARE-2] A reference a join left with two targets may name either,
/// so a write through it, or of either target of a handle place it names,
/// counts the handle when only the second arm meets it. The neighbours write
/// a field no arm names beside the handle and count nothing.
#[test]
fn atomic_statements_count_a_handle_a_later_arm_may_lose() {
    let function_text = |name: &str, first: &str, later: &str, target: &str, written: &str| {
        format!(
            r#"fn {name}(flag: Bool) -> result: u64 pure waits {{
  let a = shared_new::<u64>(value: 1_u64);
  let b = shared_new::<u64>(value: 2_u64);
  let c = shared_new::<u64>(value: 3_u64);
  let trio = Trio(first: move a, second: move b, third: move c);
  let seen = 0_u64;
  let chosen = &trio.{first};
  if flag {{
    set chosen = &trio.{later};
  }}
  atomic state = &{target} {{
    let fresh = shared_new::<u64>(value: 4_u64);
    set {written} = move fresh;
    set seen = state^;
  }}
  return seen;
}}

"#
        )
    };
    let cases = [
        ("written_through_a_later_arm", ("first", "third", "trio.third", "chosen^"), 1),
        ("written_beside_both_arms", ("first", "second", "trio.third", "chosen^"), 0),
        ("read_from_a_later_arm", ("first", "third", "chosen^", "trio.third"), 1),
        ("read_beside_the_written_field", ("first", "second", "chosen^", "trio.third"), 0),
    ];
    let mut source = String::from(
        "struct Trio {\n  first: Shared<u64>;\n  second: Shared<u64>;\n  third: Shared<u64>;\n}\n\n",
    );
    for (name, (first, later, target, written), _) in cases {
        source.push_str(&function_text(name, first, later, target, written));
    }
    source.push_str("fn main() -> status: std::process::ExitStatus pure waits {\n  return std::process::exit_status(code: 0_u8);\n}\n");
    with_ir(source.as_bytes(), |program| {
        for (name, _, expected) in cases {
            let retains = function(program, name)
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter(|instruction| {
                    matches!(
                        instruction,
                        IrInstruction::Define {
                            operation: IrOperation::SharedRetain { .. },
                            ..
                        }
                    )
                })
                .count();
            assert_eq!(retains, expected, "{name}: counted handles");
        }
    });
}

#[test]
fn paged_runs_keep_the_directory_origin_and_pages_lower_as_slices() {
    let source = br#"fn fill(part: &Run<u64>) -> result: unit writes(part) {
  let count = part^.len;
  for (i in 0_u64..count) {
    set part^[i] = i;
  }
  return unit;
}

fn page_count(page: &[u64]) -> result: u64 reads(page) {
  return page^.len;
}

fn form(p: &Paged<u64>) -> result: u64 writes(p) {
  let count = p^.len;
  fill(part: &p^[0_u64..count]);
  if p^.pages.len > 0_u64 {
    return page_count(page: &p^.pages[0_u64]);
  }
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let p = box_paged_new::<u64>(capacity: 1_u64);
  place_back(window: &p.inner, value: 0_u64);
  let n = form(p: &p.inner);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_ir_mode(source, OverlapLowering::On, |program| {
        let fill = function(program, "fill");
        assert!(matches!(fill.parameters()[0].1, IrType::Run { .. }));
        assert!(matches!(
            function(program, "page_count").parameters()[0].1,
            IrType::Range { .. }
        ));
        let form = function(program, "form");
        let instructions = form
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
            .collect::<Vec<_>>();
        assert!(instructions.iter().any(|instruction| matches!(
            instruction,
            IrInstruction::Define {
                ty: IrType::Run { .. },
                operation: IrOperation::SliceFromRun { .. },
                ..
            }
        )));
        assert!(instructions.iter().any(|instruction| matches!(
            instruction,
            IrInstruction::Define {
                ty: IrType::Range { .. },
                operation: IrOperation::PagedPage { .. },
                ..
            }
        )));
        assert!(
            fill.blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .any(|instruction| matches!(
                    instruction,
                    IrInstruction::Define {
                        operation: IrOperation::LoopSplit { .. },
                        ..
                    }
                ))
        );
        crate::emit_llvm(program).expect("run capture and its split thunk must emit");
    });
}

#[test]
fn run_borrows_below_range_elements_keep_the_outer_projection() {
    // One program per helper, so a failure names the borrow it concerns.
    let helpers = [
        (
            "segments",
            r#"fn segments(rows: &[Box<Segments<u64>>], i: u64) -> result: u64 reads(rows) contract {
  requires i < rows^.len;
} {
  doc "A segment count and borrow below a range element use the segment block address.";
  if rows^[i].inner.len > 0_u64 {
    let part = &rows^[i].inner[0_u64];
    return part^.len;
  }
  return 0_u64;
}
"#,
        ),
        (
            "pages",
            r#"fn pages(rows: &[Box<Paged<u64>>], i: u64) -> result: u64 reads(rows) contract {
  requires i < rows^.len;
} {
  doc "A page borrow below a range element retains the outer projection.";
  if rows^[i].inner.pages.len > 0_u64 {
    let page = &rows^[i].inner.pages[0_u64];
    return page^.len;
  }
  return 0_u64;
}
"#,
        ),
        (
            "run_pages",
            r#"fn run_pages(rows: &Run<Box<Paged<u64>>>, i: u64) -> result: u64 reads(rows) contract {
  requires i < rows^.len;
} {
  doc "A page borrow below a range element retains the outer projection.";
  if rows^[i].inner.pages.len > 0_u64 {
    let page = &rows^[i].inner.pages[0_u64];
    return page^.len;
  }
  return 0_u64;
}
"#,
        ),
    ];
    for (name, helper) in helpers {
        let source = format!(
            "{helper}\nfn main() -> status: std::process::ExitStatus pure {{\n  doc \"Keep the helper available for lowering.\";\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        with_ir(source.as_bytes(), |program| {
            let operations = function(program, name)
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define { operation, .. } => Some(operation),
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert!(
                operations.iter().any(|operation| matches!(
                    operation,
                    IrOperation::SliceAddress { .. }
                ) || matches!(
                    operation,
                    IrOperation::RunIndex { .. }
                )),
                "{name}: address the enclosing range element: {operations:?}"
            );
            assert!(
                operations.iter().any(|operation| if name == "segments" {
                    matches!(operation, IrOperation::SegmentSlice { .. })
                } else {
                    matches!(operation, IrOperation::PagedPage { .. })
                }),
                "{name}: borrow the selected run"
            );
            if let Err(failure) = crate::emit_llvm(program) {
                panic!(
                    "{name}: nested range-element projection must emit: {failure:?}: {operations:?}"
                );
            }
        });
    }
}

#[test]
fn indexed_field_families_share_the_root_length_and_keep_distinct_projections() {
    let source = include_bytes!("../../../tests/conformance/cases/par2-pos-indexed-fields-test-undecided.wf");
    with_ir_mode(source, OverlapLowering::On, |program| {
        for name in ["reduce", "different_maps"] {
            let function = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("reduce");
            let families = function
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation: IrOperation::LoopSplit { indexed, .. },
                        ..
                    } if !indexed.is_empty() => Some(indexed),
                    _ => None,
                })
                .expect("the record field reduction splits");
            assert_eq!(families.len(), 2);
            assert!(families.iter().all(|family| family.root.is_none()));
            assert_eq!(families[0].count, families[1].count);
            assert_ne!(families[0].capture, families[1].capture);
            assert_ne!(families[0].private, families[1].private);
            assert_eq!(
                families[0].projection.root_element,
                families[1].projection.root_element
            );
            assert_eq!(families[0].projection.fields, vec![1]);
            assert_eq!(families[1].projection.fields, vec![2]);
            assert_eq!(
                families[0].private_type(),
                IrType::Integer {
                    width: 64,
                    signed: false
                }
            );
            assert_eq!(families[1].private_type(), IrType::Bool);
        }
    });
}
#[test]
fn indexed_helper_calls_share_root_blocks_remap_arguments_and_fill_mark_sentinels() {
    use crate::ir::{IrConstant, IrIndexedFamilyKind};

    let source = include_bytes!("../../../tests/programs/parallel/indexed_calls.wf");
    with_ir_mode(source, OverlapLowering::On, |program| {
        for (name, count, helper) in [
            ("call_histogram", 1, "mark"),
            ("slots_histogram", 1, "mark_slots"),
            ("call_marks", 3, "mark_even"),
            ("shared_call_fields", 3, "mark_fields"),
            ("nested_helper_fields", 3, "mark_fields"),
        ] {
            let parent = program
                .functions()
                .iter()
                .find(|function| function.name() == name)
                .expect("source function");
            let (chunk, captures, families) = parent
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .find_map(|instruction| match instruction {
                    IrInstruction::Define {
                        operation:
                            IrOperation::LoopSplit {
                                chunk,
                                captures,
                                indexed,
                                ..
                            },
                        ..
                    } if !indexed.is_empty() => Some((*chunk, captures, indexed)),
                    _ => None,
                })
                .expect("call-form loop must split");
            assert_eq!(families.len(), count, "{name}");
            assert!(
                families.iter().all(|family| family.root.is_some()),
                "{name}"
            );
            let chunk = &program.functions()[chunk as usize];
            let definitions = chunk
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define {
                        result, operation, ..
                    } => Some((*result, operation)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let parameter = chunk.parameters()[3 + families[0].capture].0;
            let block = definitions.iter().find_map(|(result, operation)| {
                matches!(operation, IrOperation::IndexedBlock { blocks } if *blocks == parameter).then_some(*result)
            }).expect("leaf borrows its root-shaped block");
            assert!(parent.blocks().iter().flat_map(|block| block.instructions()).any(|instruction| {
                matches!(instruction, IrInstruction::Define { result, operation: IrOperation::IndexedBlocks { .. }, .. } if *result == captures[families[0].capture])
            }), "{name}: the original root supplies the sequential directory");

            if name == "nested_helper_fields" {
                let (inner_captures, inner_families) = definitions
                    .iter()
                    .find_map(|(_, operation)| match operation {
                        IrOperation::LoopSplit {
                            captures, indexed, ..
                        } if !indexed.is_empty() => Some((captures, indexed)),
                        _ => None,
                    })
                    .expect("nested indexed split");
                assert_eq!(
                    inner_captures[inner_families[0].capture], parameter,
                    "inner join targets the enclosing leaf block"
                );
                assert_eq!(
                    inner_families.len(),
                    2,
                    "inner join must not touch the outer direct third family"
                );
            } else {
                let argument = definitions
                    .iter()
                    .find_map(|(_, operation)| match operation {
                        IrOperation::Call {
                            function,
                            arguments,
                        } if program.functions()[*function as usize].name() == helper => {
                            Some(arguments[0])
                        }
                        _ => None,
                    })
                    .expect("ordinary helper call in the leaf");
                assert!(definitions.iter().any(|(result, operation)| {
                    matches!(operation, IrOperation::IndexedReference { roots, .. } if *result == argument && roots.len() == 1 && roots[0].block == block && matches!(roots[0].path.as_slice(), [crate::IrPlaceStep::BoxReferent { .. }]))
                }), "{name}: helper argument must reference the leaf's block");
            }

            if matches!(name, "call_histogram" | "slots_histogram") {
                assert!(matches!(
                    families[0].kind,
                    IrIndexedFamilyKind::Reduce {
                        op: Ok(IrIntegerOperation::BitOr),
                        identity: IrConstant::Integer { bits: 0, .. }
                    }
                ));
                if name == "call_histogram" {
                    assert!(
                        definitions.iter().any(|(_, operation)| matches!(
                            operation,
                            IrOperation::IndexedAddress { .. }
                        )),
                        "mixed direct and call updates use one family"
                    );
                }
            }
            if name == "call_marks" {
                for (constant, sentinel) in [
                    (
                        IrConstant::Integer {
                            ty: IrType::Integer {
                                width: 64,
                                signed: false,
                            },
                            bits: 42,
                        },
                        IrConstant::Integer {
                            ty: IrType::Integer {
                                width: 64,
                                signed: false,
                            },
                            bits: 43,
                        },
                    ),
                    (
                        IrConstant::Integer {
                            ty: IrType::Integer {
                                width: 64,
                                signed: false,
                            },
                            bits: 43,
                        },
                        IrConstant::Integer {
                            ty: IrType::Integer {
                                width: 64,
                                signed: false,
                            },
                            bits: 42,
                        },
                    ),
                    (IrConstant::Bool(false), IrConstant::Bool(true)),
                ] {
                    let family = families
                        .iter()
                        .find(|family| family.kind == IrIndexedFamilyKind::Mark { constant })
                        .expect("mark constant");
                    assert_eq!(family.private_identity(), sentinel);
                    assert_eq!(family.private_type(), family.projection.value_type);
                }
            }
            if matches!(name, "shared_call_fields" | "nested_helper_fields") {
                assert!(
                    families
                        .iter()
                        .all(|family| family.capture == families[0].capture
                            && family.private == families[0].private
                            && family.count == families[0].count),
                    "one representation and count for all families of a root"
                );
                let mut fields = families
                    .iter()
                    .map(|family| family.projection.fields.clone())
                    .collect::<Vec<_>>();
                fields.sort();
                assert_eq!(fields, [vec![1], vec![2], vec![3]]);
                assert!(definitions.iter().any(|(_, operation)| {
                    matches!(operation, IrOperation::SliceFromBuffer { buffer } if *buffer == block)
                }), "direct updates project from the same root passed to the helper");
                for (_, operation) in &definitions {
                    if let IrOperation::IndexedAddress { private, .. } = operation {
                        assert!(
                            definitions.iter().any(|(value, operation)| {
                                value == private
                                    && matches!(
                                        operation,
                                        IrOperation::Constant(IrConstant::Bool(false))
                                    )
                            }),
                            "root-shaped updates retain the root stride and field offset"
                        );
                    }
                }
            }
        }
    });
}

/// Direct and borrowed runs must feed the same slice-address lowering, for
/// reads and writes alike. Contract proofs erase before either body is lowered.
#[test]
fn direct_run_places_emit_the_borrowed_element_address() {
    for (storage, selector, outer_bound, selection) in [
        ("Segments<u64>", "values^[item]", "values^.len", "segment"),
        (
            "Paged<u64>",
            "values^.pages[item]",
            "values^.pages.len",
            "page",
        ),
    ] {
        let source = format!(
            r#"fn direct_access(values: &{storage}, item: u64, slot: u64) -> result: u64 writes(values) contract {{
  requires item < {outer_bound};
  requires slot < {selector}.len;
}} {{
  doc "Read and replace an element through a direct run place.";
  let previous = {selector}[slot];
  set {selector}[slot] = previous;
  return previous;
}}

fn borrowed_access(values: &{storage}, item: u64, slot: u64) -> result: u64 writes(values) contract {{
  requires item < {outer_bound};
}} {{
  doc "Read and replace the same element through its bound range reference.";
  let part = &{selector};
  if slot >= part^.len {{
    return 0_u64;
  }}
  let previous = part^[slot];
  set part^[slot] = previous;
  return previous;
}}

fn main() -> status: std::process::ExitStatus pure {{
  doc "Keep both helper bodies available for address inspection.";
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        with_ir(source.as_bytes(), |program| {
            let addresses = |name| {
                let helper = function(program, name);
                let definitions = helper
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .filter_map(|instruction| match instruction {
                        IrInstruction::Define {
                            result, operation, ..
                        } => Some((*result, operation)),
                        _ => None,
                    })
                    .collect::<std::collections::HashMap<_, _>>();
                // The borrowed form's early-return guard carries `part` and
                // the source parameters into a join through block arguments.
                // These are SSA copies, not Define instructions. Follow them
                // for both the slice producer and its address inputs.
                let mut forwarded = std::collections::HashMap::new();
                for block in helper.blocks() {
                    if let IrTerminator::Jump {
                        target, arguments, ..
                    } = block.terminator()
                    {
                        let parameters = helper.blocks()[target.index()].parameters();
                        assert_eq!(parameters.len(), arguments.len());
                        for ((parameter, _), argument) in parameters.iter().zip(arguments) {
                            if let Some(previous) = forwarded.insert(*parameter, *argument) {
                                assert_eq!(
                                    previous, *argument,
                                    "{name}: incoming arguments must agree"
                                );
                            }
                        }
                    }
                }
                let original = |mut value| {
                    let mut seen = std::collections::HashSet::new();
                    while let Some(argument) = forwarded.get(&value) {
                        assert!(seen.insert(value), "{name}: cyclic block arguments");
                        value = *argument;
                    }
                    value
                };
                let mut result = Vec::new();
                for instruction in helper
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                {
                    let (slice, offset, write) = match instruction {
                        IrInstruction::Define {
                            operation: IrOperation::SliceIndex { slice, offset, .. },
                            ..
                        } => (slice, offset, false),
                        IrInstruction::StoreSlice { slice, index, .. } => (slice, index, true),
                        _ => continue,
                    };
                    let (owner, selected) = match definitions
                        .get(&original(*slice))
                        .expect("slice producer after resolving block arguments")
                    {
                        IrOperation::SegmentSlice { segments, index } if selection == "segment" => {
                            (*segments, *index)
                        }
                        IrOperation::PagedPage { paged, index } if selection == "page" => {
                            (*paged, *index)
                        }
                        other => panic!("unexpected {selection} slice producer: {other:?}"),
                    };
                    // All three inputs are the unchanged helper parameters:
                    // owner, selected run and offset within that run.
                    let parameter = |value| {
                        helper
                            .parameters()
                            .iter()
                            .position(|(input, _)| *input == original(value))
                            .expect("unchanged source parameter")
                    };
                    result.push((
                        parameter(owner),
                        parameter(selected),
                        parameter(*offset),
                        write,
                    ));
                }
                result
            };
            let direct = addresses("direct_access");
            let borrowed = addresses("borrowed_access");
            assert_eq!(
                direct.len(),
                2,
                "read and write element addresses: {direct:?}"
            );
            assert_eq!(
                direct,
                vec![(0, 1, 2, false), (0, 1, 2, true)],
                "{selection}: exactly one read and one write at values[item][slot]"
            );
            assert_eq!(
                direct, borrowed,
                "{selection}: direct and borrowed element address inputs"
            );
        });
    }
}
