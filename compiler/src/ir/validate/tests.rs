//! One mutation of a valid analysis-phase function per invariant: each breaks
//! exactly that invariant and is reported as it.

use super::{IrInvariant, validate_function, validate_rewritten, validate_unnamed_parameters};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::model::{BindingId, CheckedType, IntegerType};
use crate::{
    IrAnalysisInstruction, IrAnalysisTables, IrBlock, IrBlockId, IrCheckedType, IrConstant,
    IrEnumType, IrFunction, IrInstruction, IrMatchTarget, IrNewContent, IrNodeId, IrOperation,
    IrOrigin, IrParameterOf, IrParameterRole, IrPhase, IrPlace, IrPlaceId, IrRegion, IrRegionId,
    IrRegionKind, IrRoot, IrRootId, IrRootKey, IrTerminator, IrType, IrValueId,
};

const BOOL: IrType = IrType::Checked(IrCheckedType(0));
const U64: IrType = IrType::Checked(IrCheckedType(1));

fn origin() -> IrOrigin {
    IrOrigin {
        node: IrNodeId(0),
        statement: IrRegionId(0),
    }
}

fn block(instructions: Vec<IrInstruction>, terminator: IrTerminator) -> IrBlock {
    IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        origins: vec![origin(); instructions.len()],
        instructions,
        terminator,
        parameter_roles: Vec::new(),
    }
}

fn analysis(instruction: IrAnalysisInstruction) -> IrInstruction {
    IrInstruction::Analysis(instruction)
}

fn one(result: u32) -> IrInstruction {
    IrInstruction::Define {
        result: IrValueId(result),
        ty: U64,
        operation: IrOperation::Constant(IrConstant::Integer { ty: U64, bits: 1 }),
    }
}

fn write(value: u32, content: u32) -> IrInstruction {
    analysis(IrAnalysisInstruction::Write {
        place: IrPlaceId(0),
        value: IrValueId(value),
        in_place: false,
        new_contents: vec![IrNewContent {
            root: IrRootId(0),
            content: IrValueId(content),
        }],
        declares: false,
        displaces_live_value: false,
        releases_displaced_storage: false,
        atomic_read_out: false,
        written_places: crate::semantic::CheckedPlaces::default(),
    })
}

fn jump(argument: u32) -> IrTerminator {
    IrTerminator::Jump {
        target: IrBlockId(3),
        arguments: vec![IrValueId(argument)],
        drops: Vec::new(),
    }
}

/// `x: u64` and `flag: Bool` enter; each arm of `if flag` writes `x` with an
/// equal constant; the join reads `x` and returns it.
fn valid() -> IrFunction {
    let entry = block(
        vec![
            analysis(IrAnalysisInstruction::EntryContent {
                result: IrValueId(0),
                root: IrRootId(0),
            }),
            analysis(IrAnalysisInstruction::EntryContent {
                result: IrValueId(1),
                root: IrRootId(1),
            }),
            analysis(IrAnalysisInstruction::Read {
                result: IrValueId(2),
                place: IrPlaceId(1),
                in_place: false,
            }),
        ],
        IrTerminator::Match {
            scrutinee: IrValueId(2),
            enum_type: IrEnumType::Bool,
            targets: vec![
                IrMatchTarget {
                    tag: 0,
                    block: IrBlockId(1),
                },
                IrMatchTarget {
                    tag: 1,
                    block: IrBlockId(2),
                },
            ],
        },
    );
    let mut join = block(
        vec![
            analysis(IrAnalysisInstruction::Read {
                result: IrValueId(8),
                place: IrPlaceId(0),
                in_place: false,
            }),
            analysis(IrAnalysisInstruction::Proof(crate::IrProof::Obligation {
                record: 0,
            })),
        ],
        IrTerminator::Return {
            value: IrValueId(8),
            drops: Vec::new(),
        },
    );
    join.parameters = vec![(IrValueId(7), U64)];
    join.parameter_roles = vec![IrParameterRole {
        region: IrRegionId(0),
        of: IrParameterOf::Content(IrRootId(0)),
    }];
    let root = |binding, ty| IrRoot {
        key: IrRootKey::Storage(CheckedPlaceRoot::Binding(BindingId(binding))),
        ty: IrCheckedType(ty),
        node: Some(IrNodeId(0)),
    };
    let place = |root| IrPlace {
        base: IrRootId(root),
        steps: Vec::new(),
        possible_roots: vec![IrRootId(root)],
    };
    IrFunction {
        name: "fixture".to_owned(),
        phase: IrPhase::Analysis,
        analysis: IrAnalysisTables {
            types: vec![CheckedType::Bool, CheckedType::Integer(IntegerType::U64)],
            roots: vec![root(0, 1), root(1, 0)],
            places: vec![place(0), place(1)],
            loops: Default::default(),
            returns: Default::default(),
            regions: vec![IrRegion {
                kind: IrRegionKind::Body,
                node: None,
                parent: None,
                entry: IrBlockId(0),
                blocks: 0..4,
            }],
            nodes: vec![crate::NodePath {
                components: vec![0],
            }],
        },
        parameters: Vec::new(),
        readonly_reference_parameters: Vec::new(),
        whole_read_reference_parameters: Vec::new(),
        whole_write_reference_parameters: Vec::new(),
        box_keeping_reference_parameters: Vec::new(),
        unnamed_reference_parameters: Vec::new(),
        source_signature: None,
        source_calls: Vec::new(),
        lock_ledger: Vec::new(),
        result: U64,
        values: vec![U64, BOOL, BOOL, U64, U64, U64, U64, U64, U64],
        blocks: vec![
            entry,
            block(vec![one(3), write(3, 4)], jump(4)),
            block(vec![one(5), write(5, 6)], jump(6)),
            join,
        ],
        counted_ranges: Vec::new(),
        overlaps: Vec::new(),
        sequential_calls: Vec::new(),
        synthesis: None,
        waits: false,
    }
}

fn violated(function: &IrFunction) -> Option<IrInvariant> {
    validate_function(function)
        .err()
        .map(|violation| violation.invariant)
}

#[test]
fn a_valid_analysis_function_passes() {
    assert_eq!(validate_function(&valid()), Ok(()));
}

/// [WAIT-3] An unreachable block is exempt from dominance, but its
/// delivery must still name a bound start.
#[test]
fn an_unreachable_await_with_an_invalid_start_is_refused() {
    let mut function = valid();
    let start = IrValueId(u32::MAX);
    function.values.push(U64);
    function.blocks.push(block(
        vec![analysis(IrAnalysisInstruction::ContextAwait {
            result: IrValueId(9),
            start,
            statement: IrNodeId(0),
        })],
        IrTerminator::Unreachable,
    ));
    let error = validate_function(&function).unwrap_err();
    assert_eq!(error.invariant, IrInvariant::Phase);
    assert_eq!(error.block, Some(4));
    assert_eq!(error.value, Some(start.0));
}

/// Two arms define equal constants and write them: the join parameter is
/// still required, because neither definition dominates the join.
#[test]
fn equal_values_in_sibling_arms_keep_their_join_parameter() {
    let function = valid();
    let constant = |block: usize| match &function.blocks[block].instructions[0] {
        IrInstruction::Define { operation, .. } => operation.clone(),
        other => panic!("fixture arm starts with its constant, got {other:?}"),
    };
    assert_eq!(constant(1), constant(2));
    assert_eq!(validate_function(&function), Ok(()));
}

#[test]
fn a_use_its_definition_does_not_dominate_is_refused() {
    let mut function = valid();
    // The first arm writes the constant the second arm defines.
    function.blocks[1].instructions[1] = write(5, 4);
    assert_eq!(
        violated(&function),
        Some(IrInvariant::SingleDominatingDefinition)
    );
}

#[test]
fn a_value_defined_twice_is_refused() {
    let mut function = valid();
    function.blocks[2].instructions[0] = one(3);
    assert_eq!(
        violated(&function),
        Some(IrInvariant::SingleDominatingDefinition)
    );
}

#[test]
fn a_content_read_by_a_runtime_instruction_is_refused() {
    let mut function = valid();
    // The entry content of `x` is written back as an ordinary value.
    function.blocks[1].instructions[1] = write(0, 4);
    assert_eq!(violated(&function), Some(IrInvariant::ContentOperand));
}

#[test]
fn a_write_missing_a_possible_root_is_refused() {
    let mut function = valid();
    function.analysis.places[0].possible_roots.push(IrRootId(1));
    assert_eq!(violated(&function), Some(IrInvariant::NewContents));
}

#[test]
fn an_instruction_without_an_origin_is_refused() {
    let mut function = valid();
    function.blocks[1].origins.pop();
    assert_eq!(violated(&function), Some(IrInvariant::Origins));
}

#[test]
fn a_parameter_without_a_role_is_refused() {
    let mut function = valid();
    function.blocks[3].parameter_roles.clear();
    assert_eq!(violated(&function), Some(IrInvariant::Origins));
}

#[test]
fn a_join_parameter_of_one_definition_is_refused() {
    let mut function = valid();
    // Neither arm's write reaches the join: both pass the entry content.
    function.blocks[1].terminator = jump(0);
    function.blocks[2].terminator = jump(0);
    assert_eq!(violated(&function), Some(IrInvariant::TrivialParameter));
}

#[test]
fn a_physical_type_in_an_analysis_function_is_refused() {
    let mut function = valid();
    function.values[3] = IrType::Integer {
        width: 64,
        signed: false,
    };
    assert_eq!(violated(&function), Some(IrInvariant::Phase));
}

/// The fixture with its one proof instruction erased, as attaching leaves it.
fn attached() -> IrFunction {
    let mut function = valid();
    function.phase = IrPhase::Attached;
    function.blocks[3].instructions.pop();
    function.blocks[3].origins.pop();
    function
}

/// The first arm's constant replaced by an operation of the run phase alone.
fn with_run_only_operation(mut function: IrFunction) -> IrFunction {
    function.blocks[1].instructions[0] = IrInstruction::Define {
        result: IrValueId(3),
        ty: U64,
        operation: IrOperation::SharedFree {
            object: IrValueId(0),
        },
    };
    function
}

/// The first arm writes the constant the second arm defines.
fn with_undominated_use(mut function: IrFunction) -> IrFunction {
    function.blocks[1].instructions[1] = write(5, 4);
    function
}

#[test]
fn an_attached_and_an_expanded_function_without_proof_pass() {
    assert_eq!(validate_function(&attached()), Ok(()));
    let mut expanded = attached();
    expanded.phase = IrPhase::Expanded;
    assert_eq!(validate_function(&expanded), Ok(()));
}

/// An outlined chunk takes its seed and endpoints as parameters; no other
/// symbolic function has parameters or a synthesis mark.
#[test]
fn only_an_expanded_chunk_takes_parameters() {
    let parameter = IrValueId(u32::try_from(attached().values.len()).expect("few values"));
    let with_parameter = |phase: IrPhase, synthesis: Option<crate::IrSynthesis>| {
        let mut function = attached();
        function.phase = phase;
        function.synthesis = synthesis;
        function.values.push(U64);
        function.parameters.push((parameter, U64));
        function
    };
    let chunk = Some(crate::IrSynthesis::Chunk);
    assert_eq!(
        validate_function(&with_parameter(IrPhase::Expanded, chunk)),
        Ok(())
    );
    for (phase, synthesis) in [
        (IrPhase::Expanded, None),
        (IrPhase::Attached, chunk),
        (IrPhase::Expanded, Some(crate::IrSynthesis::Splitter)),
    ] {
        assert_eq!(
            violated(&with_parameter(phase, synthesis)),
            Some(IrInvariant::Phase),
            "{phase:?} {synthesis:?}"
        );
    }
}

#[test]
fn a_proof_instruction_after_attaching_is_refused() {
    let mut function = valid();
    function.phase = IrPhase::Attached;
    assert_eq!(violated(&function), Some(IrInvariant::Phase));
    function.phase = IrPhase::Expanded;
    assert_eq!(violated(&function), Some(IrInvariant::Phase));
}

#[test]
fn a_run_only_operation_before_the_run_phase_is_refused() {
    assert_eq!(
        violated(&with_run_only_operation(valid())),
        Some(IrInvariant::Phase)
    );
    let attached_function = with_run_only_operation(attached());
    assert_eq!(violated(&attached_function), Some(IrInvariant::Phase));
    let mut expanded = with_run_only_operation(attached());
    expanded.phase = IrPhase::Expanded;
    assert_eq!(violated(&expanded), Some(IrInvariant::Phase));
}

#[test]
fn a_use_its_definition_does_not_dominate_is_refused_in_every_rewritten_phase() {
    assert_eq!(
        violated(&with_undominated_use(attached())),
        Some(IrInvariant::SingleDominatingDefinition)
    );
    let mut expanded = with_undominated_use(attached());
    expanded.phase = IrPhase::Expanded;
    assert_eq!(
        violated(&expanded),
        Some(IrInvariant::SingleDominatingDefinition)
    );
}

/// `x` enters as the function's parameter; each arm of a branch on it
/// defines a constant, and the join returns the first arm's.
fn run_function() -> IrFunction {
    let unsigned = IrType::Integer {
        width: 64,
        signed: false,
    };
    let constant = |result: u32| IrInstruction::Define {
        result: IrValueId(result),
        ty: unsigned,
        operation: IrOperation::Constant(IrConstant::Integer {
            ty: unsigned,
            bits: 1,
        }),
    };
    let run_block = |instructions, terminator| IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        instructions,
        terminator,
        origins: Vec::new(),
        parameter_roles: Vec::new(),
    };
    let to_join = |argument: u32| IrTerminator::Jump {
        target: IrBlockId(3),
        arguments: vec![IrValueId(argument)],
        drops: Vec::new(),
    };
    let mut join = run_block(
        Vec::new(),
        IrTerminator::Return {
            value: IrValueId(3),
            drops: Vec::new(),
        },
    );
    join.parameters = vec![(IrValueId(3), unsigned)];
    IrFunction {
        name: "run".to_owned(),
        phase: IrPhase::Run,
        analysis: IrAnalysisTables::default(),
        parameters: vec![(IrValueId(0), IrType::Bool)],
        readonly_reference_parameters: Vec::new(),
        whole_read_reference_parameters: Vec::new(),
        whole_write_reference_parameters: Vec::new(),
        box_keeping_reference_parameters: Vec::new(),
        unnamed_reference_parameters: Vec::new(),
        source_signature: None,
        source_calls: Vec::new(),
        lock_ledger: Vec::new(),
        result: unsigned,
        values: vec![IrType::Bool, unsigned, unsigned, unsigned],
        blocks: vec![
            run_block(
                Vec::new(),
                IrTerminator::Match {
                    scrutinee: IrValueId(0),
                    enum_type: IrEnumType::Bool,
                    targets: vec![
                        IrMatchTarget {
                            tag: 0,
                            block: IrBlockId(1),
                        },
                        IrMatchTarget {
                            tag: 1,
                            block: IrBlockId(2),
                        },
                    ],
                },
            ),
            run_block(vec![constant(1)], to_join(1)),
            run_block(vec![constant(2)], to_join(2)),
            join,
        ],
        counted_ranges: Vec::new(),
        overlaps: Vec::new(),
        sequential_calls: Vec::new(),
        synthesis: None,
        waits: false,
    }
}

#[test]
fn a_rewritten_run_function_is_checked_for_dominating_definitions() {
    let function = run_function();
    assert_eq!(validate_rewritten(&function), Ok(()));
    let mut undominated = function;
    // The join returns the first arm's constant, which does not dominate it.
    undominated.blocks[3].terminator = IrTerminator::Return {
        value: IrValueId(1),
        drops: Vec::new(),
    };
    assert_eq!(validate_function(&undominated), Ok(()));
    assert_eq!(
        validate_rewritten(&undominated).map_err(|violation| violation.invariant),
        Err(IrInvariant::SingleDominatingDefinition)
    );
}

/// A body that uses a reference parameter its declared effects leave out is
/// refused, whatever names the parameter, and one that does not is not.
#[test]
fn a_use_of_a_parameter_the_declared_effects_leave_out_is_refused() {
    let mut function = run_function();
    assert_eq!(validate_unnamed_parameters(&function), Ok(()));
    function.unnamed_reference_parameters = vec![IrValueId(0)];
    let found = validate_unnamed_parameters(&function).unwrap_err();
    assert_eq!(
        (found.invariant, found.block, found.value),
        (IrInvariant::UnnamedParameter, Some(0), Some(0))
    );
    function.blocks[0].terminator = to_first_arm();
    assert_eq!(validate_unnamed_parameters(&function), Ok(()));
    function.blocks[1].instructions.push(IrInstruction::Define {
        result: IrValueId(2),
        ty: IrType::Bool,
        operation: IrOperation::Call {
            function: 0,
            arguments: vec![IrValueId(0)],
        },
    });
    let found = validate_unnamed_parameters(&function).unwrap_err();
    assert_eq!((found.block, found.value), (Some(1), Some(0)));
}

/// A mark that a call enters its callee's sequential clone names the result of
/// a call: on any other value, the call it was meant for would split.
#[test]
fn a_mark_on_a_value_no_call_defines_is_refused() {
    let mut function = run_function();
    function.sequential_calls = vec![IrValueId(2)];
    let found = validate_rewritten(&function).unwrap_err();
    assert_eq!(
        (found.invariant, found.value),
        (IrInvariant::Phase, Some(2))
    );
    function.blocks[2].instructions = vec![IrInstruction::Define {
        result: IrValueId(2),
        ty: function.values[2],
        operation: IrOperation::Call {
            function: 0,
            arguments: Vec::new(),
        },
    }];
    assert_eq!(validate_rewritten(&function), Ok(()));
}

fn to_first_arm() -> IrTerminator {
    IrTerminator::Jump {
        target: IrBlockId(1),
        arguments: Vec::new(),
        drops: Vec::new(),
    }
}

#[test]
fn an_analysis_instruction_in_a_run_function_is_refused() {
    let mut function = valid();
    function.phase = IrPhase::Run;
    function.analysis = IrAnalysisTables::default();
    function.values = vec![IrType::Unit; function.values.len()];
    function.result = IrType::Unit;
    for block in &mut function.blocks {
        block.origins.clear();
        block.parameter_roles.clear();
        for (_, ty) in &mut block.parameters {
            *ty = IrType::Unit;
        }
    }
    assert_eq!(violated(&function), Some(IrInvariant::Phase));
}

/// A run-phase block's sources are none or one for each instruction, each
/// naming a node of the function's table, the one table the run phase keeps.
#[test]
fn run_phase_sources_are_one_for_each_instruction_and_name_a_kept_node() {
    let mut function = run_function();
    function.analysis.nodes = vec![crate::NodePath {
        components: vec![0],
    }];
    function.blocks[1].sources = vec![Some(IrNodeId(0))];
    function.blocks[2].sources = vec![None];
    assert_eq!(validate_rewritten(&function), Ok(()));
    assert_eq!(validate_function(&function), Ok(()));
    let invariant = |function: &IrFunction| {
        validate_rewritten(function).map_err(|violation| violation.invariant)
    };

    let mut misaligned = function.clone();
    misaligned.blocks[1].sources.push(None);
    assert_eq!(invariant(&misaligned), Err(IrInvariant::Origins));
    assert_eq!(
        validate_function(&misaligned).map_err(|violation| violation.invariant),
        Err(IrInvariant::Origins)
    );
    let mut unnamed = function.clone();
    unnamed.blocks[1].sources = vec![Some(IrNodeId(1))];
    assert_eq!(invariant(&unnamed), Err(IrInvariant::Origins));
    let mut regions = function;
    regions.analysis.regions = valid().analysis.regions;
    assert_eq!(invariant(&regions), Err(IrInvariant::Phase));

    let mut analysis = valid();
    analysis.blocks[0].sources = vec![None; analysis.blocks[0].instructions.len()];
    assert_eq!(violated(&analysis), Some(IrInvariant::Phase));
}
