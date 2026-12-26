use std::collections::{HashMap, HashSet};

use crate::target::TargetLayout;

mod atomic;
mod call_grain;
mod contexts;
mod lock_ledger;
mod map_fields;
mod parameters;
mod prelude;
pub(crate) use prelude::layout_ceiling;
mod probe;
mod runs;
mod split;
mod storage;
mod wake;
mod work;

use crate::CheckedProgram;
use crate::NodePath;
use crate::semantic::{
    CheckedEffectStep, CheckedExpression, CheckedMode, CheckedNominalKind, CheckedParameter,
    CheckedProgramData, CheckedProjectedDrop, CheckedShared, CheckedStatement, CheckedValue,
    FunctionPermissions,
};

use super::*;
use split::{Synthesis, SynthesisCell};
pub(super) use split::{
    accumulator_decline_detail, chunk_symbol, frame_decline_detail, frame_estimate, identity,
    keep_captures, operation, payload_family_decline_detail, split_detail, split_line, splitter,
    used_captures,
};
pub(super) use atomic::{Below, Root, block_bindings, expression_bindings, statement_bindings};
pub(super) use contexts::{await_site, context_wrapper, join_description, permission_site};
pub(super) use lock_ledger::AtomicLedger;
pub(super) use map_fields::field_maps;
pub(super) use probe::{Needle, recognize_byte_walk};
pub(super) use runs::lower_measure;
pub(super) use wake::{Condition, Operand, WakeScope, callback_captures, guard_condition};

#[cfg(test)]
pub fn lower_checked(
    checked: CheckedProgram,
    overlap: OverlapLowering,
) -> Result<IrProgram, LoweringFailure> {
    lower_checked_with_layout(checked, overlap, TargetLayout::host()?)
}

/// Select optional target-fitting loop shapes after semantic acceptance, using
/// the same target that will qualify and emit their transported signatures.
#[cfg(test)]
pub(crate) fn lower_checked_with_layout(
    checked: CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
) -> Result<IrProgram, LoweringFailure> {
    lower_checked_from(&checked, overlap, target, None)
}

/// Select optional target-fitting loop shapes after semantic acceptance, using
/// the same target that will qualify and emit their transported signatures,
/// emitting only the functions `roots` reach through their calls when roots
/// are given: a module program entry's build [MOD-9]. The rewrites from each
/// function's analysis phase give the program.
pub(crate) fn lower_checked_from(
    checked: &CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
    roots: Option<&[crate::semantic::FunctionId]>,
) -> Result<IrProgram, LoweringFailure> {
    super::rewrite::rewrite_checked(checked, overlap, target, roots)
}

/// The conditional call `statement` makes, when a body that is in an atomic
/// block or not, as `in_atomic` says, lowers it as a call of a guard
/// function under `overlap` and `permissions`: when the shared shape check
/// licenses evaluating its arguments before dispatch, and a permitted run or
/// eligible pair has it adjacent to another call. The permission table still
/// owns independence and waiting. Inside an atomic block the branch stays, so
/// the arm takes its units and binds their entries before evaluating the
/// call's arguments.
pub(super) fn guarded_call<'s>(
    statement: &'s CheckedStatement,
    overlap: OverlapLowering,
    in_atomic: bool,
    permissions: Option<&FunctionPermissions>,
) -> Option<crate::semantic::permission::ConditionalCall<'s>> {
    if overlap != OverlapLowering::On || in_atomic {
        return None;
    }
    let conditional = crate::semantic::permission::conditional_call(statement)?;
    let permissions = permissions?;
    let member =
        |site: &crate::semantic::permission::PermissionSite| site.call.as_ref() == Some(conditional.site);
    let adjacent_calls = |first: &crate::semantic::permission::PermissionSite,
                          second: &crate::semantic::permission::PermissionSite| {
        first.call.is_some() && second.call.is_some() && (member(first) || member(second))
    };
    let permitted = permissions.runs.iter().any(|run| {
        run.sites
            .windows(2)
            .any(|sites| adjacent_calls(&sites[0], &sites[1]))
    }) || permissions
        .pairs
        .iter()
        .any(|pair| pair.verdict.is_eligible() && adjacent_calls(&pair.first, &pair.second));
    permitted.then_some(conditional)
}

/// The guard function of a conditional call of physical function
/// `function`, synthesized among `parent`'s helpers: it takes the condition
/// and the call's arguments, of `types`, and makes the call when the
/// condition has the tag `tag`. Gives its ordinal.
pub(super) fn guard_function<'program>(
    context: LoweringContext<'program>,
    parent: &'program str,
    function: u32,
    types: &[IrType],
    tag: u32,
) -> Result<u32, LoweringFailure> {
    let result_type = *context
        .function_results
        .get(function as usize)
        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
    let mut guard = IrBuilder::new(context, IrType::Unit)?;
    let parameters = types
        .iter()
        .map(|ty| guard.new_parameter(*ty))
        .collect::<Result<Vec<_>, _>>()?;
    let condition = *parameters.first().ok_or(LoweringFailure::InvalidCheckedProgram)?;
    let (invoke, _) = guard.new_block(&[])?;
    let (done, _) = guard.new_block(&[])?;
    guard.terminate(IrTerminator::Match {
        scrutinee: condition,
        enum_type: IrEnumType::Bool,
        targets: vec![
            IrMatchTarget { tag, block: invoke },
            IrMatchTarget {
                tag: 1 - tag,
                block: done,
            },
        ],
    })?;
    guard.current = Some(invoke);
    guard.define(
        result_type,
        IrOperation::Call {
            function,
            arguments: parameters[1..].to_vec(),
        },
    )?;
    guard.terminate(IrTerminator::Jump {
        target: done,
        arguments: Vec::new(),
        drops: Vec::new(),
    })?;
    guard.current = Some(done);
    let unit = guard.define(IrType::Unit, IrOperation::Constant(IrConstant::Unit))?;
    guard.terminate(IrTerminator::Return {
        value: unit,
        drops: Vec::new(),
    })?;
    let (ordinal, name) = context.synthesis.borrow_mut().reserve(parent)?;
    // Unlike a split half, this helper is an ordinary call in both worlds.
    // Its call graph determines clones, call grain and recursive budgets.
    let guard = guard.finish(format!("_par_cond_{name}"), Vec::new(), None)?;
    context.synthesis.borrow_mut().file(ordinal, guard)?;
    Ok(ordinal)
}

/// What the rewrites of a checked program read beside each function's body:
/// its physical functions, their symbols and the program-wide tables.
pub(super) struct ProgramSetup<'program> {
    pub(super) data: &'program CheckedProgramData,
    pub(super) variants: &'program [specialize::PhysicalVariant],
    pub(super) symbols: &'program [String],
    permission: Option<&'program crate::semantic::permission::PermissionMetadata>,
    pub(super) overlap: OverlapLowering,
    context: LoweringContext<'program>,
}

impl<'program> ProgramSetup<'program> {
    /// The shared half of the builders of physical function `index`.
    pub(super) fn context(&self, index: usize) -> Result<LoweringContext<'program>, LoweringFailure> {
        let variant = self
            .variants
            .get(index)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        Ok(LoweringContext {
            physical_calls: &variant.calls,
            ..self.context
        })
    }

    /// The checked function physical function `index` instantiates.
    pub(super) fn function(
        &self,
        index: usize,
    ) -> Result<&'program crate::semantic::CheckedFunction, LoweringFailure> {
        let variant = self
            .variants
            .get(index)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        self.data
            .functions
            .get(variant.source.0 as usize)
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }

    /// The permission table of the checked function `function`, when this
    /// lowering actualizes overlap.
    pub(super) fn permissions(
        &self,
        function: &crate::semantic::CheckedFunction,
    ) -> Option<&'program FunctionPermissions> {
        self.permission.and_then(|table| table.of(function.id))
    }

    /// Physical function `index`, whose body has no statement to rewrite:
    /// a compiler-owned body, an external declaration, or an uninhabited
    /// body's unreachable stub.
    pub(super) fn lower_function(&self, index: usize) -> Result<IrFunction, LoweringFailure> {
        let function = self.function(index)?;
        lower_function(function, index, &self.symbols[index], self.context(index)?)
    }
}

/// Lowers `checked` with `lower` giving each physical function in order:
/// prepares the program-wide tables, then completes the program from the
/// functions and every function a split synthesized, removing unobserved and
/// equal block parameters, estimating work, pruning the call grain and
/// numbering each function's values in definition order.
pub(super) fn lower_program_with(
    checked: &CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
    roots: Option<&[crate::semantic::FunctionId]>,
    lower: impl FnOnce(&ProgramSetup<'_>) -> Result<Vec<IrFunction>, LoweringFailure>,
) -> Result<IrProgram, LoweringFailure> {
    let sequential_compute_refusal = matches!(
        overlap,
        OverlapLowering::OnWithSequentialRefusal { .. }
            | OverlapLowering::OnWithRecursionBudget {
                sequential_refusal: true,
                ..
            }
    );
    // A lowering that actualizes compute at all carries a recursion budget;
    // the control form is the only one that says something other than the
    // default. A lowering that actualizes no compute carries none, so a
    // default or `--no-overlap` build names the budget nowhere.
    let recursion_budget = match overlap {
        OverlapLowering::Off => None,
        OverlapLowering::OnWithRecursionBudget { budget, .. } => Some(budget),
        OverlapLowering::On
        | OverlapLowering::OnWithCallGrain
        | OverlapLowering::OnWithSequentialRefusal { .. } => Some(RecursionBudget::default()),
    };
    let call_grain = match overlap {
        OverlapLowering::Off | OverlapLowering::On => CallGrain::Every,
        OverlapLowering::OnWithCallGrain => CallGrain::WorkUnit,
        OverlapLowering::OnWithSequentialRefusal { call_grain }
        | OverlapLowering::OnWithRecursionBudget { call_grain, .. } => call_grain,
    };
    let overlap = match overlap {
        OverlapLowering::Off => OverlapLowering::Off,
        _ => OverlapLowering::On,
    };
    let physical = specialize::PhysicalFunctions::build_from(&checked.data, roots)?;
    let emitted = || physical.variants.iter().map(|variant| variant.source);
    let reached = physical_types::ReachedTypes::of(&checked.data, emitted())?;
    // Interpret the ordinary view's order, independently of when another
    // checking view first interned a nominal identity.
    let mut erasure = vec![None; checked.data.nominals.len()];
    let mut families = std::collections::HashMap::new();
    for (ordinal, source) in reached.nominals.iter().enumerate() {
        let family = checked.data.nominal_lowering_alias[source.0 as usize];
        let id = *families.entry(family).or_insert(IrNominalId(
            u32::try_from(ordinal).map_err(|_| LoweringFailure::CounterOverflow)?,
        ));
        erasure[source.0 as usize] = Some(id);
    }
    let (base_elements, base_element_map) =
        physical_types::base_elements(&checked.data, &reached, &erasure)?;
    let base_types = TypeLowering {
        nominals: &erasure,
        elements: &base_element_map,
    };
    let base_nominals = lower_nominals(base_types, &checked.data, &reached.nominals)?;
    let constants = lower_constants(base_types, &checked.data)?;
    let mut types = physical_types::PhysicalTypes::new(
        &checked.data,
        &reached,
        base_nominals,
        base_elements,
        base_element_map,
        erasure,
    );
    let map = types.map()?;
    let nominals = types.nominals;
    let elements = types.elements;
    // Each function's declared IR result carries its result *mode*: a borrow
    // of addressed content is an address. A call site must produce exactly
    // the callee's declared result type, so the declared results are computed
    // once and consulted at every `UserCall` [REF-1, TYPE-7].
    let types = TypeLowering {
        nominals: &map.nominals,
        elements: &map.elements,
    };
    let function_results = physical
        .variants
        .iter()
        .map(|variant| {
            let function = &checked.data.functions[variant.source.0 as usize];
            lower_borrow_mode_type(
                function.result_mode,
                lower_type(types, function.result)?,
                &nominals,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Which arguments a call passes for a reference its callee's declared
    // effects do not name.
    let unnamed_parameters = physical
        .variants
        .iter()
        .map(|variant| {
            let function = &checked.data.functions[variant.source.0 as usize];
            function
                .parameters
                .iter()
                .map(|parameter| ParameterFacts::of(function, parameter).unnamed)
                .collect()
        })
        .collect::<Vec<Vec<bool>>>();
    // The [PAR-1 candidate] permission table, read exactly as the checker
    // produced it. Lowering selects which permitted groups it can actualize
    // and never widens one — and reads the table at all only when this
    // compilation asked for overlap lowering, so the default emits the same
    // module a compiler with no such lowering emits.
    let permission = match overlap {
        OverlapLowering::On
        | OverlapLowering::OnWithCallGrain
        | OverlapLowering::OnWithSequentialRefusal { .. }
        | OverlapLowering::OnWithRecursionBudget { .. } => Some(&checked.data.permission),
        OverlapLowering::Off => None,
    };
    // Where a synthesized function's ordinal starts. A [PAR-2] split appends
    // its two halves after every source function, so nothing renumbers and a
    // `Call` still indexes one flat table.
    let source_functions =
        u32::try_from(physical.variants.len()).map_err(|_| LoweringFailure::CounterOverflow)?;
    let synthesis = SynthesisCell::new(Synthesis::new(source_functions));
    let symbols = physical
        .variants
        .iter()
        .map(|variant| {
            let function = &checked.data.functions[variant.source.0 as usize];
            if function.body.is_none() && function.symbol == "std.snapshot.capture_export" {
                let map = function
                    .parameters
                    .get(1)
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                let IrType::Nominal(id) = lower_type(types, map.ty)? else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                Ok(format!(
                    "{}.typed.{}",
                    function.symbol,
                    nominals[id.index()].link_name()
                ))
            } else {
                Ok(function.symbol.clone())
            }
        })
        .collect::<Result<Vec<_>, LoweringFailure>>()?;
    let map_values = checked.data.rule_set == crate::RuleSet::Draft;
    let setup = ProgramSetup {
        data: &checked.data,
        variants: &physical.variants,
        symbols: &symbols,
        permission,
        overlap,
        context: LoweringContext {
            target,
            erasure: types,
            physical_calls: &[],
            nominals: &nominals,
            elements: &elements,
            constants: &constants,
            checked_functions: &checked.data.functions,
            function_results: &function_results,
            unnamed_parameters: &unnamed_parameters,
            synthesis: &synthesis,
            lock_ledger_sources: &checked.data.lock_ledger_sources,
            target_ledger_sources: &checked.data.target_ledger_sources,
            wait_report_sources: &checked.data.wait_report_sources,
            map_values,
            clears_maps: map_values
                && emitted().any(|source| {
                    let function = &checked.data.functions[source.0 as usize];
                    function.body.is_none() && function.name == "map_clear"
                }),
        },
    };
    let mut functions = lower(&setup)?;
    #[cfg(test)]
    let loop_candidate_constructions = synthesis.borrow().candidate_constructions;
    let (synthesized, mut actualization) = synthesis.into_inner().finish()?;
    functions.extend(synthesized);
    // Once every body and cleanup is complete, remove unobserved forwarding
    // and the addresses nothing uses, and then merge each block parameter
    // whose incoming edges all carry one value into that value, before work
    // estimates and backend storage planning see the graph. This changes no
    // source signature; merging rewrites the operands that named a removed
    // parameter.
    for function in &mut functions {
        parameters::prune_block_parameters(function, 0, &[])?;
        parameters::merge_equal_block_parameters(function)?;
    }
    let weights = split::assign_weights(&mut functions);
    if call_grain == CallGrain::WorkUnit {
        call_grain::prune(&mut functions, &weights, &mut actualization);
    }
    // Last, number each function's values in definition order and drop the
    // ids the passes above and the lowering left with no definition, which
    // the backend would otherwise read as slots.
    for (index, function) in functions.iter_mut().enumerate() {
        function.number_values();
        super::rewrite::validated_uses(function).map_err(|failure| failure.of_function(index))?;
    }
    let nominal_ceilings = nominals
        .iter()
        .map(|nominal| {
            prelude::layout_ceiling(&nominals, &elements, IrType::Nominal(nominal.id()))
                .ok_or(LoweringFailure::InvalidCheckedProgram)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let uses_map_values = map_values
        && nominals.iter().any(|nominal| {
            matches!(
                nominal.kind,
                IrNominalKind::Shared {
                    shape: IrShared::Map { .. },
                    ..
                }
            )
        });
    Ok(IrProgram {
        nominal_ceilings,
        nominals,
        elements,
        constants,
        functions,
        actualization,
        sequential_compute_refusal,
        recursion_budget,
        map_values: uses_map_values,
        #[cfg(test)]
        loop_candidate_constructions,
    })
}

/// What the rewrites and helper builders of one lowering share: the
/// program-wide tables they read and the cell synthesized helpers, the halves
/// of a [PAR-2] split among them, are filed in.
///
/// These travel as one value because helpers nest: a chunk containing another
/// permitted loop is completed with its own helpers, and passing the shared
/// half by name keeps that recursion from growing an argument list at every
/// level.
#[derive(Clone, Copy)]
pub(super) struct LoweringContext<'program> {
    pub(super) target: TargetLayout,
    /// The IR nominal and element each checked nominal and element lowers to.
    pub(super) erasure: TypeLowering<'program>,
    pub(super) physical_calls: &'program [(NodePath, u32)],
    pub(super) nominals: &'program [IrNominal],
    pub(super) elements: &'program [IrType],
    pub(super) constants: &'program [IrGlobalConstant],
    /// Checked source bodies used to derive guard consequences through calls.
    pub(super) checked_functions: &'program [crate::semantic::CheckedFunction],
    /// Every physical function's declared IR result, indexed by its IR ordinal.
    pub(super) function_results: &'program [IrType],
    /// For every physical function, whether each of its parameters is a
    /// reference its declared effects do not name.
    pub(super) unnamed_parameters: &'program [Vec<bool>],
    pub(super) synthesis: &'program SynthesisCell,
    pub(super) lock_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    pub(super) target_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    pub(super) wait_report_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    /// Whether maps are ordinary values, as under the draft's rules: one its
    /// owner alone reaches is written without a lock.
    pub(super) map_values: bool,
    /// Whether the program clears a map, whose values a statement releases
    /// when it ends; only asked where maps are ordinary values.
    pub(super) clears_maps: bool,
}

pub(super) fn lower_scalar_constant(value: &CheckedValue) -> Result<IrConstant, LoweringFailure> {
    match value {
        CheckedValue::Unit => Ok(IrConstant::Unit),
        CheckedValue::Bool(value) => Ok(IrConstant::Bool(*value)),
        CheckedValue::Integer { ty, bits } => Ok(IrConstant::Integer {
            ty: lower_type(
                TypeLowering::EMPTY,
                crate::semantic::CheckedType::Integer(*ty),
            )?,
            bits: *bits,
        }),
        CheckedValue::Float { ty, bits } => Ok(IrConstant::Float {
            ty: lower_type(
                TypeLowering::EMPTY,
                crate::semantic::CheckedType::Float(*ty),
            )?,
            bits: *bits,
        }),
        CheckedValue::ConstGeneric { .. }
        | CheckedValue::NumericIdentity { .. }
        | CheckedValue::Array { .. }
        | CheckedValue::Struct { .. }
        | CheckedValue::Enum { .. } => Err(LoweringFailure::InvalidCheckedProgram),
    }
}

fn lower_global_value(value: &CheckedValue) -> Result<IrGlobalValue, LoweringFailure> {
    match value {
        CheckedValue::Array { elements, .. } => Ok(IrGlobalValue::Array(
            elements
                .iter()
                .map(lower_global_value)
                .collect::<Result<Vec<_>, _>>()?,
        )),
        CheckedValue::Struct { fields, .. } => Ok(IrGlobalValue::Struct(
            fields
                .iter()
                .map(lower_global_value)
                .collect::<Result<Vec<_>, _>>()?,
        )),
        CheckedValue::Enum { variant, fields, .. } => Ok(IrGlobalValue::Enum {
            tag: *variant,
            fields: fields
                .iter()
                .map(lower_global_value)
                .collect::<Result<Vec<_>, _>>()?,
        }),
        scalar => Ok(IrGlobalValue::Scalar(lower_scalar_constant(scalar)?)),
    }
}

/// [MOD-8] the stable link names of a table of entities: each the first
/// sixteen hexadecimal digits of the SHA-256 of its stable spelling, the
/// order of first occurrence appended where two spellings agree, and its
/// ordinal where it has no stable spelling.
fn link_names<'spelling>(spellings: impl Iterator<Item = Option<&'spelling str>>) -> Vec<String> {
    use std::fmt::Write as _;
    let mut used = std::collections::HashMap::<String, usize>::new();
    spellings
        .enumerate()
        .map(|(index, spelling)| {
            let base = spelling.map_or_else(
                || format!("n{index}"),
                |spelling| {
                    let digest = crate::spec::sha256::digest(spelling.as_bytes());
                    let mut hex = String::with_capacity(16);
                    for byte in &digest[..8] {
                        let _ = write!(hex, "{byte:02x}");
                    }
                    hex
                },
            );
            let count = used.entry(base.clone()).or_insert(0);
            let name = if *count == 0 {
                base
            } else {
                format!("{base}.{count}")
            };
            *count += 1;
            name
        })
        .collect()
}

fn lower_constants(
    erasure: TypeLowering<'_>,
    data: &CheckedProgramData,
) -> Result<Vec<IrGlobalConstant>, LoweringFailure> {
    let names = link_names(
        (0..data.constants.len())
            .map(|index| data.constant_spellings.get(index).map(String::as_str)),
    );
    data.constants
        .iter()
        .zip(names)
        .enumerate()
        .map(|(index, (constant, link_name))| {
            if constant.id.0 as usize != index || constant.value.ty() != constant.ty {
                return Err(LoweringFailure::InvalidCheckedProgram);
            }
            Ok(IrGlobalConstant {
                id: IrConstantId(constant.id.0),
                name: constant.name.clone(),
                link_name,
                ty: lower_type(erasure, constant.ty)?,
                value: lower_global_value(&constant.value)?,
            })
        })
        .collect()
}

fn lower_nominals(
    erasure: TypeLowering<'_>,
    data: &CheckedProgramData,
    reached: &[crate::NominalId],
) -> Result<Vec<IrNominal>, LoweringFailure> {
    let names = link_names(reached.iter().map(|id| {
        data.nominal_spellings
            .get(id.0 as usize)
            .and_then(Option::as_deref)
    }));
    reached
        .iter()
        .zip(names)
        .enumerate()
        .map(|(index, (source, link_name))| {
            let nominal = data
                .nominals
                .get(source.0 as usize)
                .filter(|nominal| nominal.id == *source)
                .ok_or(LoweringFailure::InvalidCheckedProgram)?;
            let kind = match &nominal.kind {
                CheckedNominalKind::Struct { fields } => IrNominalKind::Struct {
                    fields: fields
                        .iter()
                        .map(|field| {
                            Ok(IrField {
                                ty: lower_type(erasure, field.ty)?,
                            })
                        })
                        .collect::<Result<Vec<_>, LoweringFailure>>()?,
                },
                CheckedNominalKind::Enum { variants } => IrNominalKind::Enum {
                    variants: variants
                        .iter()
                        .map(|variant| {
                            Ok(IrVariant {
                                tag: variant.tag,
                                fields: variant
                                    .fields
                                    .iter()
                                    .map(|field| {
                                        Ok(IrField {
                                            ty: lower_type(erasure, field.ty)?,
                                        })
                                    })
                                    .collect::<Result<Vec<_>, LoweringFailure>>()?,
                            })
                        })
                        .collect::<Result<Vec<_>, LoweringFailure>>()?,
                },
                CheckedNominalKind::Box { content, .. } => IrNominalKind::Box {
                    referent: lower_type(erasure, content.read())?,
                    release: lower_release_class(content.release()),
                },
                CheckedNominalKind::Shared { state, shape } => IrNominalKind::Shared {
                    state: lower_type(erasure, *state)?,
                    shape: match shape {
                        CheckedShared::Object => IrShared::Object,
                        CheckedShared::Map { entry } => IrShared::Map {
                            entry: lower_type(erasure, *entry)?,
                        },
                    },
                },
                CheckedNominalKind::Opaque => IrNominalKind::Opaque,
            };
            Ok(IrNominal {
                name: nominal.name.clone(),
                link_name,
                stable: data
                    .nominal_spellings
                    .get(source.0 as usize)
                    .cloned()
                    .flatten(),
                id: IrNominalId(
                    u32::try_from(index).map_err(|_| LoweringFailure::CounterOverflow)?,
                ),
                kind,
                handler_words: 0,
            })
        })
        .collect()
}

/// What a body of `function`, whose symbol is `symbol`, actualizes of
/// `overlap`, noting the narrowing in `context`'s ledger when it is less.
///
/// Held calls share their caller's native executor preparation and deferred
/// activation. Keep both their ordinary forwarding bodies and atomic owners
/// on that executor, including conditional calls and nested counted loops.
/// The checked inventory includes calls through function-kind formals; this
/// chooses a sequential actualization without changing PAR permission.
pub(super) fn function_overlap(
    function: &crate::semantic::CheckedFunction,
    symbol: &str,
    context: &LoweringContext<'_>,
    overlap: OverlapLowering,
) -> OverlapLowering {
    if overlap == OverlapLowering::On
        && (!function.held_parameters.is_empty() || !function.held_calls.is_empty())
    {
        context.synthesis.borrow_mut().note_narrowing(format!(
            "PAR actualization  {symbol}  narrowed: held contracts retain the caller's native executor"
        ));
        OverlapLowering::Off
    } else {
        overlap
    }
}

pub(super) fn lower_function<'program>(
    function: &crate::semantic::CheckedFunction,
    physical_index: usize,
    symbol: &'program str,
    context: LoweringContext<'program>,
) -> Result<IrFunction, LoweringFailure> {
    // One of the compiler-owned [PRE-1] records: declared body-less exactly
    // like a host function, but with no trusted-base object behind it, so the
    // compiler emits the body here. Only a program that called the row
    // reaches this instance, because a generic row has no instance until a
    // call selects one, and the host functions are not compiler-owned at all.
    let compiler_owned = function.body.is_none() && prelude::compiler_owned_row(&function.name);
    let uninhabited = matches!(
        function.body_disposition,
        crate::semantic::CheckedBodyDisposition::Uninhabited { .. }
    );
    if function.body.is_some() && !uninhabited {
        // A body with statements is rewritten from its analysis phase.
        return Err(LoweringFailure::InvalidCheckedProgram);
    }
    let result = *context
        .function_results
        .get(physical_index)
        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
    let mut builder = IrBuilder::new(context, result)?;
    let mut bindings = HashSet::new();
    for parameter in &function.parameters {
        let ty = lower_parameter_type(context.erasure, parameter, context.nominals)?;
        let value = builder.new_parameter(ty)?;
        let facts = ParameterFacts::of(function, parameter);
        if facts.readonly {
            builder.readonly_reference_parameters.push(value);
        }
        if facts.whole_read {
            builder.whole_read_reference_parameters.push(value);
        }
        if facts.whole_write {
            builder.whole_write_reference_parameters.push(value);
        }
        if facts.box_keeping {
            builder.box_keeping_reference_parameters.push(value);
        }
        if facts.unnamed {
            builder.unnamed_reference_parameters.push(value);
        }
        if !bindings.insert(parameter.binding) {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
    }
    if uninhabited {
        builder.terminate(IrTerminator::Unreachable)?;
    } else if compiler_owned {
        builder.lower_prelude_row(&function.name, function.prelude_element)?;
    } else {
        builder.blocks.clear();
        builder.current = None;
    }
    let mut lowered = builder.finish(symbol.to_owned(), Vec::new(), None)?;
    lowered.waits = function.waiting.waits;
    lowered.source_signature = Some(IrSourceSignature {
        parameters: function
            .parameters
            .iter()
            .map(|parameter| lower_source_mode(parameter.mode))
            .collect(),
        result: lower_source_mode(function.result_mode),
    });
    Ok(lowered)
}

/// What a function's declared effects say of one of its parameters, which
/// its IR function lists by the parameter's value.
pub(super) struct ParameterFacts {
    /// A reference of any kind, ranges and runs included, that the declared
    /// effects never write through [CALL-1, REF-4].
    pub(super) readonly: bool,
    /// A reference whose bare root the declared effects read: a bare effect
    /// root covers every descendant [EFF-1]. This stronger fact is kept apart
    /// from `readonly`: a range or measure-only row need not cover every
    /// physical descriptor access used to lower it.
    pub(super) whole_read: bool,
    /// A reference whose bare root the declared effects write.
    pub(super) whole_write: bool,
    /// A reference every declared write of which goes below a `Box`.
    pub(super) box_keeping: bool,
    /// A reference of any kind, ranges and runs included, that no declared
    /// effect names: the body reads and writes nothing through it [EFF-2].
    pub(super) unnamed: bool,
}

impl ParameterFacts {
    pub(super) fn of(
        function: &crate::semantic::CheckedFunction,
        parameter: &CheckedParameter,
    ) -> Self {
        let writes = function
            .declared_state_writes
            .iter()
            .filter(|path| path.root == parameter.declaration)
            .collect::<Vec<_>>();
        let reads = function
            .declared_state_reads
            .iter()
            .filter(|path| path.root == parameter.declaration)
            .collect::<Vec<_>>();
        let reference = parameter.mode == CheckedMode::Reference;
        Self {
            readonly: parameter.mode.is_reference() && writes.is_empty(),
            unnamed: parameter.mode.is_reference() && writes.is_empty() && reads.is_empty(),
            whole_read: reference && reads.iter().any(|path| path.steps.is_empty()),
            whole_write: reference && writes.iter().any(|path| path.steps.is_empty()),
            box_keeping: reference
                && writes
                    .iter()
                    .all(|path| path.steps.first() == Some(&CheckedEffectStep::Deref)),
        }
    }
}

pub(super) fn contains_tail_transfer(statements: &[CheckedStatement]) -> bool {
    statements.iter().any(|statement| match statement {
        CheckedStatement::Return {
            value:
                CheckedExpression::UserCall {
                    tail_transfer: true,
                    ..
                },
            ..
        } => true,
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
            arms.iter().any(|arm| contains_tail_transfer(&arm.body))
        }
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => contains_tail_transfer(body),
        _ => false,
    })
}

pub(super) const fn lower_source_mode(mode: CheckedMode) -> IrSourceMode {
    match mode {
        CheckedMode::Own => IrSourceMode::Own,
        CheckedMode::Reference => IrSourceMode::Reference,
        CheckedMode::Range | CheckedMode::Run => IrSourceMode::Range,
    }
}

pub(crate) fn lower_source_argument(argument: &CheckedExpression) -> IrSourceArgument {
    match argument {
        CheckedExpression::Binding { consume_root, .. } => IrSourceArgument::Binding {
            consume_root: *consume_root,
        },
        CheckedExpression::Project { consume_root, .. } => IrSourceArgument::Projection {
            consume_root: *consume_root,
        },
        CheckedExpression::BorrowAddressed { .. }
        | CheckedExpression::BorrowRangeIndex { .. }
        | CheckedExpression::RangeOf { .. }
        | CheckedExpression::BorrowSegment { .. } => IrSourceArgument::Borrow,
        CheckedExpression::ReadStorage { .. }
        | CheckedExpression::DerefAddressed { .. }
        | CheckedExpression::ArrayIndex { .. }
        | CheckedExpression::BufferIndex { .. }
        | CheckedExpression::BoxDeref { .. } => IrSourceArgument::PlaceRead,
        _ => IrSourceArgument::Value,
    }
}

pub(super) fn lower_parameter_type(
    erasure: TypeLowering<'_>,
    parameter: &CheckedParameter,
    nominals: &[IrNominal],
) -> Result<IrType, LoweringFailure> {
    // [REF-4, TYPE-8] a `&[T]` parameter's written type is the element type
    // and its kind is its mode, so the descriptor type is formed here and
    // never from the type alone.
    if parameter.mode == CheckedMode::Run {
        return Ok(IrType::Run {
            element: lower_element(
                erasure,
                parameter
                    .range_element
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?,
            )?,
        });
    }
    if parameter.mode == CheckedMode::Range {
        return Ok(IrType::Range {
            element: lower_element(
                erasure,
                parameter
                    .range_element
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?,
            )?,
        });
    }
    lower_borrow_mode_type(parameter.mode, lower_type(erasure, parameter.ty)?, nominals)
}

/// The representation a borrow-mode value carries.
///
/// A borrow addresses the owner's storage, including a Box's pointer slot.
/// Ordinary opaque values and runtime-capacity descriptor headers use the
/// same address path. Range, Run and Entries references have dedicated
/// nonowning descriptor representations [REF-1, REF-4, TYPE-9, SHARE-2].
pub(super) fn lower_borrow_mode_type(
    mode: CheckedMode,
    ty: IrType,
    nominals: &[IrNominal],
) -> Result<IrType, LoweringFailure> {
    if mode == CheckedMode::Own || matches!(ty, IrType::Range { .. } | IrType::Run { .. }) {
        return Ok(ty);
    }
    if let IrType::Entries { element } = ty {
        return Ok(IrType::EntriesReference { element });
    }
    let Some(referent) = IrAddressed::of(ty) else {
        return Ok(ty);
    };
    if let IrAddressed::Nominal(nominal) = referent
        && !matches!(
            nominals
                .get(nominal.index())
                .ok_or(LoweringFailure::InvalidCheckedProgram)?
                .kind,
            IrNominalKind::Struct { .. }
                | IrNominalKind::Enum { .. }
                | IrNominalKind::Box { .. }
                | IrNominalKind::Opaque
                | IrNominalKind::Shared { .. }
        )
    {
        return Ok(ty);
    }
    Ok(IrType::Address(referent))
}

struct BuildingBlock {
    parameters: Vec<(IrValueId, IrType)>,
    instructions: Vec<IrInstruction>,
    terminator: Option<IrTerminator>,
}

struct IrBuilder<'program> {
    /// The IR nominal and element each checked nominal and element lowers to.
    erasure: TypeLowering<'program>,
    nominals: &'program [IrNominal],
    elements: &'program [IrType],
    /// [`LoweringContext::map_values`].
    map_values: bool,
    parameters: Vec<(IrValueId, IrType)>,
    readonly_reference_parameters: Vec<IrValueId>,
    whole_read_reference_parameters: Vec<IrValueId>,
    whole_write_reference_parameters: Vec<IrValueId>,
    box_keeping_reference_parameters: Vec<IrValueId>,
    unnamed_reference_parameters: Vec<IrValueId>,
    values: Vec<IrType>,
    blocks: Vec<BuildingBlock>,
    current: Option<IrBlockId>,
    result: IrType,
}

impl<'program> IrBuilder<'program> {
    fn new(context: LoweringContext<'program>, result: IrType) -> Result<Self, LoweringFailure> {
        let mut builder = Self {
            erasure: context.erasure,
            nominals: context.nominals,
            elements: context.elements,
            map_values: context.map_values,
            parameters: Vec::new(),
            readonly_reference_parameters: Vec::new(),
            whole_read_reference_parameters: Vec::new(),
            whole_write_reference_parameters: Vec::new(),
            box_keeping_reference_parameters: Vec::new(),
            unnamed_reference_parameters: Vec::new(),
            values: Vec::new(),
            blocks: Vec::new(),
            current: None,
            result,
        };
        let (entry, parameters) = builder.new_block(&[])?;
        if !parameters.is_empty() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        builder.current = Some(entry);
        Ok(builder)
    }

    /// Declares one more parameter of the function being built.
    fn new_parameter(&mut self, ty: IrType) -> Result<IrValueId, LoweringFailure> {
        let value = self.new_value(ty)?;
        self.parameters.push((value, ty));
        Ok(value)
    }

    /// Seals the body into a function, refusing an unterminated one.
    fn finish(
        self,
        name: String,
        overlaps: Vec<IrOverlap>,
        synthesis: Option<IrSynthesis>,
    ) -> Result<IrFunction, LoweringFailure> {
        if self.current.is_some() || self.blocks.iter().any(|block| block.terminator.is_none()) {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        Ok(IrFunction {
            phase: crate::IrPhase::Run,
            analysis: crate::IrAnalysisTables::default(),
            name,
            parameters: self.parameters,
            readonly_reference_parameters: self.readonly_reference_parameters,
            whole_read_reference_parameters: self.whole_read_reference_parameters,
            whole_write_reference_parameters: self.whole_write_reference_parameters,
            box_keeping_reference_parameters: self.box_keeping_reference_parameters,
            unnamed_reference_parameters: self.unnamed_reference_parameters,
            source_signature: None,
            source_calls: Vec::new(),
            lock_ledger: Vec::new(),
            result: self.result,
            values: self.values,
            blocks: self
                .blocks
                .into_iter()
                .map(|block| {
                    Ok(IrBlock {
                        sources: Vec::new(),
                        origins: Vec::new(),
                        parameter_roles: Vec::new(),
                        parameters: block.parameters,
                        instructions: block.instructions,
                        terminator: block
                            .terminator
                            .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                    })
                })
                .collect::<Result<Vec<_>, LoweringFailure>>()?,
            overlaps,
            counted_ranges: Vec::new(),
            synthesis,
            waits: false,
        })
    }

    fn new_value(&mut self, ty: IrType) -> Result<IrValueId, LoweringFailure> {
        let id = IrValueId(
            u32::try_from(self.values.len()).map_err(|_| LoweringFailure::CounterOverflow)?,
        );
        self.values.push(ty);
        Ok(id)
    }

    fn new_block(
        &mut self,
        parameter_types: &[IrType],
    ) -> Result<(IrBlockId, Vec<IrValueId>), LoweringFailure> {
        let id = IrBlockId(
            u32::try_from(self.blocks.len()).map_err(|_| LoweringFailure::CounterOverflow)?,
        );
        let mut parameters = Vec::with_capacity(parameter_types.len());
        let mut values = Vec::with_capacity(parameter_types.len());
        for ty in parameter_types {
            let value = self.new_value(*ty)?;
            parameters.push((value, *ty));
            values.push(value);
        }
        self.blocks.push(BuildingBlock {
            parameters,
            instructions: Vec::new(),
            terminator: None,
        });
        Ok((id, values))
    }

    fn current_block_mut(&mut self) -> Result<&mut BuildingBlock, LoweringFailure> {
        let current = self.current.ok_or(LoweringFailure::InvalidCheckedProgram)?;
        self.blocks
            .get_mut(current.index())
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }

    fn terminate(&mut self, terminator: IrTerminator) -> Result<(), LoweringFailure> {
        let block = self.current_block_mut()?;
        if block.terminator.replace(terminator).is_some() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        self.current = None;
        Ok(())
    }

    /// One [MSR-1] measure whose table cell is a compile-time constant.
    /// The reader still executes; it just has no load to perform.
    fn lower_fixed_measure(&mut self, value: u64) -> Result<IrValueId, LoweringFailure> {
        let ty = IrType::Integer {
            width: 64,
            signed: false,
        };
        self.define(
            ty,
            IrOperation::Constant(IrConstant::Integer { ty, bits: value }),
        )
    }

    fn define(&mut self, ty: IrType, operation: IrOperation) -> Result<IrValueId, LoweringFailure> {
        let result = self.new_value(ty)?;
        self.current_block_mut()?
            .instructions
            .push(IrInstruction::Define {
                result,
                ty,
                operation,
            });
        Ok(result)
    }

    fn project_struct_path(
        &mut self,
        mut value: IrValueId,
        fields: &[u32],
        consume_root: bool,
    ) -> Result<IrValueId, LoweringFailure> {
        if fields.is_empty() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        for field in fields {
            let IrType::Nominal(nominal) = self.value_type(value)? else {
                return Err(LoweringFailure::InvalidCheckedProgram);
            };
            let field_ty = match &self
                .nominals
                .get(nominal.index())
                .ok_or(LoweringFailure::InvalidCheckedProgram)?
                .kind
            {
                IrNominalKind::Struct { fields } => {
                    fields
                        .get(*field as usize)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?
                        .ty
                }
                // An opaque system resource has no writer-visible field, so no
                // struct path reaches through one.
                IrNominalKind::Enum { .. }
                | IrNominalKind::Box { .. }
                | IrNominalKind::Opaque
                | IrNominalKind::Shared { .. } => {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
            };
            value = self.define(
                field_ty,
                IrOperation::ProjectStruct {
                    aggregate: value,
                    nominal,
                    field: *field,
                    consume_root,
                },
            )?;
        }
        Ok(value)
    }

    fn append_drops(&mut self, drops: Vec<IrDrop>) -> Result<(), LoweringFailure> {
        if !drops.is_empty() {
            self.current_block_mut()?
                .instructions
                .push(IrInstruction::Drops(drops));
        }
        Ok(())
    }

    fn lower_projected_drop(
        &mut self,
        root: IrValueId,
        drop: &CheckedProjectedDrop,
    ) -> Result<IrDrop, LoweringFailure> {
        self.lower_drop_subject(root, &drop.fields, lower_type(self.erasure, drop.ty)?)
    }

    fn lower_drop_subject(
        &mut self,
        root: IrValueId,
        fields: &[u32],
        ty: IrType,
    ) -> Result<IrDrop, LoweringFailure> {
        // [PROV-6] the empty path is the value's own release-graph node.
        // A checked release of an addressed binding needs its place, not an
        // immutable snapshot of the entire enclosing owner.
        let (subject, actual) = if matches!(self.value_type(root)?, IrType::Address(_)) {
            let mut address = root;
            for field in fields {
                let IrType::Address(base) = self.value_type(address)? else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let IrType::Nominal(nominal) = base.ty() else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let IrNominalKind::Struct { fields } = &self.nominals[nominal.index()].kind else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let ty = fields
                    .get(*field as usize)
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?
                    .ty;
                let referent = IrAddressed::of(ty).ok_or(LoweringFailure::InvalidCheckedProgram)?;
                address = self.define(
                    IrType::Address(referent),
                    IrOperation::ProjectAddress {
                        address,
                        projection: IrPlaceStep::Field {
                            nominal,
                            field: *field,
                        },
                    },
                )?;
            }
            let IrType::Address(referent) = self.value_type(address)? else {
                return Err(LoweringFailure::InvalidCheckedProgram);
            };
            (IrDropSubject::Place(address), referent.ty())
        } else {
            let value = if fields.is_empty() {
                root
            } else {
                self.project_struct_path(root, fields, false)?
            };
            (IrDropSubject::Value(value), self.value_type(value)?)
        };
        if actual != ty {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        Ok(IrDrop { subject, ty })
    }

    fn value_type(&self, value: IrValueId) -> Result<IrType, LoweringFailure> {
        self.values
            .get(value.index())
            .copied()
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }

    fn element_type(&self, element: IrElement) -> Result<IrType, LoweringFailure> {
        self.elements
            .get(element.index())
            .copied()
            .ok_or(LoweringFailure::InvalidCheckedProgram)
    }
}
