use std::collections::{HashMap, HashSet};

use crate::target::TargetLayout;

mod atomic;
mod buffers;
mod call_grain;
mod contexts;
mod indexed;
mod lock_ledger;
mod loops;
mod map_values;
mod parameters;
mod prelude;
pub(crate) use prelude::layout_ceiling;
mod probe;
mod ranges;
mod results;
mod runs;
mod split;
mod storage;
mod targets;
mod wake;
mod work;

use crate::CheckedProgram;
use crate::NodePath;
use crate::semantic::CheckedSetTarget;
use crate::semantic::permission::PermissionSite;
use crate::semantic::{
    BindingId, CheckedArrayRoot, CheckedDrop, CheckedEffectStep, CheckedExpression,
    CheckedMatchArm, CheckedMatchSelection, CheckedMatchType, CheckedMeasure, CheckedMode,
    CheckedNominalKind, CheckedParameter, CheckedProgramData, CheckedProjectedDrop, CheckedShared,
    CheckedStatement, CheckedValue, FunctionPermissions, MeasureCell, MeasuredKind,
};

use super::*;
use loops::LoopTarget;
use split::{Synthesis, SynthesisCell};
use storage::collect_addressed_bindings;
pub(super) use split::{
    accumulator_decline_detail, chunk_symbol, frame_decline_detail, frame_estimate, identity,
    operation, payload_family_decline_detail, prune_capture_parameters, split_detail, split_line,
    splitter,
};
pub(super) use atomic::{Root, block_bindings, expression_bindings, statement_bindings};
pub(super) use contexts::{await_site, context_wrapper, join_description, permission_site};
pub(super) use lock_ledger::AtomicLedger;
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

/// Today's lowering of the program [`lower_checked_from`] gives: each
/// function translated from its checked statements, which a compiler with
/// debug assertions compares with the rewrites until it is deleted.
pub(crate) fn walk_checked_from(
    checked: CheckedProgram,
    overlap: OverlapLowering,
    target: TargetLayout,
    roots: Option<&[crate::semantic::FunctionId]>,
) -> Result<IrProgram, LoweringFailure> {
    lower_program_with(&checked, overlap, target, roots, |setup| {
        (0..setup.variants.len())
            .map(|index| setup.lower_function(index))
            .collect()
    })
}

/// What the overlap groups of one body are selected from: what the lowering
/// actualizes, the body's permission table, the permission sites an implicit
/// context await precedes, the block and value of each call recorded in call
/// position, by its call occurrence, and the bindings kept in slots.
pub(super) struct OverlapInputs<'a> {
    pub(super) overlap: OverlapLowering,
    pub(super) permissions: Option<&'a FunctionPermissions>,
    pub(super) awaited_sites: &'a HashSet<NodePath>,
    pub(super) call_results: &'a HashMap<NodePath, (IrBlockId, IrValueId)>,
    pub(super) addressed_bindings: &'a HashSet<BindingId>,
    /// Where a narrowing is noted.
    pub(super) synthesis: &'a SynthesisCell,
    /// The source function the body belongs to, for the actualization ledger.
    pub(super) function_name: &'a str,
}

/// The overlap groups a body can actualize, from the permitted and eligible
/// chains the checker recorded.
///
/// The judgment is the checker's; this only narrows it to what the emitted
/// shape can carry, and every narrowing drops members rather than adding
/// any. A group keeps the calls within a contiguous part of a permitted
/// chain. Non-call statements stay on the owning thread at their original
/// instruction positions; those between group calls execute after earlier
/// hand-outs and before the source-last call and join. A trailing non-call
/// does not move that join. The group is kept only while
///
/// - each call site lowered to exactly one recorded call definition, so a
///   call member whose statement lowered to something else (a `propagate`,
///   or a discarded result's release, for instance) ends the group;
/// - every member's definition is in one block, so the handed-out call
///   and its join sit on one straight-line edge; and
/// - no site after the first call has an implicit context await before
///   it. Such a site ends the group before the await and may start
///   another afterward: an await can suspend in the same IR block, moving
///   the context away from the compute offers' owning lane. Other waiting
///   calls are already refused by permission; and
/// - no member but the last is an addressed binding, because promoting one
///   reads the call's value at the definition site — between the hand-out
///   and the join, where the value does not exist yet; and
/// - no call member releases a place that overlaps a place a later site
///   borrows at entry or loads through during argument formation. These
///   sites include non-call statements, and the same check applies with
///   release and borrow reversed. These places and pair-local separation
///   answers come from the checker; a conflict ends the group before the
///   new site's argument formation, after earlier members have joined.
///   The new member can start another group, and disjoint written Box
///   references remain eligible together.
///
/// Each contiguous part retains the chain's every-ordered-pair proof.
/// Finally, already-proved adjacent pairs recover opportunities across a
/// greedy run boundary. A call belongs to at most one emitted group.
pub(super) fn select_overlaps(inputs: &OverlapInputs<'_>) -> Vec<IrOverlap> {
    if inputs.overlap != OverlapLowering::On {
        return Vec::new();
    }
    let Some(permissions) = inputs.permissions else {
        return Vec::new();
    };
    let mut overlaps = Vec::new();
    let mut claimed = HashSet::new();
    let finish = |members: &mut Vec<(IrValueId, &PermissionSite)>,
                  claimed: &mut HashSet<IrValueId>,
                  overlaps: &mut Vec<IrOverlap>| {
        let members = std::mem::take(members);
        if members.len() >= 2 {
            let members: Vec<_> = members.into_iter().map(|(value, _)| value).collect();
            claimed.extend(members.iter().copied());
            overlaps.push(IrOverlap { members });
        }
    };
    let runs = permissions
        .runs
        .iter()
        .map(|run| run.sites.iter().collect::<Vec<_>>());
    let pairs = permissions
        .pairs
        .iter()
        .filter(|pair| pair.verdict.is_eligible())
        .map(|pair| vec![&pair.first, &pair.second]);
    for sites in runs.chain(pairs) {
        let mut members = Vec::new();
        let mut home = None;
        for site in sites {
            if inputs.awaited_sites.contains(&site.statement) {
                finish(&mut members, &mut claimed, &mut overlaps);
                home = None;
            }
            // [PAR-1] judges every adjacent statement pair, so a run's
            // members include statements that are not calls. They add no
            // hand-out: their instructions remain in source position
            // inside the window. Keep the pending calls across them,
            // subject to the await and storage boundaries; the next call
            // still has to land in the group's block.
            let value = if let Some(call) = &site.call {
                let Some((block, value)) = inputs.call_results.get(call).copied() else {
                    finish(&mut members, &mut claimed, &mut overlaps);
                    home = None;
                    continue;
                };
                if claimed.contains(&value) {
                    finish(&mut members, &mut claimed, &mut overlaps);
                    home = None;
                    continue;
                }
                if home.is_some_and(|previous| previous != block) {
                    finish(&mut members, &mut claimed, &mut overlaps);
                }
                home = Some(block);
                Some(value)
            } else {
                None
            };
            let conflict = members.iter().find_map(|(_, previous)| {
                let pair = permissions.storage_pairs.iter().find(|pair| {
                    pair.first == previous.statement && pair.second == site.statement
                });
                match pair {
                    Some(pair) if pair.conflict.is_none() => None,
                    Some(pair) => Some(pair.ledger.clone()),
                    // Every call/later-site pair is recorded. If a
                    // new producer omits one, it cannot authorize overlap.
                    None => Some(format!(
                        "PAR actualization  {}  pair({}, {})  narrowed: unavailable pair-local storage evidence",
                        inputs.function_name, previous.callee_name, site.callee_name,
                    )),
                }
            });
            if let Some(line) = conflict {
                inputs.synthesis.borrow_mut().note_narrowing(line);
                finish(&mut members, &mut claimed, &mut overlaps);
            }
            let Some(value) = value else {
                continue;
            };
            let addressed = site
                .binding
                .is_some_and(|binding| inputs.addressed_bindings.contains(&binding));
            members.push((value, site));
            if addressed {
                // This member must be the group's last, so it ends it.
                finish(&mut members, &mut claimed, &mut overlaps);
                home = None;
            }
        }
        finish(&mut members, &mut claimed, &mut overlaps);
    }
    overlaps
}

/// The conditional call `statement` makes, when a body that is in an atomic
/// block or not, as `in_atomic` says, lowers it as a call of a guard
/// function under `overlap` and `permissions`: when the shared shape check
/// licenses evaluating its arguments before dispatch, and a permitted run or
/// eligible pair has it adjacent to another call. The permission table still
/// owns independence and waiting. Inside an atomic block the branch stays, so
/// the arm's ordinary lowering takes its units and binds their entries before
/// evaluating the call's arguments.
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
    overlap: OverlapLowering,
    function: u32,
    types: &[IrType],
    tag: u32,
) -> Result<u32, LoweringFailure> {
    let result_type = *context
        .function_results
        .get(function as usize)
        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
    let mut guard = IrBuilder::new(context, IrType::Unit, HashSet::new(), None, overlap, parent)?;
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

/// What one lowering of a checked program reads beside each function's body:
/// its physical functions, their symbols and the program-wide tables, shared
/// by today's lowering and the rewrites.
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

    /// Today's lowering of physical function `index`.
    pub(super) fn lower_function(&self, index: usize) -> Result<IrFunction, LoweringFailure> {
        let function = self.function(index)?;
        lower_function(
            function,
            index,
            &self.symbols[index],
            self.context(index)?,
            self.permissions(function),
            self.overlap,
        )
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
    // Interpret the ordinary view's order, independently of when another
    // checking view first interned a nominal identity.
    let mut erasure = vec![None; checked.data.nominals.len()];
    let mut families = std::collections::HashMap::new();
    for (ordinal, source) in checked.data.executable_nominals.iter().enumerate() {
        let family = checked.data.nominal_lowering_alias[source.0 as usize];
        let id = *families.entry(family).or_insert(IrNominalId(
            u32::try_from(ordinal).map_err(|_| LoweringFailure::CounterOverflow)?,
        ));
        erasure[source.0 as usize] = Some(id);
    }
    let (base_elements, base_element_map) = physical_types::base_elements(&checked.data, &erasure)?;
    let base_types = TypeLowering {
        nominals: &erasure,
        elements: &base_element_map,
    };
    let base_nominals = lower_nominals(base_types, &checked.data)?;
    let constants = lower_constants(base_types, &checked.data)?;
    let physical = specialize::PhysicalFunctions::build_from(&checked.data, roots)?;
    map_values::refuse_map_values(
        &checked.data,
        physical.variants.iter().map(|variant| variant.source),
    )?;
    let mut types = physical_types::PhysicalTypes::new(
        &checked.data,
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
            synthesis: &synthesis,
            lock_ledger_sources: &checked.data.lock_ledger_sources,
            target_ledger_sources: &checked.data.target_ledger_sources,
            wait_report_sources: &checked.data.wait_report_sources,
        },
    };
    let mut functions = lower(&setup)?;
    #[cfg(test)]
    let loop_candidate_constructions = synthesis.borrow().candidate_constructions;
    let (synthesized, mut actualization) = synthesis.into_inner().finish()?;
    functions.extend(synthesized);
    // Once every body and cleanup is complete, remove unobserved forwarding
    // and then merge each block parameter whose incoming edges all carry one
    // value into that value, before work estimates and backend storage
    // planning see the graph. This changes no source signature and adds or
    // removes no instruction; merging rewrites the operands that named a
    // removed parameter.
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
    for function in &mut functions {
        function.number_values();
    }
    let nominal_ceilings = nominals
        .iter()
        .map(|nominal| {
            prelude::layout_ceiling(&nominals, &elements, IrType::Nominal(nominal.id()))
                .ok_or(LoweringFailure::InvalidCheckedProgram)
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(IrProgram {
        nominal_ceilings,
        nominals,
        elements,
        constants,
        functions,
        actualization,
        sequential_compute_refusal,
        recursion_budget,
        #[cfg(test)]
        loop_candidate_constructions,
    })
}

/// What every builder of one lowering shares: the program-wide tables it reads
/// and the cell the synthesized halves of a [PAR-2] split are filed in.
///
/// These travel as one value because a chunk is built by a second builder
/// created inside the first, and a chunk containing another permitted loop
/// creates a third; passing the shared half by name keeps that recursion from
/// growing an argument list at every level.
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
    pub(super) synthesis: &'program SynthesisCell,
    pub(super) lock_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    pub(super) target_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    pub(super) wait_report_sources: &'program HashMap<NodePath, crate::SourceDescription>,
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
        | CheckedValue::Struct { .. } => Err(LoweringFailure::InvalidCheckedProgram),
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
) -> Result<Vec<IrNominal>, LoweringFailure> {
    let names = link_names(data.executable_nominals.iter().map(|id| {
        data.nominal_spellings
            .get(id.0 as usize)
            .and_then(Option::as_deref)
    }));
    data.executable_nominals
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
                CheckedNominalKind::Box {
                    referent, release, ..
                } => IrNominalKind::Box {
                    referent: lower_type(erasure, *referent)?,
                    release: lower_release_class(*release),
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
    permissions: Option<&'program FunctionPermissions>,
    overlap: OverlapLowering,
) -> Result<IrFunction, LoweringFailure> {
    let overlap = function_overlap(function, symbol, &context, overlap);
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
    // An uninhabited body must not be traversed even for storage planning.
    let addressed_bindings = if uninhabited || function.body.is_none() {
        std::collections::HashSet::new()
    } else {
        collect_addressed_bindings(function)
    };
    let result = *context
        .function_results
        .get(physical_index)
        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
    // The whole permission table of this function, and only when this
    // compilation asked for actualization: with none, a permitted loop lowers
    // exactly as it did before the split existed and no group is actualized.
    let mut builder = IrBuilder::new(
        context,
        result,
        addressed_bindings,
        permissions,
        overlap,
        symbol,
    )?;
    if overlap == OverlapLowering::On {
        builder.places = Some(std::rc::Rc::new(
            crate::semantic::CheckedPlaceMap::for_function(function),
        ));
    }
    builder
        .context_starts
        .clone_from(&function.waiting.context_starts);
    builder.context_awaits = function
        .waiting
        .context_awaits
        .iter()
        .map(|planned| (planned.statement.clone(), planned.before))
        .collect();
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
        if builder.bindings.insert(parameter.binding, value).is_some() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
    }
    if !uninhabited && function.body.as_deref().is_some_and(contains_tail_transfer) {
        let types = builder
            .parameters
            .iter()
            .map(|(_, ty)| *ty)
            .collect::<Vec<_>>();
        let arguments = builder.parameters.iter().map(|(value, _)| *value).collect();
        let (entry, parameters) = builder.new_block(&types)?;
        builder.terminate(IrTerminator::Jump {
            target: entry,
            arguments,
            drops: Vec::new(),
        })?;
        builder.current = Some(entry);
        builder.tail_entry = Some(entry);
        for (parameter, value) in function.parameters.iter().zip(parameters) {
            builder.bindings.insert(parameter.binding, value);
        }
    }
    // Promotion is in the body entry, so an addressed parameter receives its
    // new value on each checked self transfer, using the ordinary frame plan.
    if !compiler_owned {
        for parameter in &function.parameters {
            builder.promote_binding_if_needed(parameter.binding)?;
        }
    }
    if let Some(body) = &function.body {
        if uninhabited {
            builder.terminate(IrTerminator::Unreachable)?;
        } else {
            builder.lower_statements(body, None)?;
        }
    } else if compiler_owned {
        builder.lower_prelude_row(&function.name, function.prelude_element)?;
    } else {
        builder.blocks.clear();
        builder.current = None;
    }
    let overlaps = builder.overlaps();
    let mut lowered = builder.finish(symbol.to_owned(), overlaps, None)?;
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
/// same address path. Range and Run references retain their dedicated
/// nonowning descriptor representations [REF-1, REF-4, TYPE-9].
pub(super) fn lower_borrow_mode_type(
    mode: CheckedMode,
    ty: IrType,
    nominals: &[IrNominal],
) -> Result<IrType, LoweringFailure> {
    if mode == CheckedMode::Own || matches!(ty, IrType::Range { .. } | IrType::Run { .. }) {
        return Ok(ty);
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
    target: TargetLayout,
    /// The IR nominal and element each checked nominal and element lowers to.
    erasure: TypeLowering<'program>,
    physical_calls: &'program [(NodePath, u32)],
    nominals: &'program [IrNominal],
    elements: &'program [IrType],
    constants: &'program [IrGlobalConstant],
    checked_functions: &'program [crate::semantic::CheckedFunction],
    bindings: HashMap<BindingId, IrValueId>,
    parameters: Vec<(IrValueId, IrType)>,
    readonly_reference_parameters: Vec<IrValueId>,
    whole_read_reference_parameters: Vec<IrValueId>,
    whole_write_reference_parameters: Vec<IrValueId>,
    box_keeping_reference_parameters: Vec<IrValueId>,
    source_calls: Vec<IrSourceCall>,
    values: Vec<IrType>,
    blocks: Vec<BuildingBlock>,
    counted_ranges: Vec<crate::IrCountedRange>,
    current: Option<IrBlockId>,
    /// Parameterized body entry for a checked [FN-10] self transfer.
    tail_entry: Option<IrBlockId>,
    loops: Vec<LoopTarget>,
    result: IrType,
    addressed_bindings: std::collections::HashSet<BindingId>,
    /// Every physical function's result, indexed by its IR ordinal, so a
    /// call defines exactly the callee's declared result type — an address
    /// for a borrow of addressed content [REF-1, TYPE-7].
    function_results: &'program [IrType],
    /// For each statement holding exactly one named-function call in call
    /// position — a `let` right-hand side or a `match` scrutinee — the block
    /// the call's definition landed in and the value it defined. The
    /// permission table names its sites by call occurrence, which is the one
    /// identity every written call position has, so this is how a permitted
    /// group is found in the IR.
    call_results: HashMap<NodePath, (IrBlockId, IrValueId)>,
    /// Permission sites preceded by an implicit context await in this body.
    /// An await may suspend without changing the IR block, so these sites
    /// must start a fresh compute window even when their calls do not wait.
    awaited_sites: HashSet<NodePath>,
    /// The permission table of the source function this body belongs to: the
    /// [PAR-1] groups its statements may overlap and the [PAR-2] verdict of
    /// each of its counted loops.
    ///
    /// `None` when this compilation actualizes nothing, and inside a
    /// synthesized splitter, which has no source statement of its own — a
    /// splitter's overlap group is produced by the lowering that built it.
    /// A synthesized *chunk* carries the table, because its body is the loop's
    /// own statements and a pair inside them is permitted exactly as it was
    /// before the loop was split.
    permissions: Option<&'program FunctionPermissions>,
    /// Which subset of the pure permission judgment this compilation may
    /// actualize.
    overlap: OverlapLowering,
    /// Where a split's synthesized halves are filed, shared with every builder
    /// this one creates.
    synthesis: &'program SynthesisCell,
    /// The source function this body belongs to, for the actualization ledger.
    function_name: &'program str,
    /// [WAIT-3] the statements of this body that start a context. Empty in
    /// every synthesized function: a wrapper, chunk or splitter starts none.
    context_starts: Vec<NodePath>,
    /// [WAIT-3] for each bound spawn, how many statements after it
    /// its context is awaited, or `None` for its block's end.
    context_awaits: Vec<(NodePath, Option<u32>)>,
    /// The bound contexts started and not yet awaited, innermost block last.
    pending_contexts: Vec<contexts::PendingContext>,
    /// [SHARE-2] the atomic statements whose blocks enclose the statement
    /// being lowered, innermost last.
    atomics: Vec<atomic::AtomicRegion>,
    /// Source citations and developer lines recorded by atomic lowering.
    lock_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    target_ledger_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    wait_report_sources: &'program HashMap<NodePath, crate::SourceDescription>,
    lock_ledger: Vec<crate::SourceDescription>,
    /// Atomic entry roots whose completed statements permit concurrent readers.
    readonly_atomic_roots: std::collections::HashSet<BindingId>,
    /// Executing split contexts, including enclosing chunks' permissions.
    capture_write_contexts: Vec<split::CaptureWriteContext<'program>>,
    /// Indexed families, their current ranges, and source/private storage modes.
    indexed_roots: Vec<(crate::semantic::IndexedReduction, IrValueId, IrValueId)>,
    indexed_blocks: Vec<indexed::BlockBinding>,
    /// The checker's resolved origins, shared by this body and its chunks.
    places: Option<std::rc::Rc<crate::semantic::CheckedPlaceMap>>,
    indexed_block_families: Vec<crate::semantic::IndexedReduction>,
    /// How many frame records the function's atomic statements have
    /// numbered (compiler/waiting-contexts/state-locks).
    records: u32,
}

#[derive(Clone)]
struct GiveTarget {
    block: IrBlockId,
    result: IrType,
    carried_bindings: Vec<BindingId>,
    /// How many atomic statements enclose the value initializer; a `give`
    /// leaves every one deeper [SHARE-2].
    atomic_depth: usize,
}

impl<'program> IrBuilder<'program> {
    fn new(
        context: LoweringContext<'program>,
        result: IrType,
        addressed_bindings: std::collections::HashSet<BindingId>,
        permissions: Option<&'program FunctionPermissions>,
        overlap: OverlapLowering,
        function_name: &'program str,
    ) -> Result<Self, LoweringFailure> {
        let LoweringContext {
            target,
            erasure,
            physical_calls,
            nominals,
            elements,
            constants,
            checked_functions,
            function_results,
            synthesis,
            lock_ledger_sources,
            target_ledger_sources,
            wait_report_sources,
        } = context;
        let mut builder = Self {
            target,
            erasure,
            physical_calls,
            nominals,
            elements,
            constants,
            checked_functions,
            bindings: HashMap::new(),
            parameters: Vec::new(),
            readonly_reference_parameters: Vec::new(),
            whole_read_reference_parameters: Vec::new(),
            whole_write_reference_parameters: Vec::new(),
            box_keeping_reference_parameters: Vec::new(),
            source_calls: Vec::new(),
            values: Vec::new(),
            blocks: Vec::new(),
            counted_ranges: Vec::new(),
            current: None,
            tail_entry: None,
            loops: Vec::new(),
            result,
            addressed_bindings,
            function_results,
            call_results: HashMap::new(),
            awaited_sites: HashSet::new(),
            permissions,
            overlap,
            synthesis,
            function_name,
            context_starts: Vec::new(),
            context_awaits: Vec::new(),
            pending_contexts: Vec::new(),
            atomics: Vec::new(),
            lock_ledger_sources,
            target_ledger_sources,
            wait_report_sources,
            lock_ledger: Vec::new(),
            readonly_atomic_roots: std::collections::HashSet::new(),
            capture_write_contexts: Vec::new(),
            indexed_roots: Vec::new(),
            indexed_blocks: Vec::new(),
            places: None,
            indexed_block_families: Vec::new(),
            records: 0,
        };
        let (entry, parameters) = builder.new_block(&[])?;
        if !parameters.is_empty() {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        builder.current = Some(entry);
        Ok(builder)
    }

    /// One nominal's lowered identity: the IR nominal it lowers as.
    fn erased(&self, id: crate::NominalId) -> Result<IrNominalId, LoweringFailure> {
        crate::lowering::erased_nominal(self.erasure, id)
    }

    /// This builder's own shared half, for the builders it creates.
    const fn context(&self) -> LoweringContext<'program> {
        LoweringContext {
            target: self.target,
            erasure: self.erasure,
            physical_calls: self.physical_calls,
            nominals: self.nominals,
            elements: self.elements,
            constants: self.constants,
            checked_functions: self.checked_functions,
            function_results: self.function_results,
            synthesis: self.synthesis,
            lock_ledger_sources: self.lock_ledger_sources,
            target_ledger_sources: self.target_ledger_sources,
            wait_report_sources: self.wait_report_sources,
        }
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
            source_signature: None,
            source_calls: self.source_calls,
            lock_ledger: self.lock_ledger,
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
            counted_ranges: self.counted_ranges,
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

    /// The overlap groups this body can actualize ([`select_overlaps`]).
    fn overlaps(&self) -> Vec<IrOverlap> {
        select_overlaps(&OverlapInputs {
            overlap: self.overlap,
            permissions: self.permissions,
            awaited_sites: &self.awaited_sites,
            call_results: &self.call_results,
            addressed_bindings: &self.addressed_bindings,
            synthesis: self.synthesis,
            function_name: self.function_name,
        })
    }

    /// Records where a named-function call in call position landed,
    /// whatever written position it was in.
    ///
    /// The permission judgment reaches a call as a `let` right-hand side, as an
    /// expression statement, a conditional call, and a `match` scrutinee alike, and all are
    /// named by their call occurrence, so one recording serves them all. Which
    /// of them a group can keep also depends on the emitted storage shape:
    /// every member of a group must be defined in one block, and a scrutinee's
    /// own dispatch terminates its block, so a scrutinee call is only ever a
    /// group's last member.
    fn note_call_result(
        &mut self,
        expression: &CheckedExpression,
        value: IrValueId,
    ) -> Result<(), LoweringFailure> {
        let CheckedExpression::UserCall { call, .. } = expression else {
            return Ok(());
        };
        // The block the call's own definition landed in, which is the block
        // current after the arguments are lowered.
        let block = self.current.ok_or(LoweringFailure::InvalidCheckedProgram)?;
        self.call_results.insert(call.clone(), (block, value));
        Ok(())
    }

    /// Keep a permitted conditional member's call definition in its group's
    /// block, as a call of its guard function, where [`guarded_call`] admits
    /// it. An adjacent call member is a conservative pre-check: `overlaps`
    /// can still drop the group for unavailable results, different blocks,
    /// addressed bindings, or calls already claimed by another group, leaving
    /// the guard as an ordinary call.
    fn lower_conditional_call(
        &mut self,
        statement: &CheckedStatement,
    ) -> Result<bool, LoweringFailure> {
        let Some(conditional) =
            guarded_call(statement, self.overlap, !self.atomics.is_empty(), self.permissions)
        else {
            return Ok(false);
        };
        let CheckedExpression::UserCall { arguments, .. } = conditional.value else {
            return Err(LoweringFailure::InvalidCheckedProgram);
        };
        let function = self
            .physical_calls
            .iter()
            .find_map(|(site, target)| (site == conditional.site).then_some(*target))
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let condition = self.expression(conditional.scrutinee)?;
        let mut values = vec![condition];
        for (position, argument) in arguments.iter().enumerate() {
            let value = self.expression(argument)?;
            values.push(self.indexed_call_argument(conditional.site, position, value)?);
        }
        let types = values
            .iter()
            .map(|value| self.values[value.index()])
            .collect::<Vec<_>>();
        let ordinal = guard_function(
            self.context(),
            self.function_name,
            self.overlap,
            function,
            &types,
            conditional.tag,
        )?;
        let result = self.define(
            IrType::Unit,
            IrOperation::Call {
                function: ordinal,
                arguments: values,
            },
        )?;
        self.note_call_result(conditional.value, result)?;
        Ok(true)
    }

    fn lower_statements(
        &mut self,
        statements: &[CheckedStatement],
        give_target: Option<GiveTarget>,
    ) -> Result<(), LoweringFailure> {
        let outer_pending = self.pending_contexts.len();
        for (index, statement) in statements.iter().enumerate() {
            if self.current.is_none() {
                return Err(LoweringFailure::InvalidCheckedProgram);
            }
            let pending = self.pending_contexts.len();
            self.await_contexts_before(outer_pending, index)?;
            if self.pending_contexts.len() < pending {
                self.note_awaited_site(statement);
            }
            // [SHARE-3] inside an atomic block, the units the statement
            // reaches are taken before it runs.
            if !self.atomics.is_empty() {
                self.take_units_for(statement)?;
            }
            match statement {
                // [WAIT-3] a bound spawn: its call runs as a context
                // and its binding is defined where the plan awaits it.
                CheckedStatement::Let {
                    node_path,
                    binding,
                    value: expression,
                } if self.starts_context(node_path) => {
                    self.start_bound_context(node_path, *binding, expression, index)?;
                }
                CheckedStatement::Let {
                    binding,
                    value: expression,
                    ..
                } => {
                    let value = self.expression(expression)?;
                    self.note_call_result(expression, value)?;
                    if self.bindings.insert(*binding, value).is_some() {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    }
                    self.promote_binding_if_needed(*binding)?;
                }
                CheckedStatement::PropagateLet {
                    binding,
                    scrutinee,
                    result_nominal,
                    return_nominal,
                    ok_type,
                    error_type,
                    error_drops,
                    context,
                    ..
                } => self.lower_propagate(
                    *binding,
                    scrutinee,
                    *result_nominal,
                    *return_nominal,
                    *ok_type,
                    *error_type,
                    error_drops,
                    context,
                )?,
                // [GRAM-4, CALL-4] one evaluation of the call, then one
                // projection per result ordinal in written order. The
                // callable hands back one value of its result-list nominal
                // and the ordinals are its fields, so this is the ordinary
                // struct projection every other field read uses.
                CheckedStatement::DestructuringLet {
                    bindings,
                    covered,
                    nominal,
                    value: expression,
                    ..
                } => {
                    let aggregate = self.expression(expression)?;
                    self.note_call_result(expression, aggregate)?;
                    let erased = self.erased(*nominal)?;
                    if self.value_type(aggregate)? != IrType::Nominal(erased) {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    }
                    // S39 a cell's one binder is its referent, loaded out
                    // while the cell's own storage is released.
                    if let Some(IrNominalKind::Box { .. }) =
                        self.nominals.get(erased.index()).map(IrNominal::kind)
                    {
                        let [(binding, ty, _)] = bindings.as_slice() else {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        };
                        let referent = lower_type(self.erasure, *ty)?;
                        let value = self.define(
                            referent,
                            IrOperation::BoxTake {
                                nominal: erased,
                                value: aggregate,
                            },
                        )?;
                        if self.bindings.insert(*binding, value).is_some() {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        }
                        self.promote_binding_if_needed(*binding)?;
                        continue;
                    }
                    // [WIN-3, STOR-3] every field a final `..` covers takes
                    // its compiler-derived release here, before the binders
                    // read the fields the statement names: the statement is
                    // the point at which the owner ceases to exist.
                    let mut lowered = Vec::with_capacity(covered.len());
                    for drop in covered {
                        lowered.push(self.lower_projected_drop(aggregate, drop)?);
                    }
                    self.append_drops(lowered)?;
                    for (binding, ty, field) in bindings {
                        let value = self.project_struct_path(aggregate, &[*field], true)?;
                        if self.value_type(value)? != lower_type(self.erasure, *ty)? {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        }
                        if self.bindings.insert(*binding, value).is_some() {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        }
                        self.promote_binding_if_needed(*binding)?;
                    }
                }
                CheckedStatement::Set {
                    target,
                    value,
                    displaces_live_value,
                    ..
                } => {
                    self.set(target, value, *displaces_live_value)?;
                }
                // A discarded result has no use, so the call may be handed out
                // exactly as a `let` binding it may.
                CheckedStatement::Evaluate {
                    node_path,
                    value: expression,
                } if self.starts_context(node_path) => {
                    self.start_context(expression, &[])?;
                }
                CheckedStatement::DropExpression {
                    node_path,
                    value: expression,
                    drops,
                } if self.starts_context(node_path) => {
                    self.start_context(expression, drops)?;
                }
                CheckedStatement::Evaluate {
                    value: expression, ..
                } => {
                    let value = self.expression(expression)?;
                    self.note_call_result(expression, value)?;
                }
                // The release reads the call's value at its definition, which
                // would lie between a hand-out and its join, so this call is
                // not recorded: its unavailable result ends any group through
                // it. Admitting it as a group's last member, as an addressed
                // binding is, remains a deferred opportunity (status board
                // item coord-wfbl-03-36).
                CheckedStatement::DropExpression {
                    value: expression,
                    drops,
                    ..
                } => {
                    let value = self.expression(expression)?;
                    let mut lowered = Vec::with_capacity(drops.len());
                    for drop in drops {
                        lowered.push(self.lower_projected_drop(value, drop)?);
                    }
                    self.append_drops(lowered)?;
                }
                // PRF-1 proof statements have already contributed their
                // checked fact to semantic flow. They have no runtime value,
                // effect, branch, or instruction.
                CheckedStatement::Proof(_) => {}
                CheckedStatement::Return {
                    node_path, value, drops,
                } => {
                    if let CheckedExpression::UserCall {
                        tail_transfer: true,
                        arguments,
                        ..
                    } = value
                    {
                        let arguments = arguments
                            .iter()
                            .map(|argument| self.expression(argument))
                            .collect::<Result<Vec<_>, _>>()?;
                        let drops = self.lower_drops(drops)?;
                        let target = self
                            .tail_entry
                            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                        // A self transfer replaces this activation, which is
                        // an exit [WAIT-3, SHARE-2].
                        self.leave_atomics(0)?;
                        self.join_contexts(node_path)?;
                        self.terminate(IrTerminator::Jump {
                            target,
                            arguments,
                            drops,
                        })?;
                        continue;
                    }
                    let value = self.expression(value)?;
                    let drops = self.lower_drops(drops)?;
                    // The objects are unlocked before the join, so a context
                    // this activation waits for can reach them [SHARE-2].
                    self.leave_atomics(0)?;
                    self.join_contexts(node_path)?;
                    self.terminate(IrTerminator::Return { value, drops })?;
                }
                CheckedStatement::Give { value, drops, .. } => {
                    let target = give_target
                        .as_ref()
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    let value = self.expression(value)?;
                    if self.value_type(value)? != target.result {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    }
                    let mut arguments = Vec::with_capacity(1 + target.carried_bindings.len());
                    arguments.push(value);
                    arguments.extend(self.binding_values(&target.carried_bindings)?);
                    let drops = self.lower_drops(drops)?;
                    self.leave_atomics(target.atomic_depth)?;
                    self.terminate(IrTerminator::Jump {
                        target: target.block,
                        arguments,
                        drops,
                    })?;
                }
                CheckedStatement::Loop {
                    id,
                    body,
                    backedge_drops,
                    continues,
                    ..
                } => self.lower_loop(*id, body, backedge_drops, *continues, give_target.clone())?,
                CheckedStatement::CountedRange {
                    id,
                    node_path,
                    binder,
                    lower,
                    upper,
                    // Source proof metadata has no runtime representation.
                    // The semantic checker must accept or reject it before
                    // lowering starts; this pattern deliberately erases it.
                    invariants: _,
                    body,
                    backedge_drops,
                } => self.lower_counted_range(
                    *id,
                    node_path,
                    *binder,
                    lower,
                    upper,
                    body,
                    backedge_drops,
                    give_target.clone(),
                )?,
                CheckedStatement::Continue { target, drops, .. } => {
                    let position = self
                        .loops
                        .iter()
                        .rposition(|candidate| candidate.id == *target)
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    let target = self.loops[position].clone();
                    let block = match target.backedge {
                        Some((block, _)) => block,
                        None => {
                            let update = self.new_block(&target.backedge_types)?;
                            let block = update.0;
                            self.loops[position].backedge = Some(update);
                            block
                        }
                    };
                    let mut arguments = self.binding_values(&target.carried_bindings)?;
                    arguments.extend(target.captures);
                    let drops = self.lower_drops(drops)?;
                    self.leave_atomics(target.atomic_depth)?;
                    self.terminate(IrTerminator::Jump {
                        target: block,
                        arguments,
                        drops,
                    })?;
                }
                CheckedStatement::Break { target, drops, .. } => {
                    let target = self
                        .loops
                        .iter()
                        .rev()
                        .find(|candidate| candidate.id == *target)
                        .cloned()
                        .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    let arguments = self.binding_values(&target.carried_bindings)?;
                    let drops = self.lower_drops(drops)?;
                    self.leave_atomics(target.atomic_depth)?;
                    self.terminate(IrTerminator::Jump {
                        target: target.block,
                        arguments,
                        drops,
                    })?;
                }
                CheckedStatement::Atomic {
                    node_path,
                    targets,
                    guard,
                    body,
                    fallthrough_drops,
                    ..
                } => self.lower_atomic(
                    node_path,
                    targets,
                    guard.as_deref(),
                    body,
                    fallthrough_drops,
                    give_target.clone(),
                )?,
                CheckedStatement::Match {
                    scrutinee,
                    match_type,
                    arms,
                    continues,
                    ..
                } => {
                    if !self.lower_conditional_call(statement)? {
                        self.lower_match(
                            scrutinee,
                            *match_type,
                            arms,
                            *continues,
                            None,
                            give_target.clone(),
                        )?;
                    }
                }
                CheckedStatement::ValueMatchLet {
                    binding,
                    result_type,
                    result_mode,
                    result_range_element,
                    scrutinee,
                    match_type,
                    arms,
                    continues,
                    ..
                } => {
                    // [REF-1, REF-4] a binder every arm of which delivers a
                    // reference is a reference variable. An addressed join
                    // carries the selected address; a range join carries the
                    // selected pointer and count. Neither has the by-value
                    // representation of its written referent type.
                    let result = if *result_mode == CheckedMode::Run {
                        IrType::Run {
                            element: lower_element(
                                self.erasure,
                                result_range_element
                                    .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                            )?,
                        }
                    } else if *result_mode == CheckedMode::Range {
                        IrType::Range {
                            element: lower_element(
                                self.erasure,
                                result_range_element
                                    .ok_or(LoweringFailure::InvalidCheckedProgram)?,
                            )?,
                        }
                    } else {
                        if result_range_element.is_some() {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        }
                        lower_borrow_mode_type(
                            *result_mode,
                            lower_type(self.erasure, *result_type)?,
                            self.nominals,
                        )?
                    };
                    self.lower_match(
                        scrutinee,
                        *match_type,
                        arms,
                        *continues,
                        Some((*binding, result)),
                        give_target.clone(),
                    )?;
                    if self.current.is_some() {
                        self.promote_binding_if_needed(*binding)?;
                    }
                }
            }
        }
        // [WAIT-3] a context no later statement of its block used is joined
        // at the block's end, before the block's releases and its successor.
        if self.current.is_some() {
            self.await_contexts_at_block_end(outer_pending)?;
        }
        self.pending_contexts.truncate(outer_pending);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match(
        &mut self,
        scrutinee: &CheckedExpression,
        match_type: CheckedMatchType,
        arms: &[CheckedMatchArm],
        continues: bool,
        value_binding: Option<(BindingId, IrType)>,
        outer_give_target: Option<GiveTarget>,
    ) -> Result<(), LoweringFailure> {
        let scrutinee_expression = scrutinee;
        let borrowed_payloads = arms
            .iter()
            .flat_map(|arm| &arm.binders)
            .any(|binder| binder.mode != CheckedMode::Own);
        let (scrutinee, borrowed_address) = if borrowed_payloads {
            let address = self.lower_borrowed_place_address(scrutinee_expression)?;
            self.note_call_result(scrutinee_expression, address)?;
            (self.load_storage_value(address)?, Some(address))
        } else {
            let value = self.expression(scrutinee_expression)?;
            self.note_call_result(scrutinee_expression, value)?;
            (value, None)
        };
        self.lower_match_from_value(
            scrutinee,
            borrowed_address,
            match_type,
            arms,
            continues,
            value_binding,
            outer_give_target,
        )?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_match_from_value(
        &mut self,
        scrutinee: IrValueId,
        borrowed_address: Option<IrValueId>,
        match_type: CheckedMatchType,
        arms: &[CheckedMatchArm],
        continues: bool,
        value_binding: Option<(BindingId, IrType)>,
        outer_give_target: Option<GiveTarget>,
    ) -> Result<(), LoweringFailure> {
        let base_bindings = self.bindings.clone();
        let mut carried_bindings = base_bindings.keys().copied().collect::<Vec<_>>();
        carried_bindings.sort_by_key(|binding| binding.0);
        let join = if continues {
            let mut parameter_types =
                Vec::with_capacity(carried_bindings.len() + usize::from(value_binding.is_some()));
            if let Some((_, ty)) = value_binding {
                parameter_types.push(ty);
            }
            for binding in &carried_bindings {
                let value = base_bindings
                    .get(binding)
                    .copied()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                parameter_types.push(self.value_type(value)?);
            }
            let (block, parameters) = self.new_block(&parameter_types)?;
            Some((block, parameters))
        } else {
            None
        };
        let mut arm_blocks = Vec::with_capacity(arms.len());
        for _ in arms {
            arm_blocks.push(self.new_block(&[])?.0);
        }
        let terminator = match match_type {
            CheckedMatchType::Enum(enum_type) => IrTerminator::Match {
                scrutinee,
                enum_type: crate::lowering::lower_enum_type(self.erasure, enum_type)?,
                targets: arms
                    .iter()
                    .zip(&arm_blocks)
                    .map(|(arm, block)| {
                        let CheckedMatchSelection::Variant(tag) = arm.selection else {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        };
                        Ok(IrMatchTarget { tag, block: *block })
                    })
                    .collect::<Result<_, _>>()?,
            },
            CheckedMatchType::Integer(_) => {
                let mut targets = Vec::with_capacity(arms.len());
                let mut default = None;
                for (arm, block) in arms.iter().zip(&arm_blocks) {
                    match arm.selection {
                        CheckedMatchSelection::Integer(value) => {
                            targets.push(IrIntegerMatchTarget {
                                value,
                                block: *block,
                            });
                        }
                        CheckedMatchSelection::Else => default = Some(*block),
                        CheckedMatchSelection::Variant(_) => {
                            return Err(LoweringFailure::InvalidCheckedProgram);
                        }
                    }
                }
                IrTerminator::IntegerMatch {
                    scrutinee,
                    targets,
                    default,
                }
            }
        };
        self.terminate(terminator)?;
        for (arm, block) in arms.iter().zip(arm_blocks) {
            self.current = Some(block);
            self.bindings = base_bindings.clone();
            // [GRAM-10, WIN-3, STOR-3] an own-place arm's covered payloads
            // take their release on entry, before its binders read the
            // fields it names: the match is the point at which the scrutinee
            // ceases to exist.
            if !arm.covered.is_empty() {
                let CheckedMatchType::Enum(CheckedEnumType::Nominal(nominal)) = match_type else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let nominal = self.erased(nominal)?;
                let mut releases = Vec::with_capacity(arm.covered.len());
                for drop in &arm.covered {
                    let [field] = drop.fields.as_slice() else {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    };
                    let ty = lower_type(self.erasure, drop.ty)?;
                    let payload = self.define(
                        ty,
                        IrOperation::ProjectVariant {
                            aggregate: scrutinee,
                            nominal,
                            variant: match arm.selection {
                                CheckedMatchSelection::Variant(tag) => tag,
                                _ => return Err(LoweringFailure::InvalidCheckedProgram),
                            },
                            field: *field,
                        },
                    )?;
                    releases.push(self.lower_drop_subject(payload, &[], ty)?);
                }
                self.append_drops(releases)?;
            }
            for binder in &arm.binders {
                let CheckedMatchType::Enum(CheckedEnumType::Nominal(nominal)) = match_type else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let nominal = self.erased(nominal)?;
                let binder_ty = lower_type(self.erasure, binder.ty)?;
                let value = if binder.mode == CheckedMode::Own {
                    self.define(
                        binder_ty,
                        IrOperation::ProjectVariant {
                            aggregate: scrutinee,
                            nominal,
                            variant: match arm.selection {
                                CheckedMatchSelection::Variant(tag) => tag,
                                _ => return Err(LoweringFailure::InvalidCheckedProgram),
                            },
                            field: binder.field,
                        },
                    )?
                } else {
                    let address = borrowed_address.ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    let referent =
                        IrAddressed::of(binder_ty).ok_or(LoweringFailure::InvalidCheckedProgram)?;
                    let address = self.define(
                        IrType::Address(referent),
                        IrOperation::ProjectAddress {
                            address,
                            projection: IrPlaceStep::EnumVariant {
                                nominal,
                                variant: match arm.selection {
                                    CheckedMatchSelection::Variant(tag) => tag,
                                    _ => return Err(LoweringFailure::InvalidCheckedProgram),
                                },
                                field: binder.field,
                            },
                        },
                    )?;
                    let representation =
                        lower_borrow_mode_type(binder.mode, binder_ty, self.nominals)?;
                    if representation == IrType::Address(referent) {
                        address
                    } else if representation == binder_ty {
                        self.load_storage_value(address)?
                    } else {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    }
                };
                if self.bindings.insert(binder.binding, value).is_some() {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                // An own binder is promoted into storage when it is addressed.
                // A borrowed binder that carries its field's address leaves
                // the addressed set here, so that passing it on after a read
                // or a write through it passes that address, not a load.
                if binder.mode == CheckedMode::Own
                    || matches!(self.value_type(value)?, IrType::Address(_))
                {
                    self.promote_binding_if_needed(binder.binding)?;
                }
            }
            let arm_give_target = match value_binding {
                Some((_, ty)) => join.as_ref().map(|(block, _)| GiveTarget {
                    block: *block,
                    result: ty,
                    carried_bindings: carried_bindings.clone(),
                    atomic_depth: self.atomic_depth(),
                }),
                None => outer_give_target.clone(),
            };
            self.lower_statements(&arm.body, arm_give_target)?;
            if self.current.is_some() {
                let Some((join, _)) = &join else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                if value_binding.is_some() {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                let drops = self.lower_drops(&arm.fallthrough_drops)?;
                let arguments = self.binding_values(&carried_bindings)?;
                self.terminate(IrTerminator::Jump {
                    target: *join,
                    arguments,
                    drops,
                })?;
            }
        }
        self.bindings = base_bindings;
        if let Some((join, parameters)) = join {
            self.current = Some(join);
            let carried_start = usize::from(value_binding.is_some());
            if parameters.len() != carried_start + carried_bindings.len() {
                return Err(LoweringFailure::InvalidCheckedProgram);
            }
            for (binding, value) in carried_bindings.iter().zip(&parameters[carried_start..]) {
                if self.bindings.insert(*binding, *value).is_none() {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
            }
            if let Some((binding, _)) = value_binding {
                let value = *parameters
                    .first()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                if self.bindings.insert(binding, value).is_some() {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
            }
        } else {
            self.current = None;
        }
        Ok(())
    }

    fn expression(&mut self, expression: &CheckedExpression) -> Result<IrValueId, LoweringFailure> {
        match expression {
            CheckedExpression::Binding { binding, ty, .. } => {
                let value = self
                    .bindings
                    .get(binding)
                    .copied()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                let expected = lower_type(self.erasure, *ty)?;
                let actual = self.value_type(value)?;
                let value = if self.addressed_bindings.contains(binding) {
                    self.load_storage_value(value)?
                } else {
                    value
                };
                // [REF-4, TYPE-8] a range reference read bare delivers its
                // own pointer-and-count descriptor; `&[T]` is a reference
                // kind and not a type, so the checked type beside it is the
                // element type the range names.
                if self.value_type(value)? != expected
                    && !matches!(
                        (actual, expected),
                        (IrType::Address(referent), _) if referent.ty() == expected
                    )
                    && !matches!(actual, IrType::Range { element } | IrType::Run { element } if self.element_type(element)? == expected)
                {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                Ok(value)
            }
            CheckedExpression::Constant(value) => {
                let ty = lower_type(self.erasure, value.ty())?;
                let constant = lower_scalar_constant(value)?;
                self.define(ty, IrOperation::Constant(constant))
            }
            CheckedExpression::NamedConstant {
                constant, value, ..
            } => {
                if matches!(
                    value,
                    CheckedValue::Array { .. } | CheckedValue::Struct { .. }
                ) {
                    // [CONST-2, OWN-1] load a value snapshot from the static,
                    // so stores to its destination never target the static.
                    let address = self.lower_place_address_access(
                        &crate::semantic::CheckedContainerRoot {
                            root: crate::semantic::CheckedPlaceRoot::Constant(*constant),
                            path: Vec::new(),
                            ty: value.ty(),
                            proof_base: None,
                        },
                        false,
                    )?;
                    return self.load_storage_value(address);
                }
                let ty = lower_type(self.erasure, value.ty())?;
                let constant = lower_scalar_constant(value)?;
                self.define(ty, IrOperation::Constant(constant))
            }
            CheckedExpression::UserCall {
                call,
                arguments,
                result_borrow,
                ..
            } => {
                let function = self
                    .physical_calls
                    .iter()
                    .find_map(|(site, target)| (site == call).then_some(*target))
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                let source_arguments = arguments.iter().map(lower_source_argument).collect();
                let arguments = arguments
                    .iter()
                    .enumerate()
                    .map(|(position, argument)| {
                        let value = self.expression(argument)?;
                        self.indexed_call_argument(call, position, value)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                // The definition takes the callee's declared IR result, which
                // carries the result mode: a borrow-returning callee delivers
                // an address, not a referent value [REF-1, TYPE-7].
                let result = *self
                    .function_results
                    .get(function as usize)
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                let result = self.define(
                    result,
                    IrOperation::Call {
                        function,
                        arguments,
                    },
                )?;
                self.source_calls.push(IrSourceCall {
                    result,
                    arguments: source_arguments,
                    returned_borrow_argument: result_borrow.as_ref().map(|borrow| borrow.argument),
                });
                Ok(result)
            }
            CheckedExpression::IntegerOperation {
                operation,
                operand_type,
                arguments,
                ..
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.expression(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.define(
                    lower_type(self.erasure, expression.ty())?,
                    IrOperation::Integer {
                        operation: (*operation).into(),
                        operand_type: lower_type(self.erasure, *operand_type)?,
                        arguments,
                    },
                )
            }
            CheckedExpression::FloatOperation {
                operation,
                operand_type,
                arguments,
                ..
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.expression(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.define(
                    lower_type(self.erasure, expression.ty())?,
                    IrOperation::Float {
                        operation: (*operation).into(),
                        operand_type: lower_type(self.erasure, *operand_type)?,
                        arguments,
                    },
                )
            }
            CheckedExpression::NumericConversion {
                mode,
                source,
                destination,
                value,
                ..
            } => {
                let value = self.expression(value)?;
                self.define(
                    lower_type(self.erasure, expression.ty())?,
                    IrOperation::NumericConversion {
                        mode: (*mode).into(),
                        source_type: lower_numeric_type(*source)?,
                        destination_type: lower_numeric_type(*destination)?,
                        value,
                    },
                )
            }
            CheckedExpression::Reinterpret {
                source,
                destination,
                value,
                ..
            } => {
                let value = self.expression(value)?;
                self.define(
                    lower_numeric_type(*destination)?,
                    IrOperation::Reinterpret {
                        source_type: lower_numeric_type(*source)?,
                        destination_type: lower_numeric_type(*destination)?,
                        value,
                    },
                )
            }
            CheckedExpression::BooleanOperation {
                operation,
                arguments,
                ..
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.expression(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.define(
                    IrType::Bool,
                    IrOperation::Boolean {
                        operation: (*operation).into(),
                        arguments,
                    },
                )
            }
            CheckedExpression::ValueEquality {
                equal,
                operand_type,
                arguments,
                ..
            } => {
                let [left, right] = arguments.as_slice() else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let left = self.expression(left)?;
                let right = self.expression(right)?;
                self.define(
                    IrType::Bool,
                    IrOperation::ValueEquality {
                        equal: *equal,
                        operand_type: lower_type(self.erasure, *operand_type)?,
                        arguments: [left, right],
                    },
                )
            }
            CheckedExpression::ArrayMeasure {
                measure,
                root,
                length,
            } => {
                if let Some(constant) = fixed_measure(*measure, MeasuredKind::ConstantArray) {
                    return self.lower_fixed_measure(constant);
                }
                let (_, ty) = self.array_root(root)?;
                let IrType::Array { length: actual, .. } = ty else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let length = length
                    .value()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                if actual != length {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                self.define(
                    IrType::Integer {
                        width: 64,
                        signed: false,
                    },
                    IrOperation::Constant(IrConstant::Integer {
                        ty: IrType::Integer {
                            width: 64,
                            signed: false,
                        },
                        bits: length,
                    }),
                )
            }
            CheckedExpression::ArrayIndex {
                root,
                element_type,
                length,
                offset,
                target_domain,
                ..
            } => {
                if let CheckedArrayRoot::Binding { binding, fields } = root {
                    let path = fields
                        .iter()
                        .copied()
                        .map(crate::semantic::CheckedPlaceStep::Field)
                        .collect::<Vec<_>>();
                    if let Some(family) = self.indexed_family(
                        crate::semantic::CheckedPlaceRoot::Binding(*binding),
                        &path,
                        &[],
                    ) {
                        let offset = self.expression(offset)?;
                        let address =
                            self.indexed_address(family, offset, (*target_domain).into())?;
                        return self.load_storage_value(address);
                    }
                }
                let (root, ty) = self.array_root(root)?;
                let IrType::Array {
                    element,
                    length: actual,
                } = ty
                else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                let length = length
                    .value()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                if self.element_type(element)? != lower_type(self.erasure, *element_type)?
                    || actual != length
                {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                let offset = self.expression(offset)?;
                if self.value_type(offset)?
                    != (IrType::Integer {
                        width: 64,
                        signed: false,
                    })
                {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                self.define(
                    self.element_type(element)?,
                    IrOperation::ArrayIndex {
                        root,
                        offset,
                        target_domain: (*target_domain).into(),
                    },
                )
            }
            CheckedExpression::BufferMeasure { measure, root } => {
                match fixed_measure(*measure, MeasuredKind::RuntimeArray) {
                    Some(constant) => self.lower_fixed_measure(constant),
                    None => self.lower_buffer_length(root),
                }
            }
            CheckedExpression::ContainerMeasure { measure, root } => {
                self.lower_container_measure(*measure, root)
            }
            CheckedExpression::RangeElementMeasure { measure, place, .. } => {
                self.lower_range_element_measure(*measure, place)
            }
            CheckedExpression::ReadStorage { root, .. } => {
                let address = self.lower_place_address_access(root, false)?;
                self.load_storage_value(address)
            }
            CheckedExpression::BufferIndex {
                root,
                offset,
                target_domain,
                ..
            } => self.lower_buffer_index(root, offset, *target_domain),
            // [REF-4] the range reference: its formation, its one measure,
            // and one discharged element read.
            CheckedExpression::RangeOf {
                source,
                element,
                start,
                end,
                ..
            } => self.lower_range_of(source, start, end, *element),
            CheckedExpression::BorrowSegment {
                root,
                segment,
                element,
                ..
            } => self.lower_segment_borrow(root, segment, *element),
            CheckedExpression::RangeMeasure { measure, root } => {
                match fixed_measure(*measure, MeasuredKind::Range) {
                    Some(constant) => self.lower_fixed_measure(constant),
                    None => self.lower_range_measure(root),
                }
            }
            CheckedExpression::RangeIndex { place, .. } => {
                self.lower_range_index(&place.root, &place.offset, &place.path, place.target_domain)
            }
            CheckedExpression::BorrowRangeIndex { place, .. } => self.lower_range_address(
                &place.root,
                &place.offset,
                &place.path,
                place.target_domain,
            ),
            CheckedExpression::BoxDeref { nominal, value, .. } => {
                let value = self.expression(value)?;
                let nominal = self.erased(*nominal)?;
                let IrNominalKind::Box { referent, .. } = self
                    .nominals
                    .get(nominal.index())
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?
                    .kind
                else {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                };
                self.define(referent, IrOperation::BoxDeref { nominal, value })
            }
            // [TYPE-9, WIN-3] load the selected value before releasing any
            // enclosing cell or residual field of the consumed root.
            CheckedExpression::BoxTake {
                binding,
                path,
                cleanup,
                referent,
                ..
            } => {
                let root = self
                    .bindings
                    .get(binding)
                    .copied()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                if !matches!(self.value_type(root)?, IrType::Address(_)) {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                let address = self.project_address_path(root, path)?;
                let selected = self.load_storage_value(address)?;
                if self.value_type(selected)? != lower_type(self.erasure, *referent)? {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                for action in cleanup {
                    match action {
                        crate::semantic::CheckedOwnedTakeCleanup::Drop { path, ty } => {
                            let address = self.project_address_path(root, path)?;
                            let IrType::Address(actual) = self.value_type(address)? else {
                                return Err(LoweringFailure::InvalidCheckedProgram);
                            };
                            let ty = lower_type(self.erasure, *ty)?;
                            if actual.ty() != ty {
                                return Err(LoweringFailure::InvalidCheckedProgram);
                            }
                            self.append_drops(vec![IrDrop {
                                subject: IrDropSubject::Place(address),
                                ty,
                            }])?;
                        }
                        crate::semantic::CheckedOwnedTakeCleanup::BoxShell {
                            path,
                            nominal,
                            referent,
                        } => {
                            let address = self.project_address_path(root, path)?;
                            let owner = self.load_storage_value(address)?;
                            let nominal = self.erased(*nominal)?;
                            let _ = lower_type(self.erasure, *referent)?;
                            self.define(
                                IrType::Unit,
                                IrOperation::CellFree {
                                    nominal,
                                    value: owner,
                                },
                            )?;
                        }
                    }
                }
                Ok(selected)
            }
            CheckedExpression::BorrowAddressed {
                root,
                writable,
                write_places,
                ..
            } => {
                let write = self.borrow_may_write(*writable, write_places);
                self.lower_place_address_access(root, write)
            }
            CheckedExpression::DerefAddressed { binding, ty, .. } => {
                let value = self.binding_value(*binding)?;
                if self.value_type(value)? != lower_type(self.erasure, *ty)? {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                Ok(value)
            }
            CheckedExpression::ConstructStruct {
                nominal, fields, ..
            } => {
                let fields = fields
                    .iter()
                    .map(|field| self.expression(field))
                    .collect::<Result<Vec<_>, _>>()?;
                let nominal = self.erased(*nominal)?;
                self.define(
                    IrType::Nominal(nominal),
                    IrOperation::ConstructStruct { nominal, fields },
                )
            }
            CheckedExpression::ConstructEnum {
                nominal,
                variant,
                fields,
                ..
            } => {
                let fields = fields
                    .iter()
                    .map(|field| self.expression(field))
                    .collect::<Result<Vec<_>, _>>()?;
                let nominal = self.erased(*nominal)?;
                self.define(
                    IrType::Nominal(nominal),
                    IrOperation::ConstructEnum {
                        nominal,
                        variant: *variant,
                        fields,
                    },
                )
            }
            CheckedExpression::Project {
                binding,
                fields,
                ty,
                consume_root,
                residual_drops,
                ..
            } => {
                if self.bindings.get(binding).copied().is_some_and(|storage| {
                    matches!(self.value_type(storage), Ok(IrType::Address(_)))
                }) && !consume_root
                    && residual_drops.is_empty()
                {
                    let path = fields
                        .iter()
                        .copied()
                        .map(crate::semantic::CheckedPlaceStep::Field)
                        .collect();
                    let root = crate::semantic::CheckedContainerRoot {
                        root: crate::semantic::CheckedPlaceRoot::Binding(*binding),
                        path,
                        ty: *ty,
                        proof_base: None,
                    };
                    let address = self.lower_place_address_access(&root, false)?;
                    return self.load_storage_value(address);
                }
                let root = self.binding_value(*binding)?;
                let mut lowered_drops = Vec::with_capacity(residual_drops.len());
                for drop in residual_drops {
                    lowered_drops.push(self.lower_projected_drop(root, drop)?);
                }
                let value = self.project_struct_path(root, fields, *consume_root)?;
                if self.value_type(value)? != lower_type(self.erasure, *ty)? {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                self.append_drops(lowered_drops)?;
                Ok(value)
            }
            CheckedExpression::ProjectValue {
                value,
                nominal,
                field,
                ty,
                ..
            } => {
                // A field read through a reference loads that field alone. A
                // copy of the whole referent made to project one field stays
                // a copy of every byte once the referent is large: firn's
                // 280-byte client was copied whole six times inside one
                // atomic statement's block to read single fields.
                if self.behind_reference(value)? {
                    let address = self.lower_borrowed_place_address(expression)?;
                    let field_value = self.load_storage_value(address)?;
                    if self.value_type(field_value)? != lower_type(self.erasure, *ty)? {
                        return Err(LoweringFailure::InvalidCheckedProgram);
                    }
                    return Ok(field_value);
                }
                let aggregate = self.expression(value)?;
                let nominal = self.erased(*nominal)?;
                self.define(
                    lower_type(self.erasure, *ty)?,
                    IrOperation::ProjectStruct {
                        aggregate,
                        nominal,
                        field: *field,
                        consume_root: false,
                    },
                )
            }
        }
    }

    /// Whether `expression` is a place behind a reference whose fields have
    /// addresses: the referent of a reference binding held as the referent's
    /// address, as `lower_addressed_borrow` requires, or a field of one at
    /// any depth.
    fn behind_reference(&self, expression: &CheckedExpression) -> Result<bool, LoweringFailure> {
        match expression {
            CheckedExpression::DerefAddressed { binding, ty, .. } => {
                let Some(storage) = self.bindings.get(binding).copied() else {
                    return Ok(false);
                };
                let referent = self.addressed_referent(lower_type(self.erasure, *ty)?)?;
                Ok(self.value_type(storage)? == IrType::Address(referent))
            }
            CheckedExpression::ProjectValue { value, .. } => self.behind_reference(value),
            _ => Ok(false),
        }
    }

    pub(super) fn array_root(
        &mut self,
        root: &CheckedArrayRoot,
    ) -> Result<(IrArrayRoot, IrType), LoweringFailure> {
        match root {
            CheckedArrayRoot::Binding {
                binding, fields, ..
            } => {
                let storage = self
                    .bindings
                    .get(binding)
                    .copied()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                let root = self.load_storage_value(storage)?;
                let value = if fields.is_empty() {
                    root
                } else {
                    self.project_struct_path(root, fields, false)?
                };
                Ok((IrArrayRoot::Value(value), self.value_type(value)?))
            }
            CheckedArrayRoot::Constant(constant) => {
                let constant = self
                    .constants
                    .get(constant.0 as usize)
                    .ok_or(LoweringFailure::InvalidCheckedProgram)?;
                Ok((
                    IrArrayRoot::Constant(IrConstantId(constant.id().0)),
                    constant.ty(),
                ))
            }
        }
    }

    /// One target root's new value, written to the storage that holds it.
    fn commit_root_storage(
        &mut self,
        binding: BindingId,
        storage: IrValueId,
        replacement: IrValueId,
    ) -> Result<(), LoweringFailure> {
        let stored = match self.value_type(storage)? {
            IrType::Address(referent) => {
                if self.value_type(replacement)? != referent.ty() {
                    return Err(LoweringFailure::InvalidCheckedProgram);
                }
                self.store_addressed(storage, replacement, referent)?;
                storage
            }
            _ => replacement,
        };
        if self.bindings.insert(binding, stored) != Some(storage) {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        Ok(())
    }

    /// [SET-1] the one-target commit: the right-hand side is
    /// evaluated once and completely, then the one target is evaluated and
    /// written by the same commit a target list uses.
    ///
    /// [WIN-3] assigning over an owned place releases the old value, so the
    /// displaced owner is read at the commit and released after the write.
    /// The write comes first so that the place holds its new owner for the
    /// whole of the old one's release walk.
    fn set(
        &mut self,
        target: &CheckedSetTarget,
        value: &CheckedExpression,
        displaces_live_value: bool,
    ) -> Result<(), LoweringFailure> {
        // [SET-1] the right-hand side is evaluated first, and the target is
        // then resolved in the state it left, so no address, bound, or slot
        // computed for the target is carried across the right-hand side.
        let value = self.expression(value)?;
        let target = self.prepare_target(target, displaces_live_value)?;
        let displaced = self.displaced_releases(&target)?;
        self.write_target(&target, value)?;
        self.append_drops(displaced)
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

    fn replace_struct_path(
        &mut self,
        aggregate: IrValueId,
        fields: &[u32],
        replacement: IrValueId,
    ) -> Result<IrValueId, LoweringFailure> {
        let Some((field, remaining)) = fields.split_first() else {
            return Err(LoweringFailure::InvalidCheckedProgram);
        };
        let IrType::Nominal(nominal) = self.value_type(aggregate)? else {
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
        let value = if remaining.is_empty() {
            if self.value_type(replacement)? != field_ty {
                return Err(LoweringFailure::InvalidCheckedProgram);
            }
            replacement
        } else {
            let selected = self.define(
                field_ty,
                IrOperation::ProjectStruct {
                    aggregate,
                    nominal,
                    field: *field,
                    consume_root: false,
                },
            )?;
            self.replace_struct_path(selected, remaining, replacement)?
        };
        self.define(
            IrType::Nominal(nominal),
            IrOperation::InsertStruct {
                aggregate,
                nominal,
                field: *field,
                value,
            },
        )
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
            let path: Vec<_> = fields
                .iter()
                .copied()
                .map(crate::semantic::CheckedPlaceStep::Field)
                .collect();
            let address = self.project_address_path(root, &path)?;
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

    fn binding_values(&self, bindings: &[BindingId]) -> Result<Vec<IrValueId>, LoweringFailure> {
        bindings
            .iter()
            .map(|binding| {
                self.bindings
                    .get(binding)
                    .copied()
                    .ok_or(LoweringFailure::InvalidCheckedProgram)
            })
            .collect()
    }

    fn lower_drops(&mut self, drops: &[CheckedDrop]) -> Result<Vec<IrDrop>, LoweringFailure> {
        let mut lowered = Vec::with_capacity(drops.len());
        for drop in drops {
            let root = self
                .bindings
                .get(&drop.binding)
                .copied()
                .ok_or(LoweringFailure::InvalidCheckedProgram)?;
            let ty = lower_type(self.erasure, drop.ty)?;
            // The checked program already fixed what this release performs
            // [STOR-3]; lowering preserves the record and the edge's reverse
            // declaration order rather than rederiving either.
            lowered.push(self.lower_drop_subject(root, &drop.fields, ty)?);
        }
        Ok(lowered)
    }
}

/// The compile-time value of one [MSR-1] measure cell, when the table fixes
/// it. A cell the table gives the measured value's own extent is loaded at
/// run time instead, which is the `None` case.
const fn fixed_measure(measure: CheckedMeasure, measured: MeasuredKind) -> Option<u64> {
    match measure.cell(measured) {
        MeasureCell::ExactConstant(value) => Some(value),
        MeasureCell::ExactExtent
        | MeasureCell::ExactTypeConstant
        | MeasureCell::ExactRuntime
        | MeasureCell::Bounded
        | MeasureCell::Absent => None,
    }
}
