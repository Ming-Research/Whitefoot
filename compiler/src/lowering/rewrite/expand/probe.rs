//! The wide probe of a byte-walk loop. A loop the byte-walk recognizer
//! recognizes on its checked statements starts its header with a probe of
//! how many next iterations only step the induction binding: when there are
//! some, it steps past them and goes round again, and otherwise it runs the
//! body as usual. This step writes the probe as a placeholder over the run
//! the loop reads, which the representing step reaches: an inline array a
//! binding names by the binding's value or slot, any other run by its
//! address.

use std::collections::{HashMap, HashSet};

use super::{Placement, RewriteFailure, intern, whole_place};
use crate::lowering::builder::{Needle, recognize_byte_walk};
use crate::semantic::model::IntegerType;
use crate::semantic::{BindingId, CheckedPlaceRoot, CheckedPlaces, CheckedStatement, CheckedType};
use crate::{
    IrAnalysisInstruction, IrBlock, IrBlockId, IrConstant, IrEnumType, IrFunction, IrInstruction,
    IrIntegerOperation, IrMatchTarget, IrNewContent, IrOperation, IrOrigin, IrParameterOf, IrPlace,
    IrPlaceId, IrProbeNeedle, IrRegionId, IrRegionKind, IrRootId, IrRootKey, IrStep, IrTerminator,
    IrType, IrValueId, NodePath,
};

/// Gives the header of every byte-walk loop of `function`, which keeps the
/// bindings `slots` in slots, its probe, recording the two blocks it adds in
/// `placement`.
pub(super) fn probes(
    function: &mut IrFunction,
    slots: &HashSet<BindingId>,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    placement: &mut Placement,
) -> Result<(), RewriteFailure> {
    let loops = function
        .analysis
        .regions
        .iter()
        .enumerate()
        .filter(|(_, region)| matches!(region.kind, IrRegionKind::Loop(_)))
        .map(|(index, _)| IrRegionId::from_index(index).ok_or(RewriteFailure::malformed()))
        .collect::<Result<Vec<_>, _>>()?;
    for region in loops {
        if let Some(heads) = probe(function, statements, slots, region)? {
            placement.heads.insert(region, heads);
        }
    }
    Ok(())
}

/// Every binding `statements` declare, at any depth.
fn declared(statements: &[CheckedStatement], found: &mut HashSet<BindingId>) {
    for statement in statements {
        match statement {
            CheckedStatement::Let { binding, .. }
            | CheckedStatement::PropagateLet { binding, .. } => {
                found.insert(*binding);
            }
            CheckedStatement::DestructuringLet { bindings, .. } => {
                found.extend(bindings.iter().map(|(binding, _, _)| *binding));
            }
            CheckedStatement::Match { arms, .. } => {
                for arm in arms {
                    found.extend(arm.binders.iter().map(|binder| binder.binding));
                    declared(&arm.body, found);
                }
            }
            CheckedStatement::ValueMatchLet { binding, arms, .. } => {
                found.insert(*binding);
                for arm in arms {
                    found.extend(arm.binders.iter().map(|binder| binder.binding));
                    declared(&arm.body, found);
                }
            }
            CheckedStatement::Loop { body, .. } => declared(body, found),
            CheckedStatement::CountedRange { binder, body, .. } => {
                found.insert(*binder);
                declared(body, found);
            }
            CheckedStatement::Atomic { targets, body, .. } => {
                found.extend(targets.iter().map(|target| target.binding));
                declared(body, found);
            }
            CheckedStatement::Set { .. }
            | CheckedStatement::Evaluate { .. }
            | CheckedStatement::DropExpression { .. }
            | CheckedStatement::Proof(_)
            | CheckedStatement::Return { .. }
            | CheckedStatement::Give { .. }
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. } => {}
        }
    }
}

/// The root that holds `binding`'s own value, unless the binding is a
/// reference variable, whose value is a path.
fn value_root(
    function: &IrFunction,
    binding: BindingId,
) -> Result<Option<IrRootId>, RewriteFailure> {
    let roots = &function.analysis.roots;
    if roots
        .iter()
        .any(|root| root.key == IrRootKey::Holder(binding))
    {
        return Ok(None);
    }
    roots
        .iter()
        .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        .map(|index| IrRootId::from_index(index).ok_or(RewriteFailure::malformed()))
        .transpose()
}

fn new_block(function: &mut IrFunction) -> Result<IrBlockId, RewriteFailure> {
    let block = IrBlockId::from_index(function.blocks.len()).ok_or(RewriteFailure::malformed())?;
    function.blocks.push(IrBlock {
        sources: Vec::new(),
        parameters: Vec::new(),
        instructions: Vec::new(),
        terminator: IrTerminator::Unreachable,
        origins: Vec::new(),
        parameter_roles: Vec::new(),
    });
    Ok(block)
}

fn fresh(function: &mut IrFunction, ty: IrType) -> Result<IrValueId, RewriteFailure> {
    let value = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
    function.values.push(ty);
    Ok(value)
}

/// The run the load statement at `load` reads: the place its element read
/// names, without the element's own step.
fn run_place(function: &mut IrFunction, load: &NodePath) -> Result<IrPlaceId, RewriteFailure> {
    let analysis = &function.analysis;
    let region = analysis
        .regions
        .iter()
        .position(|region| {
            matches!(region.kind, IrRegionKind::Statement)
                && region
                    .node
                    .and_then(|node| analysis.nodes.get(node.index()))
                    .is_some_and(|path| path == load)
        })
        .ok_or(RewriteFailure::malformed())?;
    let read = function
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter().zip(&block.origins))
        .filter(|(_, origin)| origin.statement.index() == region)
        .find_map(|(instruction, _)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Read { place, .. }) => analysis
                .places
                .get(place.index())
                .filter(|place| matches!(place.steps.last(), Some(IrStep::Index { .. }))),
            _ => None,
        })
        .ok_or(RewriteFailure::malformed())?;
    let run = IrPlace {
        base: read.base,
        steps: read.steps[..read.steps.len() - 1].to_vec(),
        possible_roots: read.possible_roots.clone(),
    };
    function.analysis.places.push(run);
    IrPlaceId::from_index(function.analysis.places.len() - 1).ok_or(RewriteFailure::malformed())
}

/// Gives the loop region `region` its probe if the loop is a byte walk
/// whose backedge releases nothing and whose induction binding, bound and
/// needle bindings are neither kept in a slot nor reference variables, and
/// returns the two blocks it adds: the step past the skipped iterations,
/// then the rest of the header.
fn probe(
    function: &mut IrFunction,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    slots: &HashSet<BindingId>,
    region: IrRegionId,
) -> Result<Option<Vec<IrBlockId>>, RewriteFailure> {
    let node = function.analysis.regions[region.index()]
        .node
        .ok_or(RewriteFailure::malformed())?;
    let path = function
        .analysis
        .nodes
        .get(node.index())
        .ok_or(RewriteFailure::malformed())?;
    let Some(CheckedStatement::Loop {
        id,
        body,
        backedge_drops,
        ..
    }) = statements.get(path).copied()
    else {
        return Err(RewriteFailure::malformed());
    };
    // Only a loop whose backedge releases nothing is probed.
    if !backedge_drops.is_empty() {
        return Ok(None);
    }
    // The bindings in scope at the loop are the ones its body reads but
    // does not declare.
    let mut inside = HashSet::new();
    declared(body, &mut inside);
    let outside = function
        .analysis
        .roots
        .iter()
        .filter_map(|root| match root.key {
            IrRootKey::Holder(binding) | IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => {
                Some(binding)
            }
            IrRootKey::Storage(CheckedPlaceRoot::Constant(_)) => None,
        })
        .filter(|binding| !inside.contains(binding))
        .collect::<HashSet<_>>();
    let Some(walk) = recognize_byte_walk(*id, body, &outside) else {
        return Ok(None);
    };
    // The induction binding, the bound and each needle binding are read as
    // values, so a loop is left alone when one of them is kept in a slot,
    // or is a reference variable, whose value is a path.
    let needle_bindings = walk
        .needles
        .iter()
        .filter_map(|needle| match needle {
            Needle::Binding(binding) => Some(*binding),
            Needle::Literal(_) => None,
        })
        .collect::<Vec<_>>();
    let mut roots = HashMap::new();
    for binding in [walk.induction, walk.bound]
        .into_iter()
        .chain(needle_bindings)
    {
        if slots.contains(&binding) {
            return Ok(None);
        }
        let Some(root) = value_root(function, binding)? else {
            return Ok(None);
        };
        roots.insert(binding, root);
    }
    let load = body
        .get(2)
        .and_then(CheckedStatement::ledger_path)
        .ok_or(RewriteFailure::malformed())?
        .clone();
    let run = run_place(function, &load)?;

    let header = IrBlockId(function.analysis.regions[region.index()].blocks.start);
    let induction = roots[&walk.induction];
    let origin = IrOrigin {
        node,
        statement: region,
    };
    let u64_type = IrType::Checked(intern(function, CheckedType::Integer(IntegerType::U64))?);
    let bool_type = IrType::Checked(intern(function, CheckedType::Bool)?);
    let mut prefix = Vec::new();
    let mut read =
        |function: &mut IrFunction, binding: BindingId| -> Result<IrValueId, RewriteFailure> {
            let root = roots[&binding];
            let ty = IrType::Checked(function.analysis.roots[root.index()].ty);
            let result = fresh(function, ty)?;
            let place = whole_place(function, root)?;
            prefix.push(IrInstruction::Analysis(IrAnalysisInstruction::Read {
                result,
                place,
                in_place: false,
            }));
            Ok(result)
        };
    let index = read(function, walk.induction)?;
    let limit = read(function, walk.bound)?;
    let mut needles = Vec::with_capacity(walk.needles.len());
    for needle in &walk.needles {
        needles.push(match needle {
            Needle::Literal(byte) => IrProbeNeedle::Byte(*byte),
            Needle::Binding(binding) => IrProbeNeedle::Value(read(function, *binding)?),
        });
    }
    let skip = fresh(function, u64_type)?;
    prefix.push(IrInstruction::Analysis(IrAnalysisInstruction::ByteProbe {
        result: skip,
        run,
        index,
        limit,
        needles,
    }));
    let zero = fresh(function, u64_type)?;
    prefix.push(IrInstruction::Define {
        result: zero,
        ty: u64_type,
        operation: IrOperation::Constant(IrConstant::Integer {
            ty: u64_type,
            bits: 0,
        }),
    });
    let advanced = fresh(function, bool_type)?;
    prefix.push(IrInstruction::Define {
        result: advanced,
        ty: bool_type,
        operation: IrOperation::Integer {
            operation: IrIntegerOperation::Greater,
            operand_type: u64_type,
            arguments: vec![skip, zero],
        },
    });

    // The header keeps its parameters and the probe; the rest of it moves
    // to the block the probe falls back to.
    let advance = new_block(function)?;
    let scalar = new_block(function)?;
    let header_block = &mut function.blocks[header.index()];
    let instructions = std::mem::replace(&mut header_block.instructions, prefix);
    let origins = std::mem::replace(
        &mut header_block.origins,
        vec![origin; header_block.instructions.len()],
    );
    let terminator = std::mem::replace(
        &mut header_block.terminator,
        IrTerminator::Match {
            scrutinee: advanced,
            enum_type: IrEnumType::Bool,
            targets: vec![
                IrMatchTarget {
                    tag: 1,
                    block: advance,
                },
                IrMatchTarget {
                    tag: 0,
                    block: scalar,
                },
            ],
        },
    );
    let parameters = header_block.parameters.clone();
    let roles = header_block.parameter_roles.clone();
    let rest = &mut function.blocks[scalar.index()];
    rest.instructions = instructions;
    rest.origins = origins;
    rest.terminator = terminator;
    for later in &mut function.analysis.regions[region.index() + 1..] {
        if later.entry == header {
            later.entry = scalar;
        }
    }

    // The step past the skipped iterations writes the induction binding and
    // goes round again with every other content as it came.
    let next = fresh(function, u64_type)?;
    let content_type = IrType::Checked(function.analysis.roots[induction.index()].ty);
    let content = fresh(function, content_type)?;
    let place = whole_place(function, induction)?;
    let arguments = parameters
        .iter()
        .zip(&roles)
        .map(|((value, _), role)| match role.of {
            IrParameterOf::Content(root) if root == induction => content,
            IrParameterOf::Content(_) | IrParameterOf::Delivered => *value,
        })
        .collect::<Vec<_>>();
    if !roles
        .iter()
        .any(|role| role.of == IrParameterOf::Content(induction))
    {
        return Err(RewriteFailure::malformed());
    }
    let step = &mut function.blocks[advance.index()];
    step.instructions = vec![
        IrInstruction::Define {
            result: next,
            ty: u64_type,
            operation: IrOperation::Integer {
                operation: IrIntegerOperation::AddWrap,
                operand_type: u64_type,
                arguments: vec![index, skip],
            },
        },
        IrInstruction::Analysis(IrAnalysisInstruction::Write {
            place,
            value: next,
            in_place: false,
            new_contents: vec![IrNewContent {
                root: induction,
                content,
            }],
            declares: false,
            displaces_live_value: false,
            releases_displaced_storage: false,
            atomic_read_out: false,
            written_places: CheckedPlaces::default(),
        }),
    ];
    step.origins = vec![origin; 2];
    step.terminator = IrTerminator::Jump {
        target: header,
        arguments,
        drops: Vec::new(),
    };
    Ok(Some(vec![advance, scalar]))
}
