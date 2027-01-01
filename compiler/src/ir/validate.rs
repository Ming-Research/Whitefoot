//! The check of one function against its phase marker.
//!
//! A run-phase function is checked only for what its phase admits
//! ([`IrInvariant::Phase`]): no analysis instruction, checked type, source
//! enum or analysis table but the source nodes, and for its instructions'
//! sources ([`IrInvariant::Origins`]). An analysis-phase or attached function is checked
//! for all six invariants of the analysis phase, each reported as its own
//! violation: single dominating definitions, contents only as proof and jump
//! operands, one new content for every possibly written root, an origin for
//! every instruction and a role for every block parameter, no block
//! parameter but a counted loop's binder at its header whose incoming
//! arguments other than itself are one definition, and kinds, types and tables that agree with the phase. An expanded
//! function is checked for its phase, its origins and single dominating
//! definitions; it may be a synthesized chunk, which alone has parameters. [`validate_rewritten`] checks a run-phase function the
//! rewrites produced for its phase and single dominating definitions.

use std::collections::{HashMap, HashSet};

use super::{
    IrAnalysisInstruction, IrBlockId, IrEnumType, IrFunction, IrInstruction, IrOperation,
    IrParameterOf, IrPhase, IrRegionKind, IrTerminator, IrType, IrValueId,
};

/// The invariant of the analysis phase a function broke.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrInvariant {
    /// A value is defined twice or not at all, or a use is not dominated by
    /// its definition.
    SingleDominatingDefinition,
    /// A content value is an operand of an instruction that is neither a
    /// proof instruction nor a jump.
    ContentOperand,
    /// A root a write, call or hold may reach did not get exactly one new
    /// content, or got one it may not reach.
    NewContents,
    /// An instruction has no origin, or a block parameter no role; or, in
    /// the run phase, a block's sources are neither none nor one for each
    /// instruction, or one names no node of the function's table.
    Origins,
    /// The incoming arguments of a block parameter that is no counted loop's
    /// binder at its header, other than itself, are one definition.
    TrivialParameter,
    /// An instruction kind, type form or table the function's phase does not
    /// admit.
    Phase,
    /// A body uses a reference parameter that no entry of its function's
    /// declared effects names.
    UnnamedParameter,
}

/// Where a function broke an invariant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrViolation {
    /// The invariant broken.
    pub invariant: IrInvariant,
    /// The block it was found in, when it was found in one.
    pub block: Option<u32>,
    /// The value it concerns, when it concerns one.
    pub value: Option<u32>,
}

fn violation(
    invariant: IrInvariant,
    block: Option<usize>,
    value: Option<IrValueId>,
) -> IrViolation {
    IrViolation {
        invariant,
        block: block.and_then(|block| u32::try_from(block).ok()),
        value: value.map(|value| value.0),
    }
}

/// Checks `function` against its phase marker.
pub(crate) fn validate_function(function: &IrFunction) -> Result<(), IrViolation> {
    phase(function)?;
    if function.phase == IrPhase::Run {
        return sources(function);
    }
    origins(function)?;
    let definitions = definitions(function)?;
    dominance(function, &definitions)?;
    if function.phase == IrPhase::Expanded {
        return Ok(());
    }
    contexts(function, &definitions)?;
    contents(function)?;
    new_contents(function)?;
    trivial_parameters(function)
}

/// [STATE-5] Recover the expected inputs from the CFG independently of
/// the source-order list. The loop region's entry jumps to its header.
/// All other predecessors return to it, through one update if counted.
fn loop_inputs(function: &IrFunction, predecessors: &[Vec<usize>]) -> Result<(), IrViolation> {
    let tables = &function.analysis;
    if function.phase != IrPhase::Analysis {
        return if tables.loops.is_empty() {
            Ok(())
        } else {
            Err(violation(IrInvariant::Phase, None, None))
        };
    }
    let jump = |block: usize| match &function.blocks.get(block)?.terminator {
        IrTerminator::Jump { target, .. } => Some(*target),
        _ => None,
    };
    let mut headers = HashSet::new();
    let mut expected = HashSet::new();
    for region in &tables.regions {
        let (id, counted) = match region.kind {
            IrRegionKind::Loop(id) => (id, false),
            IrRegionKind::CountedLoop(id) => (id, true),
            _ => continue,
        };
        let entry = region.entry.index();
        let header = jump(entry).ok_or_else(|| violation(IrInvariant::Phase, Some(entry), None))?;
        let invalid = || violation(IrInvariant::Phase, Some(header.index()), None);
        let plan = tables.loops.get(&header.0).ok_or_else(invalid)?;
        if !headers.insert(header) || plan.id != id || plan.binder.is_some() != counted {
            return Err(invalid());
        }
        expected.extend(
            predecessors[header.index()]
                .iter()
                .copied()
                .filter(|&from| from != entry),
        );
        let target = if counted && !expected.is_empty() {
            let update = *expected.iter().next().ok_or_else(invalid)?;
            if expected.len() != 1 || jump(update) != Some(header) {
                return Err(invalid());
            }
            expected.clear();
            expected.extend(predecessors[update].iter().copied());
            update
        } else {
            header.index()
        };
        for (index, (from, node)) in plan.next.iter().enumerate() {
            if !expected.remove(&from.index())
                || jump(from.index()).map(|to| to.index()) != Some(target)
                || node.map_or(index + 1 != plan.next.len(), |node| {
                    node.index() >= tables.nodes.len()
                })
            {
                return Err(invalid());
            }
        }
        if !expected.is_empty() {
            return Err(invalid());
        }
    }
    if headers.len() != tables.loops.len() {
        return Err(violation(IrInvariant::Phase, None, None));
    }
    Ok(())
}

/// [WAIT-3] An await consumes one bound start from its own declaration.
/// A bound start may have no await when control never reaches the join.
fn contexts(function: &IrFunction, definitions: &[Option<Definition>]) -> Result<(), IrViolation> {
    let mut delivered = HashSet::new();
    for (index, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match inst {
                IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
                    start,
                    call,
                    bound,
                    drops,
                }) if !call.new_contents.is_empty()
                    || call.arguments.iter().any(|arg| arg.reference.is_some())
                    || (*bound && !drops.is_empty()) =>
                {
                    return Err(violation(IrInvariant::Phase, Some(index), Some(*start)));
                }
                IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait {
                    start,
                    statement,
                    ..
                }) => {
                    let bad = || violation(IrInvariant::Phase, Some(index), Some(*start));
                    let Some(Some(Definition {
                        block,
                        position: Some(at),
                    })) = definitions.get(start.index()).copied()
                    else {
                        return Err(bad());
                    };
                    let source = &function.blocks[block];
                    let region = source.origins[at].statement;
                    if !matches!(
                        source.instructions[at],
                        IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
                            bound: true,
                            ..
                        })
                    ) || function
                        .analysis
                        .regions
                        .get(region.index())
                        .and_then(|r| r.node)
                        != Some(*statement)
                        || !delivered.insert(*start)
                    {
                        return Err(bad());
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// Checks a run-phase function the rewrites produced: what its phase admits,
/// and single dominating definitions, which the run phase the lowering
/// builds is not checked for.
pub(crate) fn validate_rewritten(function: &IrFunction) -> Result<(), IrViolation> {
    if function.phase != IrPhase::Run {
        return Err(violation(IrInvariant::Phase, None, None));
    }
    phase(function)?;
    sources(function)?;
    let definitions = definitions(function)?;
    dominance(function, &definitions)
}

/// [`IrInvariant::UnnamedParameter`]: no instruction, jump, return or work
/// estimate names a reference parameter the declared effects leave out. A
/// caller passes no storage for such a parameter
/// ([`super::IrOperation::UnusedReference`]), so a use of one would read
/// through that. It holds once the addresses nothing uses are removed.
pub(crate) fn validate_unnamed_parameters(function: &IrFunction) -> Result<(), IrViolation> {
    let unnamed = &function.unnamed_reference_parameters;
    if unnamed.is_empty() {
        return Ok(());
    }
    for (index, block) in function.blocks.iter().enumerate() {
        let used = block
            .instructions
            .iter()
            .flat_map(super::number::instruction_uses)
            .chain(block.terminator.operands())
            .find(|value| unnamed.contains(value));
        if used.is_some() {
            return Err(violation(IrInvariant::UnnamedParameter, Some(index), used));
        }
    }
    Ok(())
}

/// [`IrInvariant::Origins`] of the run phase: each block's sources, if it
/// has any, are one for each instruction, and each names a source node.
fn sources(function: &IrFunction) -> Result<(), IrViolation> {
    let nodes = function.analysis.nodes.len();
    for (index, block) in function.blocks.iter().enumerate() {
        let aligned = block.sources.is_empty() || block.sources.len() == block.instructions.len();
        if !aligned
            || !block
                .sources
                .iter()
                .flatten()
                .all(|node| node.index() < nodes)
        {
            return Err(violation(IrInvariant::Origins, Some(index), None));
        }
    }
    Ok(())
}

fn instruction_operands(function: &IrFunction, instruction: &IrInstruction) -> Vec<IrValueId> {
    let mut operands = instruction.operands();
    if let IrInstruction::Analysis(analysis) = instruction
        && let Some(place) = analysis.place()
        && let Some(place) = function.analysis.places.get(place.index())
    {
        operands.extend(place.operands());
    }
    operands
}

fn instruction_results(instruction: &IrInstruction) -> Vec<IrValueId> {
    match instruction {
        IrInstruction::Define { result, .. } => vec![*result],
        IrInstruction::Analysis(analysis) => analysis.results(),
        IrInstruction::IndexedMark { .. }
        | IrInstruction::StoreSlice { .. }
        | IrInstruction::Store { .. }
        | IrInstruction::Drops(_) => Vec::new(),
    }
}

fn successors(terminator: &IrTerminator) -> Vec<IrBlockId> {
    match terminator {
        IrTerminator::Unreachable | IrTerminator::Return { .. } => Vec::new(),
        IrTerminator::Jump { target, .. } => vec![*target],
        IrTerminator::Match { targets, .. } => targets.iter().map(|target| target.block).collect(),
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => targets
            .iter()
            .map(|target| target.block)
            .chain(*default)
            .collect(),
    }
}

/// A misplaced mark would let the intended call enter a splitting callee.
/// Check just this invariant after final numbering in every build.
pub(crate) fn validate_sequential_calls(function: &IrFunction) -> Result<(), IrViolation> {
    for &marked in &function.sequential_calls {
        if !calls(function, marked) {
            return Err(violation(IrInvariant::Phase, None, Some(marked)));
        }
    }
    Ok(())
}

/// Whether `value` is the result of a call in `function`.
fn calls(function: &IrFunction, value: IrValueId) -> bool {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Define {
                    result,
                    operation: IrOperation::Call { .. },
                    ..
                } if *result == value
            )
        })
}

/// [`IrInvariant::Phase`]: kinds, types and tables against the marker.
fn phase(function: &IrFunction) -> Result<(), IrViolation> {
    let analysis = function.phase.is_symbolic();
    let fail = |block: Option<usize>, value: Option<IrValueId>| {
        Err(violation(IrInvariant::Phase, block, value))
    };
    let types = function.analysis.types.len();
    let admitted = |ty: IrType| match ty {
        IrType::Checked(checked) => analysis && checked.index() < types,
        _ => !analysis,
    };
    if !admitted(function.result)
        || !function.values.iter().all(|ty| admitted(*ty))
        || !function.parameters.iter().all(|(_, ty)| admitted(*ty))
    {
        return fail(None, None);
    }
    if analysis {
        let tables = &function.analysis;
        let roots = tables.roots.len();
        // A chunk the expanding step outlines takes its seed and endpoints as
        // parameters, typed by checked types like its values.
        let chunk = function.phase == IrPhase::Expanded
            && function.synthesis == Some(super::IrSynthesis::Chunk);
        let run_tables_empty = (chunk || function.parameters.is_empty())
            && function.readonly_reference_parameters.is_empty()
            && function.whole_read_reference_parameters.is_empty()
            && function.whole_write_reference_parameters.is_empty()
            && function.box_keeping_reference_parameters.is_empty()
            && function.unnamed_reference_parameters.is_empty()
            && function.source_signature.is_none()
            && function.source_calls.is_empty()
            && function.lock_ledger.is_empty()
            && function.counted_ranges.is_empty()
            && function.overlaps.is_empty()
            && function.sequential_calls.is_empty()
            && (chunk || function.synthesis.is_none());
        let roots_typed = tables.roots.iter().all(|root| {
            root.ty.index() < types
                && root
                    .node
                    .is_none_or(|node| node.index() < tables.nodes.len())
        });
        let places_rooted = tables.places.iter().all(|place| {
            place.base.index() < roots
                && place.possible_roots.iter().all(|root| root.index() < roots)
        });
        let regions_nested = tables.regions.iter().all(|region| {
            region
                .parent
                .is_none_or(|parent| parent.index() < tables.regions.len())
                && region
                    .node
                    .is_none_or(|node| node.index() < tables.nodes.len())
                && region.entry.index() < function.blocks.len()
        });
        if !run_tables_empty || !roots_typed || !places_rooted || !regions_nested {
            return fail(None, None);
        }
    } else {
        if !function.analysis.only_nodes() {
            return fail(None, None);
        }
        validate_sequential_calls(function)?;
    }
    for (index, block) in function.blocks.iter().enumerate() {
        if !block.parameters.iter().all(|(_, ty)| admitted(*ty))
            || (!analysis && (!block.origins.is_empty() || !block.parameter_roles.is_empty()))
            || (analysis && !block.sources.is_empty())
        {
            return fail(Some(index), None);
        }
        for instruction in &block.instructions {
            let admitted_kind = match instruction {
                IrInstruction::Define { ty, operation, .. } => {
                    admitted(*ty)
                        && operation.phases().admits(function.phase)
                        && (!analysis || operation.shared_types().into_iter().all(admitted))
                }
                IrInstruction::Analysis(instruction) => {
                    instruction.admitted_in(function.phase)
                        && instruction
                            .place()
                            .is_none_or(|place| place.index() < function.analysis.places.len())
                        && instruction
                            .new_contents()
                            .iter()
                            .all(|write| write.root.index() < function.analysis.roots.len())
                }
                IrInstruction::IndexedMark { .. }
                | IrInstruction::StoreSlice { .. }
                | IrInstruction::Store { .. }
                | IrInstruction::Drops(_) => !analysis,
            };
            if !admitted_kind {
                return fail(Some(index), None);
            }
        }
        let terminator = match &block.terminator {
            IrTerminator::Unreachable | IrTerminator::IntegerMatch { .. } => true,
            IrTerminator::Jump { drops, target, .. } => {
                (!analysis || drops.is_empty()) && target.index() < function.blocks.len()
            }
            IrTerminator::Return { drops, .. } => !analysis || drops.is_empty(),
            IrTerminator::Match { enum_type, .. } => match enum_type {
                IrEnumType::Bool => true,
                IrEnumType::Nominal(_) => !analysis,
                IrEnumType::Source(_) => analysis,
            },
        };
        let in_range = successors(&block.terminator)
            .iter()
            .all(|target| target.index() < function.blocks.len());
        if !terminator || !in_range {
            return fail(Some(index), None);
        }
    }
    Ok(())
}

/// [`IrInvariant::Origins`].
fn origins(function: &IrFunction) -> Result<(), IrViolation> {
    let tables = &function.analysis;
    for (index, block) in function.blocks.iter().enumerate() {
        let origins = block.origins.len() == block.instructions.len()
            && block.origins.iter().all(|origin| {
                origin.node.index() < tables.nodes.len()
                    && origin.statement.index() < tables.regions.len()
            });
        let roles = block.parameter_roles.len() == block.parameters.len()
            && block.parameter_roles.iter().all(|role| {
                role.region.index() < tables.regions.len()
                    && match role.of {
                        IrParameterOf::Content(root) => root.index() < tables.roots.len(),
                        IrParameterOf::Delivered => true,
                    }
            });
        if !origins || !roles {
            return Err(violation(IrInvariant::Origins, Some(index), None));
        }
    }
    Ok(())
}

/// Where a value is defined: its block and its position there, a parameter
/// standing before every instruction.
#[derive(Clone, Copy)]
struct Definition {
    block: usize,
    position: Option<usize>,
}

/// The single-definition half of [`IrInvariant::SingleDominatingDefinition`].
fn definitions(function: &IrFunction) -> Result<Vec<Option<Definition>>, IrViolation> {
    let mut definitions: Vec<Option<Definition>> = vec![None; function.values.len()];
    let mut define =
        |value: IrValueId, definition: Definition| match definitions.get_mut(value.index()) {
            Some(slot @ None) => {
                *slot = Some(definition);
                Ok(())
            }
            _ => Err(violation(
                IrInvariant::SingleDominatingDefinition,
                Some(definition.block),
                Some(value),
            )),
        };
    // A function parameter stands at the entry, before its block parameters;
    // only the run phase has them.
    for (value, _) in &function.parameters {
        define(
            *value,
            Definition {
                block: 0,
                position: None,
            },
        )?;
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (value, _) in &block.parameters {
            define(
                *value,
                Definition {
                    block: block_index,
                    position: None,
                },
            )?;
        }
        for (position, instruction) in block.instructions.iter().enumerate() {
            for value in instruction_results(instruction) {
                define(
                    value,
                    Definition {
                        block: block_index,
                        position: Some(position),
                    },
                )?;
            }
        }
    }
    Ok(definitions)
}

/// Immediate dominators of the blocks reachable from the entry, by the
/// iterative algorithm over reverse postorder; `None` for an unreachable block.
/// Keep the reachable predecessors for the loop input check.
fn immediate_dominators(function: &IrFunction) -> (Vec<Option<usize>>, Vec<Vec<usize>>) {
    let count = function.blocks.len();
    let mut order = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    let mut stack = Vec::new();
    if count > 0 {
        visited[0] = true;
        stack.push((0_usize, successors(&function.blocks[0].terminator), 0_usize));
    }
    while let Some((block, next, cursor)) = stack.last_mut() {
        if let Some(successor) = next.get(*cursor).map(|target| target.index()) {
            *cursor += 1;
            if successor < count && !visited[successor] {
                visited[successor] = true;
                let targets = successors(&function.blocks[successor].terminator);
                stack.push((successor, targets, 0));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    let mut rank = vec![usize::MAX; count];
    for (position, block) in order.iter().enumerate() {
        rank[*block] = position;
    }
    let mut predecessors = vec![Vec::new(); count];
    for block in &order {
        for successor in successors(&function.blocks[*block].terminator) {
            if successor.index() < count {
                predecessors[successor.index()].push(*block);
            }
        }
    }
    let mut dominators: Vec<Option<usize>> = vec![None; count];
    if count > 0 {
        dominators[0] = Some(0);
    }
    let intersect = |dominators: &[Option<usize>], mut left: usize, mut right: usize| {
        while left != right {
            while rank[left] > rank[right] {
                left = dominators[left].unwrap_or(0);
            }
            while rank[right] > rank[left] {
                right = dominators[right].unwrap_or(0);
            }
        }
        left
    };
    let mut changed = true;
    while changed {
        changed = false;
        for block in order.iter().skip(1) {
            let mut new = None;
            for predecessor in &predecessors[*block] {
                if dominators[*predecessor].is_some() {
                    new = Some(match new {
                        None => *predecessor,
                        Some(current) => intersect(&dominators, *predecessor, current),
                    });
                }
            }
            if new.is_some() && dominators[*block] != new {
                dominators[*block] = new;
                changed = true;
            }
        }
    }
    (dominators, predecessors)
}

/// The dominance half of [`IrInvariant::SingleDominatingDefinition`].
fn dominance(function: &IrFunction, definitions: &[Option<Definition>]) -> Result<(), IrViolation> {
    let (dominators, predecessors) = immediate_dominators(function);
    let dominates = |definer: usize, user: usize| {
        let mut block = user;
        loop {
            if block == definer {
                return true;
            }
            match dominators[block] {
                Some(parent) if parent != block => block = parent,
                _ => return false,
            }
        }
    };
    // A use at `position` in `block`, or at its end where `position` is None.
    let check = |value: IrValueId, block: usize, position: Option<usize>| {
        let fail = || {
            Err(violation(
                IrInvariant::SingleDominatingDefinition,
                Some(block),
                Some(value),
            ))
        };
        let Some(Some(definition)) = definitions.get(value.index()) else {
            return fail();
        };
        let before = if definition.block == block {
            match (definition.position, position) {
                (None, _) | (Some(_), None) => true,
                (Some(defined), Some(used)) => defined < used,
            }
        } else {
            dominates(definition.block, block)
        };
        if before { Ok(()) } else { fail() }
    };
    for (index, block) in function.blocks.iter().enumerate() {
        if dominators[index].is_none() {
            continue;
        }
        for (position, instruction) in block.instructions.iter().enumerate() {
            for value in instruction_operands(function, instruction) {
                check(value, index, Some(position))?;
            }
        }
        for value in block.terminator.operands() {
            check(value, index, None)?;
        }
    }
    loop_inputs(function, &predecessors)
}

/// Every content value: entry contents, the new contents of writes, calls,
/// rebindings and holds, and the block parameters standing for a root.
fn content_values(function: &IrFunction) -> HashSet<IrValueId> {
    let mut contents = HashSet::new();
    for block in &function.blocks {
        for ((value, _), role) in block.parameters.iter().zip(&block.parameter_roles) {
            if matches!(role.of, IrParameterOf::Content(_)) {
                contents.insert(*value);
            }
        }
        for instruction in &block.instructions {
            if let IrInstruction::Analysis(instruction) = instruction {
                contents.extend(instruction.new_contents().iter().map(|write| write.content));
            }
        }
    }
    contents
}

/// [`IrInvariant::ContentOperand`].
fn contents(function: &IrFunction) -> Result<(), IrViolation> {
    let contents = content_values(function);
    for (index, block) in function.blocks.iter().enumerate() {
        for instruction in &block.instructions {
            if matches!(instruction, IrInstruction::Analysis(analysis) if analysis.is_proof()) {
                continue;
            }
            if let Some(value) = instruction_operands(function, instruction)
                .into_iter()
                .find(|value| contents.contains(value))
            {
                return Err(violation(
                    IrInvariant::ContentOperand,
                    Some(index),
                    Some(value),
                ));
            }
        }
        let uses = match &block.terminator {
            IrTerminator::Jump { .. } | IrTerminator::Unreachable => Vec::new(),
            other => other.operands(),
        };
        if let Some(value) = uses.into_iter().find(|value| contents.contains(value)) {
            return Err(violation(
                IrInvariant::ContentOperand,
                Some(index),
                Some(value),
            ));
        }
    }
    Ok(())
}

/// [`IrInvariant::NewContents`]: the roots given new contents are exactly the
/// roots the write, call or hold may reach, each once.
fn new_contents(function: &IrFunction) -> Result<(), IrViolation> {
    for (index, block) in function.blocks.iter().enumerate() {
        for instruction in &block.instructions {
            let IrInstruction::Analysis(instruction) = instruction else {
                continue;
            };
            let reached = match instruction {
                IrAnalysisInstruction::Write { place, .. } => {
                    let Some(place) = function.analysis.places.get(place.index()) else {
                        return Err(violation(IrInvariant::NewContents, Some(index), None));
                    };
                    place.possible_roots.clone()
                }
                IrAnalysisInstruction::Call { call, .. } => call
                    .arguments
                    .iter()
                    .filter_map(|argument| argument.reference.as_ref())
                    .filter(|reference| reference.written)
                    .flat_map(|reference| reference.roots.iter().copied())
                    .collect(),
                _ => continue,
            };
            let reached = reached.into_iter().collect::<HashSet<_>>();
            let mut given = HashMap::new();
            for write in instruction.new_contents() {
                *given.entry(write.root).or_insert(0_usize) += 1;
            }
            let exact = given.len() == reached.len()
                && given
                    .iter()
                    .all(|(root, count)| *count == 1 && reached.contains(root));
            if !exact {
                return Err(violation(IrInvariant::NewContents, Some(index), None));
            }
        }
    }
    Ok(())
}

/// [`IrInvariant::TrivialParameter`].
fn trivial_parameters(function: &IrFunction) -> Result<(), IrViolation> {
    let mut incoming: Vec<Vec<HashSet<IrValueId>>> = function
        .blocks
        .iter()
        .map(|block| vec![HashSet::new(); block.parameters.len()])
        .collect();
    for (index, block) in function.blocks.iter().enumerate() {
        if let IrTerminator::Jump {
            target, arguments, ..
        } = &block.terminator
        {
            let Some(parameters) = incoming.get_mut(target.index()) else {
                return Err(violation(IrInvariant::Phase, Some(index), None));
            };
            if parameters.len() != arguments.len() {
                return Err(violation(IrInvariant::Phase, Some(index), None));
            }
            for (parameter, argument) in parameters.iter_mut().zip(arguments) {
                parameter.insert(*argument);
            }
        }
    }
    for (index, block) in function.blocks.iter().enumerate() {
        for (((value, _), role), arguments) in block
            .parameters
            .iter()
            .zip(&block.parameter_roles)
            .zip(&incoming[index])
        {
            let others = arguments
                .iter()
                .filter(|argument| *argument != value)
                .count();
            if others <= 1 && !function.analysis.counted_binder(index, role) {
                return Err(violation(
                    IrInvariant::TrivialParameter,
                    Some(index),
                    Some(*value),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
