//! Representing: from the expanded phase to the run phase.
//!
//! Every root gets its storage and every type its target form, in one step,
//! because an address type names only a target type. A root held as a value
//! is its contents: a write of the whole root makes the written value its
//! content, and a read of it is the content that reaches the read, so both
//! leave no instruction. Storage the function does not own, such as what an
//! incoming reference names, has no content as a value; its content
//! parameters and their arguments are removed. The function then takes the
//! signature, calls and block parameters today's lowering gives it: one
//! parameter for each checked parameter, each call to its physical callee,
//! and each join's parameters in the order of their bindings. A context
//! start runs a wrapper synthesized as today's lowering synthesizes it.

use std::collections::HashMap;

use super::super::builder::{
    LoweringContext, ParameterFacts, await_site, collect_addressed_bindings, context_wrapper,
    join_description, lower_parameter_type, lower_source_mode,
};
use super::super::lower_type;
use super::RewriteFailure;
use super::expand::Layout;
use crate::semantic::{CheckedFunction, CheckedPlaceRoot};
use crate::{
    IrAnalysisInstruction, IrAnalysisTables, IrBlockId, IrFunction, IrInstruction, IrOperation,
    IrNodeId, IrParameterOf, IrPhase, IrRootId, IrRootKey, IrSourceCall, IrSourceSignature,
    IrTerminator, IrType, IrValueId, NodePath, OverlapLowering,
};

/// How a root's contents are held.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Storage {
    /// As SSA values: each content is the value last committed.
    Value,
    /// In storage the function does not own as values.
    Memory,
}

/// The content of each root at one point, by root id.
type State = Vec<Option<IrValueId>>;

/// Represents `function`, the physical function `index` of `checked`, whose
/// symbol is `symbol`, as today's lowering lowers it under `overlap`.
pub(crate) fn represent<'c>(
    function: &mut IrFunction,
    layout: &mut Layout,
    checked: &CheckedFunction,
    context: &LoweringContext<'c>,
    overlap: OverlapLowering,
    index: usize,
    symbol: &'c str,
) -> Result<(), RewriteFailure> {
    super::expect_phase(function, IrPhase::Expanded)?;
    if !collect_addressed_bindings(checked).is_empty() {
        return Err(RewriteFailure::Unsupported("addressed binding"));
    }
    let reference_parameters = checked
        .parameters
        .iter()
        .filter(|parameter| parameter.mode.is_reference())
        .map(|parameter| parameter.binding)
        .collect::<Vec<_>>();
    let storage = function
        .analysis
        .roots
        .iter()
        .map(|root| match root.key {
            IrRootKey::Holder(_) => Storage::Value,
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))
                if !reference_parameters.contains(&binding) =>
            {
                Storage::Value
            }
            IrRootKey::Storage(_) => Storage::Memory,
        })
        .collect::<Vec<_>>();

    // The signature: one parameter for each checked parameter, which is the
    // entry content of the root its binding's value is.
    let mut parameters = Vec::with_capacity(checked.parameters.len());
    let mut entry_values = HashMap::new();
    for parameter in &checked.parameters {
        let ty = lower_parameter_type(context.erasure, parameter, context.nominals)
            .map_err(RewriteFailure::Lowering)?;
        let value = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::Malformed)?;
        function.values.push(ty);
        parameters.push((value, ty));
        let facts = ParameterFacts::of(checked, parameter);
        for (holds, list) in [
            (facts.readonly, &mut function.readonly_reference_parameters),
            (facts.whole_read, &mut function.whole_read_reference_parameters),
            (facts.whole_write, &mut function.whole_write_reference_parameters),
            (facts.box_keeping, &mut function.box_keeping_reference_parameters),
        ] {
            if holds {
                list.push(value);
            }
        }
        let key = if parameter.mode.is_reference() {
            IrRootKey::Holder(parameter.binding)
        } else {
            IrRootKey::Storage(CheckedPlaceRoot::Binding(parameter.binding))
        };
        entry_values.insert(key, value);
    }

    let mut representation = Representation {
        function,
        context,
        checked,
        overlap,
        symbol,
        storage,
        entry_values,
        substitute: HashMap::new(),
        source_calls: Vec::new(),
        awaited: HashMap::new(),
    };
    representation.awaited_types()?;
    let entry_states = representation.entry_states()?;
    for (block, state) in entry_states.into_iter().enumerate() {
        representation.block(block, state.unwrap_or_default())?;
    }
    representation.remove_memory_parameters()?;
    representation.order_parameters()?;
    let Representation {
        function,
        substitute,
        source_calls,
        ..
    } = representation;

    let resolve = |mut value: IrValueId| {
        while let Some(next) = substitute.get(&value) {
            value = *next;
        }
        value
    };
    function.source_calls = source_calls;
    function.remap_values(resolve);
    for counted in &mut layout.counted {
        counted.lower = resolve(counted.lower);
        counted.upper = resolve(counted.upper);
    }
    let types = std::mem::take(&mut function.analysis.types);
    for ty in &mut function.values {
        *ty = lowered(*ty, &types, context)?;
    }
    for block in &mut function.blocks {
        for (_, ty) in &mut block.parameters {
            *ty = lowered(*ty, &types, context)?;
        }
        for instruction in &mut block.instructions {
            if let IrInstruction::Define { ty, operation, .. } = instruction {
                *ty = lowered(*ty, &types, context)?;
                for shared in operation.shared_types_mut() {
                    *shared = lowered(*shared, &types, context)?;
                }
            }
        }
        block.origins.clear();
        block.parameter_roles.clear();
    }
    function.parameters = parameters;
    function.result = *context
        .function_results
        .get(index)
        .ok_or(RewriteFailure::Malformed)?;
    function.name = symbol.to_owned();
    function.analysis = IrAnalysisTables::default();
    function.waits = checked.waiting.waits;
    function.source_signature = Some(IrSourceSignature {
        parameters: checked
            .parameters
            .iter()
            .map(|parameter| lower_source_mode(parameter.mode))
            .collect(),
        result: lower_source_mode(checked.result_mode),
    });
    function.phase = IrPhase::Run;
    Ok(())
}

/// The run-phase form of an analysis-phase type.
fn lowered(
    ty: IrType,
    types: &[crate::semantic::CheckedType],
    context: &LoweringContext<'_>,
) -> Result<IrType, RewriteFailure> {
    match ty {
        IrType::Checked(checked) => {
            let checked = types.get(checked.index()).ok_or(RewriteFailure::Malformed)?;
            lower_type(context.erasure, *checked).map_err(RewriteFailure::Lowering)
        }
        other => Ok(other),
    }
}

struct Representation<'f, 'c> {
    function: &'f mut IrFunction,
    context: &'f LoweringContext<'c>,
    checked: &'f CheckedFunction,
    overlap: OverlapLowering,
    symbol: &'c str,
    storage: Vec<Storage>,
    /// The value each entry content stands for: a parameter.
    entry_values: HashMap<IrRootKey, IrValueId>,
    /// The value each removed value stands for.
    substitute: HashMap<IrValueId, IrValueId>,
    source_calls: Vec<IrSourceCall>,
    /// The type of each bound context start's awaited result.
    awaited: HashMap<IrValueId, IrType>,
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

impl Representation<'_, '_> {
    fn node(&self, node: IrNodeId) -> Result<&NodePath, RewriteFailure> {
        self.function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::Malformed)
    }

    /// The physical function the call occurrence `site` selects.
    fn callee(&self, site: IrNodeId) -> Result<u32, RewriteFailure> {
        let site = self.node(site)?;
        self.context
            .physical_calls
            .iter()
            .find_map(|(path, target)| (path == site).then_some(*target))
            .ok_or(RewriteFailure::Malformed)
    }

    /// The declared result of physical function `callee`.
    fn result_of(&self, callee: u32) -> Result<IrType, RewriteFailure> {
        self.context
            .function_results
            .get(callee as usize)
            .copied()
            .ok_or(RewriteFailure::Malformed)
    }

    /// Notes the result type each bound context start's await defines,
    /// which the start's callee declares.
    fn awaited_types(&mut self) -> Result<(), RewriteFailure> {
        for block in &self.function.blocks {
            for instruction in &block.instructions {
                if let IrInstruction::Analysis(IrAnalysisInstruction::ContextStart {
                    start,
                    call,
                    bound: true,
                    ..
                }) = instruction
                {
                    let ty = self.result_of(self.callee(call.site)?)?;
                    self.awaited.insert(*start, ty);
                }
            }
        }
        Ok(())
    }

    fn storage(&self, root: IrRootId) -> Result<Storage, RewriteFailure> {
        self.storage
            .get(root.index())
            .copied()
            .ok_or(RewriteFailure::Malformed)
    }

    /// The contents reaching each block's entry, by reverse postorder: a
    /// block parameter for each root it carries, and for every other root
    /// the content every incoming edge carries alike, so any edge already
    /// walked gives it.
    fn entry_states(&self) -> Result<Vec<Option<State>>, RewriteFailure> {
        let blocks = &self.function.blocks;
        let count = blocks.len();
        let mut order = Vec::with_capacity(count);
        let mut visited = vec![false; count];
        let mut stack = vec![(0_usize, 0_usize)];
        visited[0] = true;
        while let Some((block, cursor)) = stack.last_mut() {
            let next = successors(&blocks[*block].terminator);
            if let Some(successor) = next.get(*cursor).map(|target| target.index()) {
                *cursor += 1;
                if successor < count && !visited[successor] {
                    visited[successor] = true;
                    stack.push((successor, 0));
                }
            } else {
                order.push(*block);
                stack.pop();
            }
        }
        order.reverse();
        let mut predecessors = vec![Vec::new(); count];
        for (block, body) in blocks.iter().enumerate() {
            for successor in successors(&body.terminator) {
                predecessors
                    .get_mut(successor.index())
                    .ok_or(RewriteFailure::Malformed)?
                    .push(block);
            }
        }
        let roots = self.function.analysis.roots.len();
        let mut entries: Vec<Option<State>> = vec![None; count];
        let mut exits: Vec<Option<State>> = vec![None; count];
        for block in order {
            let mut state = predecessors[block]
                .iter()
                .find_map(|predecessor| exits[*predecessor].clone())
                .unwrap_or_else(|| vec![None; roots]);
            let body = &blocks[block];
            for ((value, _), role) in body.parameters.iter().zip(&body.parameter_roles) {
                if let IrParameterOf::Content(root) = role.of {
                    *state.get_mut(root.index()).ok_or(RewriteFailure::Malformed)? = Some(*value);
                }
            }
            entries[block] = Some(state.clone());
            for instruction in &body.instructions {
                if let IrInstruction::Analysis(analysis) = instruction {
                    for write in analysis.new_contents() {
                        *state
                            .get_mut(write.root.index())
                            .ok_or(RewriteFailure::Malformed)? = Some(write.content);
                    }
                }
            }
            exits[block] = Some(state);
        }
        Ok(entries)
    }

    /// The root a place names as a whole, where it has no steps.
    fn whole_root(&self, place: crate::IrPlaceId) -> Result<Option<IrRootId>, RewriteFailure> {
        let place = self
            .function
            .analysis
            .places
            .get(place.index())
            .ok_or(RewriteFailure::Malformed)?;
        Ok(place.steps.is_empty().then_some(place.base))
    }

    /// Rewrites one block's instructions from the contents at its entry.
    fn block(&mut self, block: usize, mut state: State) -> Result<(), RewriteFailure> {
        let instructions = std::mem::take(&mut self.function.blocks[block].instructions);
        let mut rewritten = Vec::with_capacity(instructions.len());
        for instruction in instructions {
            let analysis = match instruction {
                IrInstruction::Analysis(analysis) => analysis,
                other => {
                    rewritten.push(other);
                    continue;
                }
            };
            let new_contents = analysis.new_contents();
            match analysis {
                IrAnalysisInstruction::EntryContent { result, root } => {
                    if self.storage(root)? == Storage::Value {
                        let key = self.function.analysis.roots[root.index()].key;
                        let value = *self
                            .entry_values
                            .get(&key)
                            .ok_or(RewriteFailure::Malformed)?;
                        self.substitute.insert(result, value);
                    }
                }
                IrAnalysisInstruction::Write {
                    place,
                    value,
                    new_contents,
                    ..
                } => {
                    let root = self
                        .whole_root(place)?
                        .ok_or(RewriteFailure::Unsupported("a write below a root"))?;
                    if self.storage(root)? != Storage::Value {
                        return Err(RewriteFailure::Unsupported("a write to storage"));
                    }
                    let [content] = new_contents.as_slice() else {
                        return Err(RewriteFailure::Malformed);
                    };
                    self.substitute.insert(content.content, value);
                }
                IrAnalysisInstruction::Read { result, place } => {
                    let root = self
                        .whole_root(place)?
                        .ok_or(RewriteFailure::Unsupported("a read below a root"))?;
                    if self.storage(root)? != Storage::Value {
                        return Err(RewriteFailure::Unsupported("a read of storage"));
                    }
                    let content = state
                        .get(root.index())
                        .copied()
                        .flatten()
                        .ok_or(RewriteFailure::Malformed)?;
                    self.substitute.insert(result, content);
                }
                IrAnalysisInstruction::Call { result, call } => {
                    if !call.new_contents.is_empty() || call.tail_transfer {
                        return Err(RewriteFailure::Unsupported("a call that writes or transfers"));
                    }
                    let site = self.node(call.site)?.clone();
                    let callee = self.callee(call.site)?;
                    let ty = self.result_of(callee)?;
                    *self
                        .function
                        .values
                        .get_mut(result.index())
                        .ok_or(RewriteFailure::Malformed)? = ty;
                    if call.arguments.iter().any(|argument| argument.reference.is_some()) {
                        return Err(RewriteFailure::Unsupported("a reference argument"));
                    }
                    rewritten.push(IrInstruction::Define {
                        result,
                        ty,
                        operation: IrOperation::Call {
                            function: callee,
                            arguments: call.arguments.iter().map(|argument| argument.value).collect(),
                        },
                    });
                    self.source_calls.push(IrSourceCall {
                        origin: site,
                        result,
                        arguments: call
                            .arguments
                            .iter()
                            .map(|argument| argument.source)
                            .collect(),
                        returned_borrow_argument: call.returned_borrow_argument,
                    });
                }
                IrAnalysisInstruction::Literal { .. } => return Err(RewriteFailure::Unsupported("literal")),
                IrAnalysisInstruction::Take { .. } => return Err(RewriteFailure::Unsupported("take")),
                IrAnalysisInstruction::Borrow { .. } => return Err(RewriteFailure::Unsupported("borrow")),
                IrAnalysisInstruction::Rebind { .. } => return Err(RewriteFailure::Unsupported("rebind")),
                IrAnalysisInstruction::Construct { .. } => {
                    return Err(RewriteFailure::Unsupported("construct"));
                }
                IrAnalysisInstruction::Destructure { .. } => {
                    return Err(RewriteFailure::Unsupported("destructure"));
                }
                IrAnalysisInstruction::Project { .. } => return Err(RewriteFailure::Unsupported("project")),
                IrAnalysisInstruction::Hold { .. } => return Err(RewriteFailure::Unsupported("hold")),
                IrAnalysisInstruction::Await { .. } => return Err(RewriteFailure::Unsupported("await")),
                IrAnalysisInstruction::Release { .. } => return Err(RewriteFailure::Unsupported("release")),
                IrAnalysisInstruction::Discard { .. } => return Err(RewriteFailure::Unsupported("discard")),
                IrAnalysisInstruction::ContextStart {
                    start,
                    call,
                    bound,
                    drops,
                } => {
                    if !call.new_contents.is_empty()
                        || call.arguments.iter().any(|argument| argument.reference.is_some())
                    {
                        return Err(RewriteFailure::Malformed);
                    }
                    let callee = self.callee(call.site)?;
                    let arguments = call
                        .arguments
                        .iter()
                        .map(|argument| argument.value)
                        .collect::<Vec<_>>();
                    let types = arguments
                        .iter()
                        .map(|value| {
                            let ty = *self
                                .function
                                .values
                                .get(value.index())
                                .ok_or(RewriteFailure::Malformed)?;
                            lowered(ty, &self.function.analysis.types, self.context)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let function = context_wrapper(
                        *self.context,
                        self.symbol,
                        self.overlap,
                        callee,
                        &types,
                        (!bound).then_some(drops.as_slice()),
                    )
                    .map_err(RewriteFailure::Lowering)?;
                    let operation = if bound {
                        IrOperation::ContextStartBound {
                            function,
                            arguments,
                        }
                    } else {
                        IrOperation::ContextStart {
                            function,
                            arguments,
                        }
                    };
                    rewritten.push(IrInstruction::Define {
                        result: start,
                        ty: IrType::Unit,
                        operation,
                    });
                }
                IrAnalysisInstruction::ContextAwait {
                    result,
                    start,
                    statement,
                } => {
                    let ty = *self.awaited.get(&start).ok_or(RewriteFailure::Malformed)?;
                    *self
                        .function
                        .values
                        .get_mut(result.index())
                        .ok_or(RewriteFailure::Malformed)? = ty;
                    let site = await_site(self.context.wait_report_sources, self.node(statement)?);
                    rewritten.push(IrInstruction::Define {
                        result,
                        ty,
                        operation: IrOperation::ContextAwait { start, site },
                    });
                }
                IrAnalysisInstruction::ContextJoin { result, exit } => {
                    let awaits = self
                        .checked
                        .waiting
                        .context_awaits
                        .iter()
                        .map(|planned| (planned.statement.clone(), planned.before))
                        .collect::<Vec<_>>();
                    let site = join_description(
                        &self.checked.waiting.context_starts,
                        &awaits,
                        self.context.wait_report_sources,
                        self.node(exit)?,
                    );
                    rewritten.push(IrInstruction::Define {
                        result,
                        ty: IrType::Unit,
                        operation: IrOperation::ContextJoin { site },
                    });
                }
                IrAnalysisInstruction::Proof(_) => return Err(RewriteFailure::Malformed),
            }
            for write in new_contents {
                *state
                    .get_mut(write.root.index())
                    .ok_or(RewriteFailure::Malformed)? = Some(write.content);
            }
        }
        self.function.blocks[block].instructions = rewritten;
        match &self.function.blocks[block].terminator {
            IrTerminator::Match {
                enum_type: crate::IrEnumType::Source(_),
                ..
            } => Err(RewriteFailure::Unsupported("a match on an enum")),
            _ => Ok(()),
        }
    }

    /// Removes the content parameters of roots held in storage, with their
    /// incoming arguments.
    fn remove_memory_parameters(&mut self) -> Result<(), RewriteFailure> {
        let mut kept = Vec::with_capacity(self.function.blocks.len());
        for block in &self.function.blocks {
            kept.push(
                block
                    .parameter_roles
                    .iter()
                    .map(|role| match role.of {
                        IrParameterOf::Content(root) => {
                            self.storage(root).map(|storage| storage == Storage::Value)
                        }
                        IrParameterOf::Delivered => Ok(true),
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }
        self.permute_parameters(|block| {
            kept[block]
                .iter()
                .enumerate()
                .filter(|(_, kept)| **kept)
                .map(|(position, _)| position)
                .collect()
        })
    }

    /// Puts each block's parameters in today's order: a value initializer's
    /// delivered value first, then one for each binding by binding id.
    fn order_parameters(&mut self) -> Result<(), RewriteFailure> {
        let roots = &self.function.analysis.roots;
        let keys = self
            .function
            .blocks
            .iter()
            .map(|block| {
                block
                    .parameter_roles
                    .iter()
                    .map(|role| match role.of {
                        IrParameterOf::Delivered => Ok((0_u8, 0_u32)),
                        IrParameterOf::Content(root) => match roots.get(root.index()).map(|root| root.key) {
                            Some(
                                IrRootKey::Holder(binding)
                                | IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)),
                            ) => Ok((1, binding.0)),
                            _ => Err(RewriteFailure::Malformed),
                        },
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.permute_parameters(|block| {
            let mut positions = (0..keys[block].len()).collect::<Vec<_>>();
            positions.sort_by_key(|position| keys[block][*position]);
            positions
        })
    }

    /// Gives every block the parameters `select` lists, by their old
    /// positions, and every jump the matching arguments.
    fn permute_parameters(
        &mut self,
        select: impl Fn(usize) -> Vec<usize>,
    ) -> Result<(), RewriteFailure> {
        let selections = (0..self.function.blocks.len()).map(&select).collect::<Vec<_>>();
        for block in &mut self.function.blocks {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &mut block.terminator
            {
                let selection = selections
                    .get(target.index())
                    .ok_or(RewriteFailure::Malformed)?;
                *arguments = selection
                    .iter()
                    .map(|position| arguments.get(*position).copied())
                    .collect::<Option<Vec<_>>>()
                    .ok_or(RewriteFailure::Malformed)?;
            }
        }
        for (block, selection) in self.function.blocks.iter_mut().zip(&selections) {
            block.parameters = selection
                .iter()
                .map(|position| block.parameters.get(*position).copied())
                .collect::<Option<Vec<_>>>()
                .ok_or(RewriteFailure::Malformed)?;
            block.parameter_roles = selection
                .iter()
                .map(|position| block.parameter_roles.get(*position).copied())
                .collect::<Option<Vec<_>>>()
                .ok_or(RewriteFailure::Malformed)?;
        }
        Ok(())
    }
}
