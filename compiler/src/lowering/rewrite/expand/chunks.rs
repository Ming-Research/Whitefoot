//! Range splits [PAR-2]. Today's lowering outlines a counted loop the
//! checker permits into a synthesized chunk, which a synthesized splitter
//! calls over halves of the index range, and calls the splitter where the
//! loop stood. This step outlines each such loop's blocks, in the order the
//! layout gives them, into a chunk in the expanded phase, and leaves a
//! placeholder where the loop stood. Whether the chunk's frame fits, and so
//! whether the loop is split at all, is decided once types have their target
//! form.

use std::collections::{HashMap, HashSet};

use super::{CountedLoop, Layout, Regions, RewriteFailure, intern, whole_place};
use crate::semantic::model::IntegerType;
use crate::semantic::{
    BindingId, CheckedFunction, CheckedPlaceMap, CheckedPlaceRoot, CheckedPlaceStep, CheckedResolvedPlace,
    CheckedStatement, CheckedType,
    FunctionPermissions, IndexedReduction, LoopActualization, LoopPermission,
};
use crate::{
    IrAnalysisInstruction, IrBlock, IrBlockId, IrFunction, IrInstruction, IrNewContent, IrOrigin,
    IrParameterOf, IrPlace, IrPlaceId, IrRegionId, IrRegionKind, IrRootId, IrRootKey, IrStep,
    IrSynthesis, IrTerminator, IrType, IrValueId, NodePath, OverlapLowering,
};

/// One counted loop outlined into its chunk.
#[derive(Clone, Debug)]
pub(crate) struct Outlined {
    /// The chunk, in the expanded phase. Its parameters are the seed, the
    /// lower and the upper endpoint; each capture's content comes in by an
    /// entry content.
    pub(crate) function: IrFunction,
    /// The chunk's blocks are in today's order already; its counted loops.
    pub(crate) layout: Layout,
    /// The root of each binding in scope at the loop but the accumulator,
    /// in binding order: the chunk's captures before any is pruned.
    pub(crate) captures: Vec<IrRootId>,
    pub(crate) actualization: LoopActualization,
    /// The loop statement, which the actualization ledger names.
    pub(crate) statement: NodePath,
    /// Where the loop's blocks stood in the function's layout, which a
    /// refused split puts them back at.
    pub(crate) position: usize,
    /// Where the loop's counted ranges stood among the function's, which a
    /// refused split puts them back at.
    pub(crate) counted_at: usize,
    /// The indexed families whose cells each leaf keeps private, in the
    /// order the loop's permission lists them.
    pub(crate) indexed: Vec<OutlinedFamily>,
}

/// One indexed family of an outlined loop [PAR-2]: the place of its run in
/// the function and in the chunk, which the families of one run share, and
/// the storage the run resolves to [OWN-7].
#[derive(Clone, Debug)]
pub(crate) struct OutlinedFamily {
    pub(crate) run: IrPlaceId,
    pub(crate) family: IndexedReduction,
    pub(crate) resolved: CheckedResolvedPlace,
}

/// One counted loop a range split outlines: its region, the permission
/// that splits it, how the split combines its leaves, and the candidate it
/// is nested in, whose chunk it is outlined from.
#[derive(Clone, Copy)]
pub(super) struct Candidate<'p> {
    pub(super) region: IrRegionId,
    permission: &'p LoopPermission,
    actualization: LoopActualization,
    enclosing: Option<usize>,
}

/// The bindings in scope at the statement `target` within `statements`, the
/// enclosing scopes' included, or `None` where `target` is not there.
fn scope_at(statements: &[CheckedStatement], target: &NodePath, scope: &mut Vec<BindingId>) -> bool {
    for statement in statements {
        if statement.ledger_path() == Some(target) {
            return true;
        }
        let mark = scope.len();
        let found = match statement {
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                arms.iter().any(|arm| {
                    scope.truncate(mark);
                    scope.extend(arm.binders.iter().map(|binder| binder.binding));
                    scope_at(&arm.body, target, scope)
                })
            }
            CheckedStatement::Loop { body, .. } => scope_at(body, target, scope),
            CheckedStatement::CountedRange { binder, body, .. } => {
                scope.push(*binder);
                scope_at(body, target, scope)
            }
            CheckedStatement::Atomic { targets, body, .. } => {
                scope.extend(targets.iter().map(|target| target.binding));
                scope_at(body, target, scope)
            }
            _ => false,
        };
        if found {
            return true;
        }
        scope.truncate(mark);
        match statement {
            CheckedStatement::Let { binding, .. }
            | CheckedStatement::PropagateLet { binding, .. }
            | CheckedStatement::ValueMatchLet { binding, .. } => scope.push(*binding),
            CheckedStatement::DestructuringLet { bindings, .. } => {
                scope.extend(bindings.iter().map(|(binding, _, _)| *binding));
            }
            _ => {}
        }
    }
    false
}

/// The root that stands for `binding` at a capture: the path a reference
/// variable holds, or the binding's own storage.
fn capture_root(function: &IrFunction, binding: BindingId) -> Result<IrRootId, RewriteFailure> {
    let roots = &function.analysis.roots;
    let index = roots
        .iter()
        .position(|root| root.key == IrRootKey::Holder(binding))
        .or_else(|| {
            roots
                .iter()
                .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        })
        .ok_or(RewriteFailure::malformed())?;
    IrRootId::from_index(index).ok_or(RewriteFailure::malformed())
}

/// The storage the run of an indexed family resolves to through `places`
/// [OWN-7], which today's lowering compares the family's cells by.
fn family_resolved(family: &IndexedReduction, places: &CheckedPlaceMap) -> Result<CheckedResolvedPlace, RewriteFailure> {
    let steps = family.root.path.iter().map(CheckedPlaceStep::place_step).collect::<Vec<_>>();
    match places.resolve(family.root.root, &steps).as_slice() {
        [place] => Ok(place.clone()),
        _ => Err(RewriteFailure::Unsupported("an indexed family's run that resolves to several places")),
    }
}

/// The place of the run an indexed family's cells are in, as the analysis
/// form roots it: a reference's referent or a binding's storage, then the
/// fields and `Box` contents to the run [PAR-2].
fn family_run(function: &mut IrFunction, family: &IndexedReduction) -> Result<IrPlaceId, RewriteFailure> {
    let CheckedPlaceRoot::Binding(binding) = family.root.root else {
        return Err(RewriteFailure::malformed());
    };
    let holder = function
        .analysis
        .roots
        .iter()
        .position(|root| root.key == IrRootKey::Holder(binding));
    let (base, mut steps, possible_roots) = match holder {
        Some(index) => {
            let base = IrRootId::from_index(index).ok_or(RewriteFailure::malformed())?;
            let possible = function
                .analysis
                .places
                .iter()
                .find(|place| place.base == base && place.steps.first() == Some(&IrStep::Referent))
                .map_or_else(|| vec![base], |place| place.possible_roots.clone());
            (base, vec![IrStep::Referent], possible)
        }
        None => {
            let base = storage_root(function, binding)?;
            (base, Vec::new(), vec![base])
        }
    };
    for step in &family.root.path {
        steps.push(match step {
            CheckedPlaceStep::Field(field) => IrStep::Field(*field),
            CheckedPlaceStep::BoxReferent(_) => IrStep::Deref,
            _ => return Err(RewriteFailure::Unsupported("an indexed family's run below an element or a payload")),
        });
    }
    let place = IrPlaceId::from_index(function.analysis.places.len()).ok_or(RewriteFailure::malformed())?;
    function.analysis.places.push(IrPlace {
        base,
        steps,
        possible_roots,
    });
    Ok(place)
}

fn storage_root(function: &IrFunction, binding: BindingId) -> Result<IrRootId, RewriteFailure> {
    function
        .analysis
        .roots
        .iter()
        .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        .and_then(IrRootId::from_index)
        .ok_or(RewriteFailure::malformed())
}

fn fresh(function: &mut IrFunction, ty: IrType) -> Result<IrValueId, RewriteFailure> {
    let value = IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
    function.values.push(ty);
    Ok(value)
}

fn root_type(function: &IrFunction, root: IrRootId) -> IrType {
    IrType::Checked(function.analysis.roots[root.index()].ty)
}

/// A new value of `root`'s type.
fn fresh_content(function: &mut IrFunction, root: IrRootId) -> Result<IrValueId, RewriteFailure> {
    let ty = root_type(function, root);
    fresh(function, ty)
}

/// The values an instruction defines.
fn results(instruction: &IrInstruction) -> Vec<IrValueId> {
    match instruction {
        IrInstruction::Define { result, .. } => vec![*result],
        IrInstruction::Analysis(analysis) => analysis.results(),
        IrInstruction::IndexedMark { .. }
        | IrInstruction::StoreSlice { .. }
        | IrInstruction::Store { .. }
        | IrInstruction::Drops(_) => Vec::new(),
    }
}

/// Each counted loop of `function` that today's lowering would split under
/// `overlap`, as `permissions` permit, with its actualization, in statement
/// order.
pub(super) fn candidates<'p>(
    function: &IrFunction,
    overlap: OverlapLowering,
    permissions: Option<&'p FunctionPermissions>,
) -> Result<Vec<Candidate<'p>>, RewriteFailure> {
    let mut candidates = Vec::new();
    if overlap != OverlapLowering::On {
        return Ok(candidates);
    }
    let Some(permissions) = permissions else {
        return Ok(candidates);
    };
    for (index, region) in function.analysis.regions.iter().enumerate() {
        let IrRegionKind::CountedLoop(_) = region.kind else {
            continue;
        };
        let node = region.node.ok_or(RewriteFailure::malformed())?;
        let path = function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())?;
        let Some(permission) = permissions
            .loops
            .iter()
            .find(|judged: &&LoopPermission| judged.statement == *path)
        else {
            continue;
        };
        let Some(actualization) = permission.actualization else {
            continue;
        };
        // A family that calls update reaches its cells through the blocks
        // its calls are given; one below an enum payload today's lowering
        // declines to split.
        for family in &permission.indexed {
            if !family.calls.is_empty() {
                return Err(RewriteFailure::Unsupported("a split whose indexed families calls update"));
            }
            if family.root.path.iter().any(|step| matches!(step, CheckedPlaceStep::Payload { .. })) {
                return Err(RewriteFailure::Unsupported("a split with an indexed family below a payload"));
            }
        }
        candidates.push(Candidate {
            region: IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?,
            permission,
            actualization,
            enclosing: None,
        });
    }
    // A candidate inside another is outlined from its chunk: the nearest
    // enclosing candidate's.
    for index in 0..candidates.len() {
        let mut parent = function.analysis.regions[candidates[index].region.index()].parent;
        while let Some(region) = parent {
            if let Some(enclosing) = candidates.iter().position(|candidate| candidate.region == region) {
                candidates[index].enclosing = Some(enclosing);
                break;
            }
            parent = function.analysis.regions[region.index()].parent;
        }
        if let Some(enclosing) = candidates[index].enclosing
            && !(candidates[index].permission.indexed.is_empty() && candidates[enclosing].permission.indexed.is_empty())
        {
            return Err(RewriteFailure::Unsupported("a split inside a split with indexed families"));
        }
    }
    Ok(candidates)
}

/// Outlines each of `candidates` ([`candidates`]) into a chunk in `layout`,
/// leaving a placeholder where it stood. Gives the blocks the chunks took,
/// which [`remove_blocks`] then removes.
pub(super) fn outline(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    layout: &mut Layout,
    candidates: Vec<Candidate<'_>>,
) -> Result<HashSet<IrBlockId>, RewriteFailure> {
    let mut removed = HashSet::new();
    let outlining = Outlining {
        checked,
        regions,
        statements,
        candidates: &candidates,
    };
    let mut outlined = Vec::new();
    for index in (0..candidates.len()).filter(|index| candidates[*index].enclosing.is_none()) {
        let chunk = u32::try_from(outlined.len()).map_err(|_| RewriteFailure::malformed())?;
        outlined.push(outline_tree(function, &outlining, layout, index, chunk, &mut removed)?);
    }
    layout.chunks = outlined;
    Ok(removed)
}

/// What outlining reads besides the function and its layout.
struct Outlining<'o, 'p> {
    checked: &'o CheckedFunction,
    regions: &'o Regions,
    statements: &'o HashMap<&'o NodePath, &'o CheckedStatement>,
    candidates: &'o [Candidate<'p>],
}

/// Outlines candidate `index` into chunk number `chunk` of the function or
/// chunk it is nested in, the candidates nested in it first, as today's
/// lowering builds an inner loop's chunk while it builds the outer one's.
fn outline_tree(
    function: &mut IrFunction,
    outlining: &Outlining<'_, '_>,
    layout: &mut Layout,
    index: usize,
    chunk: u32,
    removed: &mut HashSet<IrBlockId>,
) -> Result<Outlined, RewriteFailure> {
    let mut nested = Vec::new();
    for inner in (0..outlining.candidates.len()).filter(|inner| outlining.candidates[*inner].enclosing == Some(index)) {
        let number = u32::try_from(nested.len()).map_err(|_| RewriteFailure::malformed())?;
        nested.push(outline_tree(function, outlining, layout, inner, number, removed)?);
    }
    outline_one(
        function,
        outlining.checked,
        outlining.regions,
        outlining.statements,
        layout,
        outlining.candidates[index],
        chunk,
        nested,
        removed,
    )
}

/// [PAR-2] a chunk writes through a borrow of a place in scope at its loop,
/// `scope`, only where the loop `permission` splits writes it, as today's
/// lowering builds a chunk; the chunks of the loops in it included, which it
/// builds inside the chunk.
fn narrow_borrows(outlined: &mut IrFunction, nested: &mut [Outlined], scope: &[BindingId], permission: &LoopPermission) {
    for instruction in outlined.blocks.iter_mut().flat_map(|block| &mut block.instructions) {
        if let IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
            writable: writable @ Some(true),
            write_places,
            ..
        }) = instruction
            && write_places.iter().any(|place| {
                matches!(place.root, CheckedPlaceRoot::Binding(binding) if scope.contains(&binding))
                    && !permission.writes_overlap(place)
            })
        {
            *writable = Some(false);
        }
    }
    for inner in nested {
        narrow_borrows(&mut inner.function, &mut inner.layout.chunks, scope, permission);
    }
}

/// Outlines the counted loop region `region` into chunk number `chunk`,
/// with the chunks of the loops nested in it, `nested`, outlined already,
/// noting the blocks it takes from `function` in `removed`.
#[allow(clippy::too_many_arguments)]
fn outline_one(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    layout: &mut Layout,
    Candidate {
        region,
        permission,
        actualization,
        ..
    }: Candidate<'_>,
    chunk: u32,
    mut nested: Vec<Outlined>,
    removed: &mut HashSet<IrBlockId>,
) -> Result<Outlined, RewriteFailure> {
    let node = function.analysis.regions[region.index()]
        .node
        .ok_or(RewriteFailure::malformed())?;
    let path = function
        .analysis
        .nodes
        .get(node.index())
        .ok_or(RewriteFailure::malformed())?
        .clone();
    let Some(CheckedStatement::CountedRange { binder, .. }) = statements.get(&path).copied() else {
        return Err(RewriteFailure::malformed());
    };
    let origin = IrOrigin {
        node,
        statement: region,
    };
    let exit = *regions.own[region.index()]
        .last()
        .ok_or(RewriteFailure::malformed())?;
    let counted_index = layout
        .counted
        .iter()
        .position(|counted| counted.continuation == exit)
        .ok_or(RewriteFailure::Unsupported("a split loop no iteration completes"))?;
    let CountedLoop {
        blocks: range,
        lower,
        upper,
        ..
    } = layout.counted[counted_index].clone();
    let taken = layout.order[range.clone()].to_vec();
    // A loop nested in this one stood among its blocks and counted loops,
    // which the chunk's layout numbers from its entry.
    for inner in &mut nested {
        if inner.position < range.start || inner.position > range.end || inner.counted_at > layout.counted.len() {
            return Err(RewriteFailure::malformed());
        }
        inner.position = inner.position - range.start + 1;
        inner.counted_at = layout.counted[..inner.counted_at]
            .iter()
            .filter(|counted| counted.blocks.start >= range.start && counted.blocks.end <= range.end)
            .count();
    }
    let header = *taken.first().ok_or(RewriteFailure::malformed())?;
    let entry = function.analysis.regions[region.index()].entry;

    // The captures: every binding in scope at the loop, by binding id, but
    // the accumulator, which the seed stands for.
    let mut scope = checked
        .parameters
        .iter()
        .map(|parameter| parameter.binding)
        .collect::<Vec<_>>();
    if !scope_at(checked.body.as_deref().unwrap_or_default(), &path, &mut scope) {
        return Err(RewriteFailure::malformed());
    }
    let accumulator = match actualization {
        LoopActualization::IndependentMap => None,
        LoopActualization::Reduction { accumulator, .. } => Some(accumulator),
    };
    scope.retain(|binding| Some(*binding) != accumulator);
    scope.sort_by_key(|binding| binding.0);
    scope.dedup();
    let captures = scope
        .iter()
        .map(|binding| capture_root(function, *binding))
        .collect::<Result<Vec<_>, _>>()?;
    let binder = storage_root(function, *binder)?;
    let accumulator = accumulator
        .map(|binding| storage_root(function, binding))
        .transpose()?;

    // Every edge of the loop's blocks stays among them but the exit's.
    let position = taken
        .iter()
        .enumerate()
        .map(|(position, block)| (*block, position + 1))
        .collect::<HashMap<_, _>>();
    let header_block = &function.blocks[header.index()];
    let header_parameters = header_block.parameters.clone();
    let header_roles = header_block.parameter_roles.clone();
    if !function.blocks[exit.index()].parameters.is_empty() {
        return Err(RewriteFailure::Unsupported("a split loop whose exit joins"));
    }

    // Each indexed family's run, by a place the function and the chunk
    // share.
    let places = (!permission.indexed.is_empty()).then(|| CheckedPlaceMap::for_function(checked));
    let mut indexed: Vec<OutlinedFamily> = Vec::with_capacity(permission.indexed.len());
    for family in &permission.indexed {
        let resolved = family_resolved(family, places.as_ref().ok_or(RewriteFailure::malformed())?)?;
        // The families of one run share its length, as today's lowering
        // shares it among the families whose runs resolve alike.
        let run = match indexed
            .iter()
            .find(|seen| seen.resolved.path.len() == resolved.path.len() && seen.resolved.contains(&resolved))
        {
            Some(seen) => seen.run,
            None => family_run(function, family)?,
        };
        indexed.push(OutlinedFamily {
            run,
            family: family.clone(),
            resolved,
        });
    }

    // The chunk: a copy of the function's tables and values, with the
    // loop's blocks after an entry that takes the captures' contents.
    let mut outlined = function.clone();
    outlined.synthesis = Some(IrSynthesis::Chunk);
    outlined.source_calls = Vec::new();
    outlined.counted_ranges = Vec::new();
    outlined.overlaps = Vec::new();
    let u64_type = IrType::Checked(intern(&mut outlined, CheckedType::Integer(IntegerType::U64))?);
    let seed_type = match accumulator {
        Some(root) => root_type(&outlined, root),
        None => IrType::Checked(intern(&mut outlined, CheckedType::Unit)?),
    };
    let seed = fresh(&mut outlined, seed_type)?;
    let lower_parameter = fresh(&mut outlined, u64_type)?;
    let upper_parameter = fresh(&mut outlined, u64_type)?;
    outlined.parameters = vec![
        (seed, seed_type),
        (lower_parameter, u64_type),
        (upper_parameter, u64_type),
    ];
    let mut entry_instructions = Vec::new();
    let mut contents = HashMap::new();
    let carried = header_roles
        .iter()
        .filter_map(|role| match role.of {
            IrParameterOf::Content(root) if root != binder && Some(root) != accumulator => Some(root),
            _ => None,
        })
        .collect::<Vec<_>>();
    for root in captures.iter().chain(&carried) {
        if contents.contains_key(root) {
            continue;
        }
        let result = fresh_content(&mut outlined, *root)?;
        entry_instructions.push(IrInstruction::Analysis(IrAnalysisInstruction::EntryContent {
            result,
            root: *root,
        }));
        contents.insert(*root, result);
    }
    let binder_place = whole_place(&mut outlined, binder)?;
    let binder_content = fresh_content(&mut outlined, binder)?;
    entry_instructions.push(IrInstruction::Analysis(IrAnalysisInstruction::Write {
        place: binder_place,
        value: lower_parameter,
        new_contents: vec![IrNewContent {
            root: binder,
            content: binder_content,
        }],
        declares: true,
        displaces_live_value: false,
        releases_displaced_storage: false,
        atomic_read_out: false,
    }));
    let arguments = header_roles
        .iter()
        .map(|role| match role.of {
            IrParameterOf::Content(root) if root == binder => Ok(binder_content),
            IrParameterOf::Content(root) if Some(root) == accumulator => Ok(seed),
            IrParameterOf::Content(root) => contents.get(&root).copied().ok_or(RewriteFailure::malformed()),
            IrParameterOf::Delivered => Err(RewriteFailure::malformed()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let entry_count = entry_instructions.len();
    let mut blocks = vec![IrBlock {
        parameters: Vec::new(),
        instructions: entry_instructions,
        terminator: IrTerminator::Jump {
            target: IrBlockId(1),
            arguments,
            drops: Vec::new(),
        },
        origins: vec![origin; entry_count],
        parameter_roles: Vec::new(),
    }];
    let renumber = |block: IrBlockId| {
        position
            .get(&block)
            .and_then(|position| IrBlockId::from_index(*position))
            .ok_or(RewriteFailure::Unsupported("an edge out of a split loop"))
    };
    let mut defined = HashSet::from([seed, lower_parameter, upper_parameter]);
    for block in &taken {
        let mut copy = function.blocks[block.index()].clone();
        if *block == exit {
            // The chunk's exit gives back the map's token or the reduction's
            // value; what follows the loop stays with the function.
            copy.instructions.clear();
            copy.origins.clear();
            copy.terminator = match accumulator {
                None => IrTerminator::Return {
                    value: seed,
                    drops: Vec::new(),
                },
                Some(root) => {
                    let place = whole_place(&mut outlined, root)?;
                    let value = fresh_content(&mut outlined, root)?;
                    copy.instructions
                        .push(IrInstruction::Analysis(IrAnalysisInstruction::Read { result: value, place }));
                    copy.origins.push(origin);
                    IrTerminator::Return {
                        value,
                        drops: Vec::new(),
                    }
                }
            };
        } else {
            retarget(&mut copy.terminator, renumber)?;
        }
        for (value, _) in &copy.parameters {
            defined.insert(*value);
        }
        for instruction in &copy.instructions {
            defined.extend(results(instruction));
        }
        blocks.push(copy);
    }
    // The upper endpoint is the one value from before the loop the loop
    // reads; the chunk takes it as a parameter.
    for block in &mut blocks[1..] {
        let mut outside = false;
        let mut remap = |value: IrValueId| {
            if value == upper {
                upper_parameter
            } else {
                if !defined.contains(&value) && !contents.values().any(|content| *content == value) {
                    outside = true;
                }
                value
            }
        };
        for instruction in &mut block.instructions {
            instruction.remap_operands(&mut remap);
        }
        block.terminator.remap_operands(&mut remap);
        if outside {
            return Err(RewriteFailure::Unsupported("a value from before a split loop"));
        }
    }
    outlined.blocks = blocks;
    narrow_borrows(&mut outlined, &mut nested, &scope, permission);
    for region in &mut outlined.analysis.regions {
        region.entry = renumber(region.entry).unwrap_or(IrBlockId(0));
    }
    let offset = range.start;
    let mut chunk_layout = Layout {
        order: (0..outlined.blocks.len())
            .map(|block| IrBlockId::from_index(block).ok_or(RewriteFailure::malformed()))
            .collect::<Result<Vec<_>, _>>()?,
        ..Layout::default()
    };
    chunk_layout.added = layout
        .added
        .iter()
        .filter_map(|block| renumber(*block).ok())
        .collect();
    chunk_layout.chunks = nested;
    // What follows the loop goes on where the loop was entered, an atomic
    // statement's ledger that begins there included. An atomic statement in
    // the loop is lowered in the chunk, and its ledger with it: every block
    // it names is the loop's.
    let mut ledgers = std::mem::take(&mut layout.ledgers);
    for ledger in &mut ledgers {
        ledger.renumber(|block| if block == exit { entry } else { block });
    }
    for mut ledger in ledgers {
        let outside = std::cell::Cell::new(ledger.body_entry.is_none());
        ledger.clone().renumber(|block| {
            if !position.contains_key(&block) {
                outside.set(true);
            }
            block
        });
        if outside.get() {
            layout.ledgers.push(ledger);
        } else {
            ledger.renumber(|block| renumber(block).unwrap_or(block));
            chunk_layout.ledgers.push(ledger);
        }
    }
    for counted in &layout.counted {
        if counted.blocks.start >= range.start && counted.blocks.end <= range.end {
            let (lower, upper) = if counted.continuation == exit {
                (lower_parameter, upper_parameter)
            } else {
                (counted.lower, counted.upper)
            };
            chunk_layout.counted.push(CountedLoop {
                blocks: (counted.blocks.start - offset + 1)..(counted.blocks.end - offset + 1),
                continuation: renumber(counted.continuation)?,
                lower,
                upper,
            });
        }
    }

    // The function: the placeholder where the loop was entered, then what
    // followed the loop, each carried root with a new content.
    // Typed in the function's own table: the chunk's grew apart from it.
    let result_type = match accumulator {
        Some(root) => root_type(function, root),
        None => IrType::Checked(intern(function, CheckedType::Unit)?),
    };
    let result = fresh(function, result_type)?;
    let mut new_contents = Vec::new();
    let mut replaced = HashMap::new();
    for ((value, _), role) in header_parameters.iter().zip(&header_roles) {
        let IrParameterOf::Content(root) = role.of else {
            return Err(RewriteFailure::malformed());
        };
        if root == binder {
            continue;
        }
        let content = fresh_content(function, root)?;
        new_contents.push(IrNewContent { root, content });
        replaced.insert(*value, content);
    }
    let split = IrInstruction::Analysis(IrAnalysisInstruction::LoopSplit {
        result,
        chunk,
        lower,
        upper,
        captures: captures.clone(),
        accumulator,
        new_contents,
        indexed: indexed.iter().map(|family| family.run).collect(),
    });
    let after = std::mem::replace(
        &mut function.blocks[exit.index()],
        IrBlock {
            parameters: Vec::new(),
            instructions: Vec::new(),
            terminator: IrTerminator::Unreachable,
            origins: Vec::new(),
            parameter_roles: Vec::new(),
        },
    );
    let entry_block = &mut function.blocks[entry.index()];
    if !matches!(entry_block.terminator, IrTerminator::Jump { target, .. } if target == header) {
        return Err(RewriteFailure::malformed());
    }
    entry_block.instructions.push(split);
    entry_block.origins.push(origin);
    entry_block.instructions.extend(after.instructions);
    entry_block.origins.extend(after.origins);
    entry_block.terminator = after.terminator;
    // The statements after the loop began in its exit, a later split loop's
    // entry among them.
    for described in &mut function.analysis.regions {
        if described.entry == exit {
            described.entry = entry;
        }
    }
    for block in &taken {
        removed.insert(*block);
    }
    let remap = |value: IrValueId| replaced.get(&value).copied().unwrap_or(value);
    for (index, block) in function.blocks.iter_mut().enumerate() {
        if removed.contains(&IrBlockId::from_index(index).ok_or(RewriteFailure::malformed())?) {
            continue;
        }
        for instruction in &mut block.instructions {
            instruction.remap_operands(&remap);
        }
        block.terminator.remap_operands(&remap);
    }

    // The layout without the loop's blocks.
    let length = range.len();
    layout.order.drain(range.clone());
    let mut counted = Vec::with_capacity(layout.counted.len());
    let mut counted_at = None;
    for mut entry in std::mem::take(&mut layout.counted) {
        if entry.blocks.start >= range.start && entry.blocks.end <= range.end {
            counted_at.get_or_insert(counted.len());
            continue;
        }
        if entry.blocks.start >= range.end {
            entry.blocks = (entry.blocks.start - length)..(entry.blocks.end - length);
        } else if entry.blocks.end >= range.end {
            entry.blocks.end -= length;
        }
        counted.push(entry);
    }
    layout.counted = counted;
    Ok(Outlined {
        counted_at: counted_at.ok_or(RewriteFailure::malformed())?,
        function: outlined,
        layout: chunk_layout,
        captures,
        actualization,
        statement: path,
        position: range.start,
        indexed,
    })
}

/// Points every edge of `terminator` at the block `renumber` gives.
pub(crate) fn retarget(
    terminator: &mut IrTerminator,
    renumber: impl Fn(IrBlockId) -> Result<IrBlockId, RewriteFailure>,
) -> Result<(), RewriteFailure> {
    match terminator {
        IrTerminator::Unreachable | IrTerminator::Return { .. } => {}
        IrTerminator::Jump { target, .. } => *target = renumber(*target)?,
        IrTerminator::Match { targets, .. } => {
            for target in targets {
                target.block = renumber(target.block)?;
            }
        }
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => {
            for target in targets {
                target.block = renumber(target.block)?;
            }
            if let Some(default) = default {
                *default = renumber(*default)?;
            }
        }
    }
    Ok(())
}

/// Removes the blocks in `removed`, which no edge reaches any more, and
/// renumbers the others in `function` and `layout`.
pub(super) fn remove_blocks(
    function: &mut IrFunction,
    layout: &mut Layout,
    removed: &HashSet<IrBlockId>,
) -> Result<(), RewriteFailure> {
    if removed.is_empty() {
        return Ok(());
    }
    let mut numbers = Vec::with_capacity(function.blocks.len());
    let mut next = 0_usize;
    for index in 0..function.blocks.len() {
        let block = IrBlockId::from_index(index).ok_or(RewriteFailure::malformed())?;
        if removed.contains(&block) {
            numbers.push(None);
        } else {
            numbers.push(Some(IrBlockId::from_index(next).ok_or(RewriteFailure::malformed())?));
            next += 1;
        }
    }
    let renumber = |block: IrBlockId| {
        numbers
            .get(block.index())
            .copied()
            .flatten()
            .ok_or(RewriteFailure::malformed())
    };
    let blocks = std::mem::take(&mut function.blocks);
    for (index, mut block) in blocks.into_iter().enumerate() {
        if numbers[index].is_none() {
            continue;
        }
        retarget(&mut block.terminator, renumber)?;
        function.blocks.push(block);
    }
    for block in &mut layout.order {
        *block = renumber(*block)?;
    }
    for counted in &mut layout.counted {
        counted.continuation = renumber(counted.continuation)?;
    }
    layout.added = layout.added.iter().filter_map(|block| renumber(*block).ok()).collect();
    // An atomic statement's ledger keeps its blocks, unless it was in what
    // went.
    let lost = std::cell::Cell::new(false);
    for ledger in &mut layout.ledgers {
        ledger.renumber(|block| {
            renumber(block).unwrap_or_else(|_| {
                lost.set(true);
                block
            })
        });
    }
    if lost.get() {
        return Err(RewriteFailure::Unsupported("an atomic statement in a split loop"));
    }
    for region in &mut function.analysis.regions {
        region.entry = renumber(region.entry).unwrap_or(IrBlockId(0));
    }
    Ok(())
}
