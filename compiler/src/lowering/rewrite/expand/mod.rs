//! Expanding: from the attached phase to the expanded phase.
//!
//! The lowerings that read statement structure are done here, while the
//! function still has its regions: a counted loop's test takes its body
//! first and its hidden increment is exact [FN-1]; an ordinary loop that no
//! `break` leaves gets the exit block that ends in `Unreachable`; a spawn
//! starts a context, awaited and joined where the checker's plan says
//! ([`contexts`]); an atomic statement takes its targets in lock order and
//! gives them up at its end and before every exit that leaves it
//! ([`atomic`]), and a guard that calls a helper gets the callback a
//! writer's wake calls ([`callback`]); a conditional call handed out beside
//! other calls becomes a guarded call ([`guards`]); a byte-walk loop's
//! header gets its wide probe ([`probe`]). The step also writes down, as a
//! [`Layout`], the order of the blocks, in statement order with each
//! statement's own blocks before those of the statements nested in it,
//! which the order step restores once the regions are gone.

mod atomic;
mod callback;
mod chunks;
mod contexts;
mod guards;
mod probe;
mod units;
mod wait_sites;

pub(crate) use callback::Callback;
pub(crate) use chunks::{Outlined, OutlinedFamily, retarget};
#[cfg(test)]
pub(crate) use wait_sites::WaitSite;
pub(crate) use wait_sites::{WaitSiteKind, wait_sites};

use std::collections::HashMap;

use super::{RewriteFailure, expect_phase};
use crate::ir::IrCheckedType;
use crate::lowering::builder::{AtomicLedger, LoweringContext};
use crate::semantic::{
    CheckedFunction, CheckedLoopId, CheckedStatement, CheckedType, FunctionOverlap,
};
use crate::{
    IrBlock, IrBlockId, IrFunction, IrInstruction, IrIntegerOperation, IrMatchTarget, IrOperation,
    IrPhase, IrPlace, IrPlaceId, IrRegionId, IrRegionKind, IrRootId, IrTerminator, IrValueId,
    NodePath, OverlapLowering,
};

/// The id of checked type `ty` in `function`'s type table, which gains it
/// if it lacks it: a symbolic phase types every value by that table.
pub(super) fn intern(
    function: &mut IrFunction,
    ty: CheckedType,
) -> Result<IrCheckedType, RewriteFailure> {
    let types = &mut function.analysis.types;
    let index = match types.iter().position(|known| *known == ty) {
        Some(index) => index,
        None => {
            types.push(ty);
            types.len() - 1
        }
    };
    IrCheckedType::from_index(index).ok_or(RewriteFailure::malformed())
}

/// The place that names the whole of `root`, added if the function has
/// none.
pub(super) fn whole_place(
    function: &mut IrFunction,
    root: IrRootId,
) -> Result<IrPlaceId, RewriteFailure> {
    let places = &mut function.analysis.places;
    if let Some(index) = places
        .iter()
        .position(|place| place.base == root && place.steps.is_empty())
    {
        return IrPlaceId::from_index(index).ok_or(RewriteFailure::malformed());
    }
    places.push(IrPlace {
        base: root,
        steps: Vec::new(),
        possible_roots: vec![root],
    });
    IrPlaceId::from_index(places.len() - 1).ok_or(RewriteFailure::malformed())
}

/// Where the blocks an expansion adds go in [`Layout::order`], which no
/// region's own range gives.
#[derive(Default)]
pub(super) struct Placement {
    /// Blocks placed when a region is reached, before its own.
    before: HashMap<IrRegionId, Vec<IrBlockId>>,
    /// Blocks placed once a region's children are.
    after: HashMap<IrRegionId, Vec<IrBlockId>>,
    /// Blocks placed right after a loop's header and exit, before its body.
    heads: HashMap<IrRegionId, Vec<IrBlockId>>,
}

/// What the later steps need of the statement structure once the regions
/// are gone.
#[derive(Clone, Debug, Default)]
pub(crate) struct Layout {
    /// Every block, in statement order, each statement's own blocks before
    /// those of the statements nested in it, so that a counted loop's blocks
    /// are one run of the order.
    pub(crate) order: Vec<IrBlockId>,
    /// Each counted loop, innermost first: a loop's range is recorded once
    /// the loop is complete.
    pub(crate) counted: Vec<CountedLoop>,
    /// Each atomic statement's lock ledger, in statement order, over the
    /// expanded phase's blocks.
    pub(crate) ledgers: Vec<AtomicLedger>,
    /// Each counted loop outlined for a range split, in statement order.
    pub(crate) chunks: Vec<Outlined>,
    /// Each helper guard's wake callback, which the wake test of its watch
    /// names by its place here until the representing step files it.
    pub(crate) callbacks: Vec<Callback>,
    /// The block a function that transfers to itself in tail position
    /// starts its body in, which each transfer jumps back to with its
    /// arguments.
    pub(crate) tail_entry: Option<IrBlockId>,
    /// The permission site of each statement whose entry awaits a bound
    /// context, which ends an overlap group there.
    pub(crate) awaited: std::collections::HashSet<NodePath>,
    /// Each borrow of the entries a key set names in a map an atomic
    /// statement holds whole, by the key set's value.
    pub(crate) held_entries: HashMap<IrValueId, HeldEntries>,
    /// The offset of each subscript that names the entry an atomic
    /// statement holds alone, with the map's lock.
    pub(crate) entry_keys: HashMap<IrValueId, crate::IrAtomicUnit>,
    /// The borrows of entries of maps their atomic statements only read,
    /// which write nothing though the checked tree permits it.
    pub(crate) read_borrows: std::collections::HashSet<IrValueId>,
    /// The blocks the expansions added, which, unlike a join, are entered
    /// with no parameter for each binding in scope.
    pub(crate) added: std::collections::HashSet<IrBlockId>,
    /// The block whose edge performs the releases of each exit that leaves
    /// an atomic statement through a lazily taken group's test, by the
    /// block the releases are in: the places of the exit's releases are
    /// found before the statement's groups are given up, and the releases
    /// are performed on the exit's edge.
    pub(crate) exits: HashMap<IrBlockId, IrBlockId>,
    /// Each permitted loop of this body, outside its chunks, that is
    /// declined a split and lowered in place, with what its ledger says of
    /// it, in statement order.
    pub(crate) declined: Vec<Decline>,
}

/// A permitted loop declined a split and lowered in place: its statement
/// and what its ledger line says of it.
pub(crate) type Decline = (NodePath, String);

/// One borrow of the entries a key set names in a held map [SHARE-2]:
/// whether it may write them, and their type.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HeldEntries {
    pub(crate) write: bool,
    pub(crate) ty: crate::IrType,
}

/// One counted loop's range: its blocks by their place in [`Layout::order`],
/// the block its exits reach, and its endpoints. `ranged` says whether the
/// function's counted ranges list it: they list only a loop whose body
/// reaches its update; a split outlines either.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CountedLoop {
    pub(crate) blocks: std::ops::Range<usize>,
    pub(crate) continuation: IrBlockId,
    pub(crate) lower: IrValueId,
    pub(crate) upper: IrValueId,
    pub(crate) ranged: bool,
}

/// The region tree: each region's children in order and the blocks it
/// allocated itself, apart from its children's.
struct Regions {
    children: Vec<Vec<IrRegionId>>,
    own: Vec<Vec<IrBlockId>>,
}

impl Regions {
    fn of(function: &IrFunction) -> Result<Self, RewriteFailure> {
        let regions = &function.analysis.regions;
        let mut children = vec![Vec::new(); regions.len()];
        let mut owner = vec![None; function.blocks.len()];
        for (index, region) in regions.iter().enumerate() {
            let id = IrRegionId::from_index(index).ok_or(RewriteFailure::malformed())?;
            if let Some(parent) = region.parent {
                children
                    .get_mut(parent.index())
                    .ok_or(RewriteFailure::malformed())?
                    .push(id);
            }
            // A child is built after its parent and inside its range, so the
            // last region whose range holds a block is the innermost.
            for block in region.blocks.clone() {
                *owner
                    .get_mut(block as usize)
                    .ok_or(RewriteFailure::malformed())? = Some(id);
            }
        }
        let mut own = vec![Vec::new(); regions.len()];
        for (block, region) in owner.into_iter().enumerate() {
            if let Some(region) = region {
                own[region.index()]
                    .push(IrBlockId::from_index(block).ok_or(RewriteFailure::malformed())?);
            }
        }
        Ok(Self { children, own })
    }
}

/// Every statement of `function`'s body, by its node.
fn statements(function: &CheckedFunction) -> HashMap<&NodePath, &CheckedStatement> {
    fn walk<'s>(
        statements: &'s [CheckedStatement],
        found: &mut HashMap<&'s NodePath, &'s CheckedStatement>,
    ) {
        for statement in statements {
            let path = match statement {
                CheckedStatement::Proof(proof) => Some(&proof.node_path),
                other => other.ledger_path(),
            };
            if let Some(path) = path {
                found.insert(path, statement);
            }
            match statement {
                CheckedStatement::Match { arms, .. }
                | CheckedStatement::ValueMatchLet { arms, .. } => {
                    for arm in arms {
                        walk(&arm.body, found);
                    }
                }
                CheckedStatement::Loop { body, .. }
                | CheckedStatement::CountedRange { body, .. }
                | CheckedStatement::Atomic { body, .. } => walk(body, found),
                _ => {}
            }
        }
    }
    let mut found = HashMap::new();
    if let Some(body) = function.body.as_deref() {
        walk(body, &mut found);
    }
    found
}

/// Expands `function`, which `checked` built and whose roots keep their
/// contents as `storages` says, under `overlap` with the loop permissions
/// `permissions`, and gives its [`Layout`]: the order of its blocks and
/// what the later steps need of its statements.
pub(crate) fn expand(
    function: &mut IrFunction,
    checked: &CheckedFunction,
    storages: &super::Storages,
    context: &LoweringContext<'_>,
    overlap: OverlapLowering,
    permissions: Option<&FunctionOverlap>,
) -> Result<Layout, RewriteFailure> {
    expect_phase(function, IrPhase::Attached)?;
    let tail_entry = if checked
        .body
        .as_deref()
        .is_some_and(crate::lowering::builder::contains_tail_transfer)
    {
        Some(tail_entry(function)?)
    } else {
        None
    };
    let original = function.blocks.len();
    let regions = Regions::of(function)?;
    let statements = statements(checked);
    let awaited = contexts::contexts(function, checked, &regions, &statements)?;
    // What a split loop writes is read from its instructions, before any step
    // replaces one.
    let (candidates, declined) =
        chunks::candidates(function, checked, overlap, permissions, storages.slots())?;
    let guards = guards::guards(function, &regions, &statements, overlap, permissions)?;
    let split = candidates
        .iter()
        .map(|candidate| candidate.region)
        .collect::<Vec<_>>();
    let mut placement = Placement::default();
    let atomic::Atomics {
        ledgers,
        callbacks,
        held_entries,
        entry_keys,
        read_borrows,
        exits,
    } = atomic::atomics(
        function,
        context,
        &regions,
        &statements,
        &mut placement,
        &split,
    )?;
    probe::probes(function, storages.slots(), &statements, &mut placement)?;
    let added = (original..function.blocks.len())
        .filter_map(IrBlockId::from_index)
        .collect();
    let mut walk = Walk {
        function,
        regions: &regions,
        statements: &statements,
        placement: &placement,
        guards: &guards.regions,
        layout: Layout {
            // A tail entry comes right after the entry.
            order: std::iter::once(IrBlockId(0)).chain(tail_entry).collect(),
            counted: Vec::new(),
            ledgers,
            chunks: Vec::new(),
            callbacks,
            tail_entry,
            awaited,
            held_entries,
            entry_keys,
            read_borrows,
            added,
            exits,
            declined: Vec::new(),
        },
        updates: Vec::new(),
    };
    walk.region(IrRegionId(0))?;
    let mut layout = walk.layout;
    // Every block is placed once, but a guarded call's, which go.
    let mut placed = vec![false; function.blocks.len()];
    for block in &guards.removed {
        *placed
            .get_mut(block.index())
            .ok_or(RewriteFailure::malformed())? = true;
    }
    for block in &layout.order {
        let slot = placed
            .get_mut(block.index())
            .ok_or(RewriteFailure::malformed())?;
        if std::mem::replace(slot, true) {
            return Err(RewriteFailure::malformed());
        }
    }
    if placed.iter().any(|placed| !placed) {
        return Err(RewriteFailure::malformed());
    }
    function.phase = IrPhase::Expanded;
    let mut removed = chunks::outline(
        function,
        checked,
        &regions,
        &statements,
        &mut layout,
        candidates,
    )?;
    removed.extend(guards.removed);
    chunks::remove_blocks(function, &mut layout, &removed)?;
    for decline in declined {
        file_decline(&mut layout, decline);
    }
    Ok(layout)
}

/// Files the declined loop `decline` with the body that lowers it: the
/// innermost chunk whose loop holds it, or `layout`'s own body.
fn file_decline(layout: &mut Layout, decline: Decline) {
    let holder = layout.chunks.iter().position(|chunk| {
        decline
            .0
            .components()
            .starts_with(chunk.statement.components())
    });
    match holder {
        Some(chunk) => file_decline(&mut layout.chunks[chunk].layout, decline),
        None => layout.declined.push(decline),
    }
}

/// Moves what the entry block of `function` holds into a new block, the
/// tail entry a self transfer in tail position jumps back to, and leaves the
/// entry a jump to it. The representing step gives the tail entry one
/// parameter for each of the function's, which the entry passes.
fn tail_entry(function: &mut IrFunction) -> Result<IrBlockId, RewriteFailure> {
    let block = IrBlockId::from_index(function.blocks.len()).ok_or(RewriteFailure::malformed())?;
    let entry = function
        .blocks
        .first_mut()
        .ok_or(RewriteFailure::malformed())?;
    let moved = IrBlock {
        sources: Vec::new(),
        parameters: std::mem::take(&mut entry.parameters),
        instructions: std::mem::take(&mut entry.instructions),
        terminator: std::mem::replace(
            &mut entry.terminator,
            IrTerminator::Jump {
                target: block,
                arguments: Vec::new(),
                drops: Vec::new(),
            },
        ),
        origins: std::mem::take(&mut entry.origins),
        parameter_roles: std::mem::take(&mut entry.parameter_roles),
    };
    if !moved.parameters.is_empty() {
        return Err(RewriteFailure::malformed());
    }
    function.blocks.push(moved);
    for region in &mut function.analysis.regions {
        if region.entry == IrBlockId(0) {
            region.entry = block;
        }
    }
    Ok(block)
}

/// The walk of the region tree that gives [`Layout::order`]: the regions in
/// statement order, each region's own blocks before its children's.
struct Walk<'a> {
    function: &'a mut IrFunction,
    regions: &'a Regions,
    statements: &'a HashMap<&'a NodePath, &'a CheckedStatement>,
    placement: &'a Placement,
    /// The conditional statements expanded as guarded calls, whose blocks
    /// went.
    guards: &'a std::collections::HashSet<IrRegionId>,
    layout: Layout,
    /// The counted loops being walked whose update block is not placed yet.
    updates: Vec<(CheckedLoopId, Option<IrBlockId>)>,
}

impl<'a> Walk<'a> {
    fn statement(&self, region: IrRegionId) -> Result<&'a CheckedStatement, RewriteFailure> {
        let node = self.function.analysis.regions[region.index()]
            .node
            .ok_or(RewriteFailure::malformed())?;
        let path = self
            .function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())?;
        self.statements
            .get(path)
            .copied()
            .ok_or(RewriteFailure::malformed())
    }

    fn children(&mut self, region: IrRegionId) -> Result<(), RewriteFailure> {
        for child in self.regions.children[region.index()].clone() {
            self.region(child)?;
        }
        Ok(())
    }

    fn region(&mut self, region: IrRegionId) -> Result<(), RewriteFailure> {
        if let Some(before) = self.placement.before.get(&region) {
            self.layout.order.extend(before);
        }
        self.region_own(region)?;
        if let Some(after) = self.placement.after.get(&region) {
            self.layout.order.extend(after);
        }
        Ok(())
    }

    fn region_own(&mut self, region: IrRegionId) -> Result<(), RewriteFailure> {
        let own = self.regions.own[region.index()].clone();
        match self.function.analysis.regions[region.index()].kind {
            IrRegionKind::Body | IrRegionKind::Arm => {
                if !own.is_empty() {
                    return Err(RewriteFailure::unsupported("blocks of a body or an arm"));
                }
                self.children(region)
            }
            IrRegionKind::Statement => {
                if !own.is_empty() {
                    return Err(RewriteFailure::unsupported("blocks of a statement"));
                }
                // [FN-1] a counted loop's update block is placed at the
                // first `continue` to it.
                if let CheckedStatement::Continue { target, .. } = self.statement(region)?
                    && let Some((_, update)) =
                        self.updates.iter_mut().rev().find(|(id, _)| id == target)
                    && let Some(update) = update.take()
                {
                    self.layout.order.push(update);
                }
                Ok(())
            }
            IrRegionKind::Branch if self.guards.contains(&region) => Ok(()),
            IrRegionKind::Branch | IrRegionKind::Initializer(_) => {
                let (arms, join) = match self.statement(region)? {
                    CheckedStatement::Match { arms, .. }
                    | CheckedStatement::ValueMatchLet { arms, .. } => {
                        let count = arms.len();
                        if own.len() < count || own.len() > count + 1 {
                            return Err(RewriteFailure::malformed());
                        }
                        (own[..count].to_vec(), own.get(count).copied())
                    }
                    // [OP-14] a propagation's `Ok` block, then its `Err`
                    // block, which returns; nothing joins them.
                    CheckedStatement::PropagateLet { .. } => match own.as_slice() {
                        [ok, error] => (vec![*ok, *error], None),
                        _ => return Err(RewriteFailure::malformed()),
                    },
                    _ => return Err(RewriteFailure::malformed()),
                };
                // A match's join is placed before its arms.
                self.layout.order.extend(join);
                self.layout.order.extend(arms);
                self.children(region)
            }
            IrRegionKind::Loop(_) => {
                let (header, exit) = match own.as_slice() {
                    [header] => (*header, self.unreachable_exit()?),
                    [header, exit] => (*header, *exit),
                    _ => return Err(RewriteFailure::malformed()),
                };
                // A loop's exit is placed right after its header.
                self.layout.order.extend([header, exit]);
                if let Some(heads) = self.placement.heads.get(&region) {
                    self.layout.order.extend(heads);
                }
                self.children(region)
            }
            IrRegionKind::CountedLoop(id) => self.counted_loop(region, id, &own),
            IrRegionKind::Atomic => {
                if !own.is_empty() {
                    return Err(RewriteFailure::malformed());
                }
                self.children(region)
            }
        }
    }

    /// The exit of an ordinary loop that no `break` leaves: a block no edge
    /// reaches, ending in `Unreachable`.
    fn unreachable_exit(&mut self) -> Result<IrBlockId, RewriteFailure> {
        let block =
            IrBlockId::from_index(self.function.blocks.len()).ok_or(RewriteFailure::malformed())?;
        self.function.blocks.push(IrBlock {
            sources: Vec::new(),
            parameters: Vec::new(),
            instructions: Vec::new(),
            terminator: IrTerminator::Unreachable,
            origins: Vec::new(),
            parameter_roles: Vec::new(),
        });
        Ok(block)
    }

    /// A counted loop allocates its header, its body's first block and the
    /// header's exhaustion edge before its body, then the update its body's
    /// fallthrough and its `continue`s meet at, and the exit its exhaustion
    /// and its `break`s meet at.
    fn counted_loop(
        &mut self,
        region: IrRegionId,
        id: CheckedLoopId,
        own: &[IrBlockId],
    ) -> Result<(), RewriteFailure> {
        let (header, body, exhaustion, update, exit) = match *own {
            [header, body, exhaustion, exit] => (header, body, exhaustion, None, exit),
            [header, body, exhaustion, update, exit] => {
                (header, body, exhaustion, Some(update), exit)
            }
            _ => return Err(RewriteFailure::malformed()),
        };
        // The header's test takes the body first, then the exhaustion edge.
        match &mut self.function.blocks[header.index()].terminator {
            IrTerminator::Match { targets, .. } if targets.len() == 2 => {
                *targets = vec![
                    IrMatchTarget {
                        tag: 1,
                        block: body,
                    },
                    IrMatchTarget {
                        tag: 0,
                        block: exhaustion,
                    },
                ];
            }
            _ => return Err(RewriteFailure::malformed()),
        }
        let upper = self.header_upper(header)?;
        let lower = self.entry_lower(region, header)?;
        if let Some(update) = update {
            self.exact_increment(update, region)?;
        }
        let start = self.layout.order.len();
        self.layout.order.extend([header, body, exhaustion, exit]);
        self.updates.push((id, update));
        self.children(region)?;
        let (_, unplaced) = self.updates.pop().ok_or(RewriteFailure::malformed())?;
        self.layout.order.extend(unplaced);
        self.layout.counted.push(CountedLoop {
            blocks: start..self.layout.order.len(),
            continuation: exit,
            lower,
            upper,
            ranged: update.is_some(),
        });
        Ok(())
    }

    /// The upper endpoint: the second operand of the header's test.
    fn header_upper(&self, header: IrBlockId) -> Result<IrValueId, RewriteFailure> {
        let IrTerminator::Match { scrutinee, .. } =
            &self.function.blocks[header.index()].terminator
        else {
            return Err(RewriteFailure::malformed());
        };
        self.function.blocks[header.index()]
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::Integer {
                            operation: IrIntegerOperation::Less,
                            arguments,
                            ..
                        },
                    ..
                } if result == scrutinee => arguments.get(1).copied(),
                _ => None,
            })
            .ok_or(RewriteFailure::malformed())
    }

    /// The lower endpoint: the value the binder's declaring write commits
    /// before the jump to the header.
    fn entry_lower(
        &self,
        region: IrRegionId,
        header: IrBlockId,
    ) -> Result<IrValueId, RewriteFailure> {
        let entry = self.function.analysis.regions[region.index()].entry;
        let block = &self.function.blocks[entry.index()];
        if !matches!(&block.terminator, IrTerminator::Jump { target, .. } if *target == header) {
            return Err(RewriteFailure::malformed());
        }
        block
            .instructions
            .iter()
            .zip(&block.origins)
            .rev()
            .find_map(|(instruction, origin)| match instruction {
                IrInstruction::Analysis(crate::IrAnalysisInstruction::Write {
                    value,
                    declares: true,
                    ..
                }) if origin.statement == region => Some(*value),
                _ => None,
            })
            .ok_or(RewriteFailure::malformed())
    }

    /// [FN-1] the update's unit increment follows the true test
    /// `binder < upper`, so it is exact.
    fn exact_increment(
        &mut self,
        update: IrBlockId,
        region: IrRegionId,
    ) -> Result<(), RewriteFailure> {
        let block = &mut self.function.blocks[update.index()];
        let mut found = 0;
        for (instruction, origin) in block.instructions.iter_mut().zip(&block.origins) {
            if origin.statement != region {
                continue;
            }
            if let IrInstruction::Define {
                operation: IrOperation::Integer { operation, .. },
                ..
            } = instruction
                && *operation == IrIntegerOperation::AddWrap
            {
                *operation = IrIntegerOperation::AddExact;
                found += 1;
            }
        }
        if found == 1 {
            Ok(())
        } else {
            Err(RewriteFailure::malformed())
        }
    }
}
