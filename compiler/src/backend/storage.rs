//! Storage for immutable aggregate IR values.
//!
//! Source ownership is already checked and is not inferred here. A value gets
//! independent backing unless complete CFG liveness proves that a selected
//! update, edge transfer or alternative return can reuse backing whose old
//! contents are dead. A returned group containing one owned entry parameter
//! may use the result after every other indirect input reaches private storage.
//! Loads remain logical snapshots; proved immutable snapshots may read through
//! their source address. Ordinary projections retain independent backing. A
//! call input selected by `call_reuse_operand` and its consumed struct result
//! field may occupy the same field of the complete result allocation after a
//! separate interference check. Exposed backing is
//! not coalesced, and schedules whose reads can outlive an IR call keep every
//! value separate until their actual retirement lifetimes are represented.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    IrFunction, IrInstruction, IrNominalId, IrNominalKind, IrOperation, IrProgram,
    IrSourceArgument, IrSourceMode, IrTerminator, IrType, IrValueId,
};

use super::BackendFailure;

mod snapshots;
pub(super) use snapshots::IncomingSnapshots;

/// These values contain their payload inline. Descriptors retain their
/// ordinary SSA representation: their payload is elsewhere. This
/// choice depends on representation, not source names or a size threshold.
pub(super) fn is_stored_aggregate(program: &IrProgram, ty: IrType) -> Result<bool, BackendFailure> {
    Ok(match ty {
        IrType::Array { .. }
        | IrType::Window {
            capacity: Some(_), ..
        } => true,
        IrType::Nominal(nominal) => {
            let nominal = program.nominal(nominal).ok_or(BackendFailure::InvalidIr)?;
            match nominal.kind() {
                IrNominalKind::Struct { .. } | IrNominalKind::Opaque => true,
                IrNominalKind::Enum { .. } => !nominal.is_tag_only_enum(),
                IrNominalKind::Box { .. } | IrNominalKind::Shared { .. } => false,
            }
        }
        IrType::Unit
        | IrType::Bool
        | IrType::Integer { .. }
        | IrType::Float { .. }
        | IrType::Buffer { .. }
        | IrType::Segments { .. }
        | IrType::KeySet
        | IrType::Entries { .. }
        | IrType::EntriesReference { .. }
        | IrType::Window { capacity: None, .. }
        | IrType::Range { .. }
        | IrType::Run { .. }
        | IrType::RuntimeBoxPayload { .. }
        | IrType::Address(_) => false,
        // An analysis-phase type has no storage representation.
        IrType::Checked(_) => return Err(BackendFailure::InvalidIr),
    })
}

pub(super) struct FunctionStoragePlan {
    values: Vec<Option<usize>>,
    /// The unique definition carried unchanged through CFG transfers, if any.
    origins: Vec<Option<usize>>,
    slots: Vec<IrType>,
    exposed: BTreeSet<usize>,
    /// A fresh binding can be the destination of its initializing value.
    /// The frame plan supplies this address's static or per-iteration backing.
    destinations: Vec<Option<IrValueId>>,
    fields: Vec<Option<FieldDestination>>,
    /// Captured Load addresses, selected before frame planning. All values in
    /// a selected slot have the same origin; only scheduled copies write its
    /// backing, and unchanged CFG transfers need no physical transfer.
    read_through: Vec<Option<IrValueId>>,
    /// Copies immediately before an instruction (or the block terminator at
    /// instructions.len()). Only that use reads the private backing.
    snapshot_copies: BTreeMap<(usize, usize), BTreeSet<usize>>,
    snapshot_backing: BTreeSet<usize>,
}

/// A logical slot occupies one field of a complete local struct allocation.
/// Logical slot identity and type are retained; this is not a value alias.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FieldDestination {
    pub(super) parent_slot: usize,
    pub(super) nominal: IrNominalId,
    pub(super) field: u32,
}

/// Only these two instruction sites have an established overlapping transfer.
/// Other occurrences of the same values still contribute normal interference.
struct FieldReuse {
    call: usize,
    argument: usize,
    projection: usize,
}

impl FunctionStoragePlan {
    #[cfg(test)]
    pub(super) fn build(
        program: &IrProgram,
        function: &IrFunction,
    ) -> Result<Self, BackendFailure> {
        Self::build_in_world(program, function, false)
    }

    /// Storage interference follows the world being emitted. A sequential
    /// clone has no deferred hand-out operands, including in its callees.
    pub(super) fn build_in_world(
        program: &IrProgram,
        function: &IrFunction,
        sequential: bool,
    ) -> Result<Self, BackendFailure> {
        let mut plan = Self::build_copies(program, function, sequential)?;
        plan.select_read_through(program, function, sequential)?;
        Ok(plan)
    }

    fn build_copies(
        program: &IrProgram,
        function: &IrFunction,
        sequential: bool,
    ) -> Result<Self, BackendFailure> {
        // A signature has the same parameter/result ABI as a definition but
        // no activation or control-flow graph to allocate storage for.
        if function.blocks().is_empty() {
            return Ok(Self {
                values: vec![None; function.value_types().len()],
                origins: vec![None; function.value_types().len()],
                slots: Vec::new(),
                exposed: BTreeSet::new(),
                destinations: Vec::new(),
                fields: Vec::new(),
                read_through: Vec::new(),
                snapshot_copies: BTreeMap::new(),
                snapshot_backing: BTreeSet::new(),
            });
        }
        let graph = FlowGraph::from_function(program, function, sequential)?;
        // Capture pruning preserves value IDs and their type metadata. Only
        // definitions still present in the graph need backing; ordinary unused
        // definitions keep their storage just as used definitions do.
        let mut types = vec![None; function.value_types().len()];
        for value in graph.definitions() {
            let ty = *function
                .value_types()
                .get(value)
                .ok_or(BackendFailure::InvalidIr)?;
            types[value] = is_stored_aggregate(program, ty)?.then_some(ty);
        }
        let returned: Vec<_> = function
            .blocks()
            .iter()
            .filter_map(|block| match block.terminator() {
                IrTerminator::Return { value, .. } => Some(index(*value)),
                _ => None,
            })
            .collect();
        let mut plan = graph.plan(types, &returned)?;
        plan.select_destinations(function, &graph)?;
        plan.select_field_destinations(program, function, &graph, sequential)?;
        Ok(plan)
    }

    pub(super) fn slot(&self, value: IrValueId) -> Option<usize> {
        self.values.get(value.ordinal() as usize).copied().flatten()
    }

    /// The slot number is the index in this slice. Ordering follows the first
    /// value in each group and does not depend on hashing or traversal timing.
    pub(super) fn slots(&self) -> &[IrType] {
        &self.slots
    }

    pub(super) fn destination(&self, slot: usize) -> Option<IrValueId> {
        self.destinations.get(slot).copied().flatten()
    }

    pub(super) fn read_through(&self, slot: usize) -> Option<IrValueId> {
        self.read_through.get(slot).copied().flatten()
    }

    pub(super) fn needs_snapshot_backing(&self, slot: usize) -> bool {
        self.read_through(slot).is_none() || self.snapshot_backing.contains(&slot)
    }

    pub(super) fn snapshot_copies(&self, block: usize, at: usize) -> Vec<usize> {
        self.snapshot_copies
            .get(&(block, at))
            .into_iter()
            .flatten()
            .copied()
            .collect()
    }

    pub(super) fn is_exposed(&self, slot: usize) -> bool {
        self.exposed.contains(&slot)
    }

    pub(super) fn field_destination(&self, slot: usize) -> Option<FieldDestination> {
        self.fields.get(slot).copied().flatten()
    }

    /// Field placements have depth one and never redirect an existing binding
    /// destination. The complete allocation, not its child, owns the frame slot.
    pub(super) fn allocation_root(&self, slot: usize) -> usize {
        self.field_destination(slot)
            .map_or(slot, |field| field.parent_slot)
    }

    /// The allocations whose contents cross a transfer between the parts of
    /// a split dispatch loop (compiler/match-dispatch-lowering): the
    /// enclosing function's call of the dispatch function, which holds the
    /// header, a part's guaranteed tail call of the dispatch function or of
    /// an arm, and a part's return, after which nothing reads the frame.
    /// A header parameter's allocation crosses, since every edge into the
    /// header writes it before its transfer and the header or an arm reads
    /// it after one, and so does the allocation of a value live on entry to
    /// an arm, which the dispatch function holds before its tail call of
    /// the arm. A value live on entry to the header needs no term of its
    /// own: the loop's own values reach the header only as its parameters,
    /// so such a value is defined before the loop and is therefore also
    /// live on entry to every arm that jumps back to the header, which a
    /// split loop has. Any other value is written and read within one
    /// execution of one part.
    ///
    /// The emitter first keeps in the shared frame every slot the enclosing
    /// function uses, which covers the slots of values defined before the
    /// loop and of every header parameter, whose slot the edge into the
    /// loop writes. In an emitted split only a value the header defines and
    /// an arm reads therefore rests on this analysis alone; the header
    /// parameters' term is checked on this function's result directly.
    ///
    /// The analysis follows values, not addresses. No address points into
    /// an allocation it decides: an address taken of a value points into
    /// the slot of the binding holding it, which the split keeps shared, and
    /// a range view is formed from such an address.
    pub(super) fn allocations_across(
        &self,
        program: &IrProgram,
        function: &IrFunction,
        header: usize,
        sequential: bool,
    ) -> Result<BTreeSet<usize>, BackendFailure> {
        let graph = FlowGraph::from_function(program, function, sequential)?;
        let entering = graph.live_in();
        let block = graph.blocks.get(header).ok_or(BackendFailure::InvalidIr)?;
        let mut handed: BTreeSet<usize> = block.parameters.iter().copied().collect();
        for successor in &block.successors {
            handed.extend(entering[*successor].iter().copied());
        }
        Ok(handed
            .into_iter()
            .filter_map(|value| self.values.get(value).copied().flatten())
            .map(|slot| self.allocation_root(slot))
            .collect())
    }

    /// Whether every value its slot holds is `value` or a block parameter
    /// carrying only that same definition on every incoming edge, and the
    /// slot is a complete allocation: no binding destination, no field
    /// placement in a parent, no child placed in it, and no exposed address.
    /// Instruction results (including updates) are distinct contents even
    /// when coalesced. Cyclic carries qualify only with one known origin.
    /// The emitter elides transfers into an incoming place selected by this
    /// rule, including unchanged carries from a different slot, so nothing
    /// writes the caller's allocation (compiler/storage-placement).
    pub(super) fn holds_only(&self, value: IrValueId) -> bool {
        let Some(slot) = self.slot(value) else {
            return false;
        };
        self.holds_origin(slot, index(value))
    }

    fn holds_origin(&self, slot: usize, origin: usize) -> bool {
        self.destination(slot).is_none()
            && self.field_destination(slot).is_none()
            && !self.is_exposed(slot)
            && !self
                .fields
                .iter()
                .flatten()
                .any(|field| field.parent_slot == slot)
            && self
                .values
                .iter()
                .enumerate()
                .all(|(held, place)| *place != Some(slot) || self.origins[held] == Some(origin))
    }

    fn select_field_destinations(
        &mut self,
        program: &IrProgram,
        function: &IrFunction,
        graph: &FlowGraph,
        sequential: bool,
    ) -> Result<(), BackendFailure> {
        if !graph.coalesce {
            return Ok(());
        }
        let types: Vec<_> = self
            .values
            .iter()
            .map(|slot| slot.map(|slot| self.slots[slot]))
            .collect();
        let mut members = vec![Vec::new(); self.slots.len()];
        for (value, slot) in self.values.iter().enumerate() {
            if let Some(slot) = slot {
                members[*slot].push(value);
            }
        }
        let in_place = in_place_inputs(function, &self.origins);
        // Each selected allocation component is independent. In particular a
        // later candidate cannot place an existing parent inside its own child.
        let mut placed = BTreeSet::new();
        for (block_index, block) in function.blocks().iter().enumerate() {
            for (call_index, instruction) in block.instructions().iter().enumerate() {
                let IrInstruction::Define {
                    result: call,
                    ty: IrType::Nominal(nominal),
                    operation: operation @ IrOperation::Call { .. },
                } = instruction
                else {
                    continue;
                };
                let Some(parent) = self.slot(*call) else {
                    continue;
                };
                if members[parent].as_slice() != [index(*call)]
                    || placed.contains(&parent)
                    || self.destination(parent).is_some()
                    || self.is_exposed(parent)
                {
                    continue;
                }
                let IrNominalKind::Struct { fields } = program
                    .nominal(*nominal)
                    .ok_or(BackendFailure::InvalidIr)?
                    .kind()
                else {
                    continue;
                };
                let mut projections = Vec::new();
                let mut seen_fields = BTreeSet::new();
                let mut admitted = true;
                // The parent is only read by distinct, consuming field
                // projections after this call, in this same dynamic block.
                // Whole-parent reads, exposure, drops and CFG transports keep
                // the original allocation rather than guessing field liveness.
                for (other_block, flow) in graph.blocks.iter().enumerate() {
                    if flow.terminal_uses.contains(&index(*call)) {
                        admitted = false;
                    }
                    for (other_index, flow_instruction) in flow.instructions.iter().enumerate() {
                        if !flow_instruction.operands.contains(&index(*call)) {
                            continue;
                        }
                        let IrInstruction::Define {
                            result,
                            ty,
                            operation:
                                IrOperation::ProjectStruct {
                                    aggregate,
                                    nominal: source,
                                    field,
                                    consume_root: true,
                                },
                        } = &function.blocks()[other_block].instructions()[other_index]
                        else {
                            admitted = false;
                            continue;
                        };
                        if other_block != block_index
                            || other_index <= call_index
                            || aggregate != call
                            || source != nominal
                            || !seen_fields.insert(*field)
                            || fields.get(*field as usize).map(|field| field.ty()) != Some(*ty)
                        {
                            admitted = false;
                            continue;
                        }
                        projections.push((*result, *ty, *field));
                    }
                }
                if !admitted {
                    continue;
                }
                for (projection, ty, field) in projections {
                    let Some(child) = self.slot(projection) else {
                        continue;
                    };
                    let Some(argument) = call_reuse_operand_for_type(
                        program,
                        function,
                        *call,
                        operation,
                        ty,
                        sequential,
                        |argument| !in_place.contains(&index(argument)),
                    )?
                    else {
                        continue;
                    };
                    let input = self.slot(argument).ok_or(BackendFailure::InvalidIr)?;
                    let children = BTreeSet::from([input, child]);
                    if children.contains(&parent)
                        || children.iter().any(|slot| {
                            placed.contains(slot)
                                || self.destination(*slot).is_some()
                                || self.is_exposed(*slot)
                        })
                    {
                        continue;
                    }
                    let reuse = FieldReuse {
                        call: index(*call),
                        argument: index(argument),
                        projection: index(projection),
                    };
                    let (conflicts, _) = graph.interference_with_field_reuse(&types, Some(&reuse));
                    let values: Vec<_> = children
                        .iter()
                        .chain(std::iter::once(&parent))
                        .flat_map(|slot| members[*slot].iter().copied())
                        .collect();
                    if values
                        .iter()
                        .any(|left| values.iter().any(|right| conflicts[*left].contains(right)))
                    {
                        continue;
                    }
                    let destination = FieldDestination {
                        parent_slot: parent,
                        nominal: *nominal,
                        field,
                    };
                    for child in children {
                        self.fields[child] = Some(destination);
                        placed.insert(child);
                    }
                    placed.insert(parent);
                    break;
                }
            }
        }
        // This also protects later address resolution from cycles and from a
        // child being backed by less storage than its complete parent requires.
        for (child, field) in self.fields.iter().enumerate() {
            if let Some(field) = field
                && (field.parent_slot == child
                    || self.field_destination(field.parent_slot).is_some()
                    || self.destination(child).is_some()
                    || self.destination(field.parent_slot).is_some()
                    || self.slots[field.parent_slot] != IrType::Nominal(field.nominal))
            {
                return Err(BackendFailure::InvalidIr);
            }
        }
        Ok(())
    }

    /// Redirect a value's construction into the fresh place that consumes it.
    /// This changes physical placement, not source ownership or initialization:
    /// no old content is overwritten. Input/result backing reuse is selected
    /// separately by `call_reuse_operand` and checked CFG liveness.
    ///
    /// The single-use condition preserves independent snapshots and exposed
    /// views. Both definitions must execute in the same block, hence the same
    /// dynamic iteration. A static destination must be in an acyclic block.
    /// Single-use alone cannot exclude a
    /// previous iteration's address alias during the producer's reads.
    /// AddressOf already freezes the value's storage group;
    /// no other definition can subsequently reuse it.
    fn select_destinations(
        &mut self,
        function: &IrFunction,
        graph: &FlowGraph,
    ) -> Result<(), BackendFailure> {
        let mut uses = vec![0_u8; self.values.len()];
        for block in &graph.blocks {
            for value in block
                .instructions
                .iter()
                .flat_map(|instruction| &instruction.operands)
                .chain(&block.terminal_uses)
            {
                uses[*value] = uses[*value].saturating_add(1);
            }
        }
        let mut members = vec![0_usize; self.slots.len()];
        for slot in self.values.iter().flatten() {
            members[*slot] += 1;
        }
        for (block_index, block) in function.blocks().iter().enumerate() {
            if graph.reentered(block_index) {
                continue;
            }
            let mut defined = BTreeSet::new();
            for instruction in block.instructions() {
                let IrInstruction::Define {
                    result,
                    ty,
                    operation,
                } = instruction
                else {
                    continue;
                };
                if let IrOperation::AddressOf { value, referent } = operation
                    && let Some(slot) = self.slot(*value)
                    && members[slot] == 1
                    && uses[index(*value)] == 1
                    && defined.contains(value)
                {
                    if *ty != IrType::Address(*referent) || self.slots[slot] != referent.ty() {
                        return Err(BackendFailure::InvalidIr);
                    }
                    self.destinations[slot] = Some(*result);
                }
                defined.insert(*result);
            }
        }
        Ok(())
    }
}

/// The emitter must read all incoming edge values before writing any aggregate
/// block parameter. Slot assignment does not turn parallel phi transfer into
/// sequential assignment; in particular two loop carries may exchange slots.
struct FlowGraph {
    entry_parameters: Vec<usize>,
    blocks: Vec<FlowBlock>,
    coalesce: bool,
}

struct FlowBlock {
    parameters: Vec<usize>,
    instructions: Vec<FlowInstruction>,
    terminal_uses: Vec<usize>,
    successors: Vec<usize>,
    transfers: Vec<(usize, usize)>,
}

struct FlowInstruction {
    result: Option<usize>,
    operands: Vec<usize>,
    /// Only these operations permit their result to overwrite this one input
    /// after every operand has been read. This is not an ownership annotation.
    reuse: Option<usize>,
    exposed: Option<usize>,
}

/// A finite union of definition identities: no seed yet, one, or several.
#[derive(Clone, Copy, Eq, PartialEq)]
enum ValueOrigin {
    Pending,
    Definition(usize),
    Mixed,
}

impl FlowGraph {
    /// Transfers preserve contents; all other definitions introduce contents.
    /// Union to a fixed point so a loop carrying its input unchanged keeps
    /// that input's origin, but any path supplying a different definition
    /// invalidates the whole downstream carry chain.
    fn origins(&self, values: usize) -> Vec<Option<usize>> {
        let mut origins = vec![ValueOrigin::Pending; values];
        for value in self
            .entry_parameters
            .iter()
            .copied()
            .chain(self.blocks.iter().flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .filter_map(|instruction| instruction.result)
            }))
        {
            origins[value] = ValueOrigin::Definition(value);
        }
        loop {
            let mut changed = false;
            for (destination, source) in self.blocks.iter().flat_map(|block| &block.transfers) {
                let origin = match (origins[*destination], origins[*source]) {
                    (ValueOrigin::Pending, source) => source,
                    (destination, ValueOrigin::Pending) => destination,
                    (left, right) if left == right => left,
                    _ => ValueOrigin::Mixed,
                };
                if origins[*destination] != origin {
                    origins[*destination] = origin;
                    changed = true;
                }
            }
            if !changed {
                return origins
                    .into_iter()
                    .map(|origin| match origin {
                        ValueOrigin::Definition(value) => Some(value),
                        ValueOrigin::Pending | ValueOrigin::Mixed => None,
                    })
                    .collect();
            }
        }
    }

    fn definitions(&self) -> impl Iterator<Item = usize> + '_ {
        self.entry_parameters
            .iter()
            .copied()
            .chain(self.blocks.iter().flat_map(|block| {
                block.parameters.iter().copied().chain(
                    block
                        .instructions
                        .iter()
                        .filter_map(|instruction| instruction.result),
                )
            }))
    }

    /// Whether a later CFG visit can overwrite this block's static backing.
    /// No source ownership inference is needed for an acyclic initialization.
    fn reentered(&self, block: usize) -> bool {
        let mut pending = self.blocks[block].successors.clone();
        let mut seen = BTreeSet::new();
        while let Some(next) = pending.pop() {
            if next == block {
                return true;
            }
            if seen.insert(next) {
                pending.extend(self.blocks[next].successors.iter().copied());
            }
        }
        false
    }

    fn from_function(
        program: &IrProgram,
        function: &IrFunction,
        sequential: bool,
    ) -> Result<Self, BackendFailure> {
        let blocks = function
            .blocks()
            .iter()
            .map(|block| {
                let (successors, transfers) = match block.terminator() {
                    IrTerminator::Jump {
                        target, arguments, ..
                    } => (
                        vec![target.index()],
                        function
                            .blocks()
                            .get(target.index())
                            .map(|block| {
                                block
                                    .parameters()
                                    .iter()
                                    .zip(arguments)
                                    .map(|((parameter, _), argument)| {
                                        (index(*parameter), index(*argument))
                                    })
                                    .collect()
                            })
                            .unwrap_or_default(),
                    ),
                    IrTerminator::Match { targets, .. } => (
                        targets
                            .iter()
                            .map(|target| target.block().index())
                            .collect(),
                        Vec::new(),
                    ),
                    IrTerminator::IntegerMatch {
                        targets, default, ..
                    } => (
                        targets
                            .iter()
                            .map(|target| target.block().index())
                            .chain(default.iter().map(|target| target.index()))
                            .collect(),
                        Vec::new(),
                    ),
                    IrTerminator::Return { .. } | IrTerminator::Unreachable => {
                        (Vec::new(), Vec::new())
                    }
                };
                FlowBlock {
                    parameters: block
                        .parameters()
                        .iter()
                        .map(|(value, _)| index(*value))
                        .collect(),
                    instructions: block
                        .instructions()
                        .iter()
                        .map(FlowInstruction::from_ir)
                        .collect(),
                    terminal_uses: block
                        .terminator()
                        .operands()
                        .into_iter()
                        .map(index)
                        .collect(),
                    successors,
                    transfers,
                }
            })
            .collect();
        let mut graph = Self {
            entry_parameters: function
                .parameters()
                .iter()
                .map(|(value, _)| index(*value))
                .collect(),
            blocks,
            // A refused ordinary hand-out reads its arguments at join.
            coalesce: sequential || function.overlaps().is_empty(),
        };
        // Call reuse reads origins, which depend only on definitions and
        // transfers, so it is selected once the rest of the graph exists.
        let values = function.value_types().len();
        graph.validate(values)?;
        let in_place = in_place_inputs(function, &graph.origins(values));
        for (flow, block) in graph.blocks.iter_mut().zip(function.blocks()) {
            for (node, instruction) in flow.instructions.iter_mut().zip(block.instructions()) {
                if let IrInstruction::Define {
                    result,
                    operation: operation @ IrOperation::Call { .. },
                    ..
                } = instruction
                {
                    node.reuse = call_reuse_operand(
                        program,
                        function,
                        *result,
                        operation,
                        sequential,
                        |argument| !in_place.contains(&index(argument)),
                    )?
                    .map(index);
                }
            }
        }
        Ok(graph)
    }

    fn plan(
        &self,
        types: Vec<Option<IrType>>,
        returned: &[usize],
    ) -> Result<FunctionStoragePlan, BackendFailure> {
        self.validate(types.len())?;
        if returned.iter().any(|value| *value >= types.len()) {
            return Err(BackendFailure::InvalidIr);
        }
        let mut groups: Vec<BTreeSet<usize>> = (0..types.len())
            .map(|value| BTreeSet::from([value]))
            .collect();
        let mut representative: Vec<usize> = (0..types.len()).collect();
        if self.coalesce {
            let (interference, frozen) = self.interference(&types);
            // Update and CFG transfer neighbors can reuse backing. Returned
            // values can also share their caller's destination, but returning
            // on different edges does not by itself prove their storage dead:
            // all definitions, reads, drops and exposed addresses still take
            // part in the same interference check. If every returned group
            // joins, the emitter can omit its frame slot and return copy.
            // A group containing an entry parameter additionally needs the
            // prologue's private-input-before-result ordering. Its input
            // transfer remains; no caller input/result equality is assumed.
            let candidates = self
                .blocks
                .iter()
                .flat_map(|block| {
                    block
                        .instructions
                        .iter()
                        .filter_map(|instruction| Some((instruction.result?, instruction.reuse?)))
                        .chain(block.transfers.iter().copied())
                })
                .chain(
                    returned.first().into_iter().flat_map(|first| {
                        returned.iter().skip(1).map(move |other| (*first, *other))
                    }),
                );
            for (left, right) in candidates {
                if types[left].is_none() || types[left] != types[right] {
                    continue;
                }
                let a = representative[left];
                let b = representative[right];
                if a == b
                    || groups[a]
                        .iter()
                        .chain(&groups[b])
                        .any(|value| frozen.contains(value))
                    || groups[a].iter().any(|left| {
                        groups[b]
                            .iter()
                            .any(|right| interference[*left].contains(right))
                    })
                {
                    continue;
                }
                let (keep, remove) = (a.min(b), a.max(b));
                for member in std::mem::take(&mut groups[remove]) {
                    representative[member] = keep;
                    groups[keep].insert(member);
                }
            }
        }
        let mut values = vec![None; types.len()];
        let mut slots = Vec::new();
        let mut assigned = vec![None; types.len()];
        for (value, ty) in types.into_iter().enumerate() {
            if let Some(ty) = ty {
                let slot = *assigned[representative[value]].get_or_insert_with(|| {
                    slots.push(ty);
                    slots.len() - 1
                });
                values[value] = Some(slot);
            }
        }
        let destinations = vec![None; slots.len()];
        let fields = vec![None; slots.len()];
        let read_through = vec![None; slots.len()];
        let exposed = self
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| instruction.exposed)
            .filter_map(|value| values[value])
            .collect();
        Ok(FunctionStoragePlan {
            origins: self.origins(values.len()),
            values,
            slots,
            exposed,
            destinations,
            fields,
            read_through,
            snapshot_copies: BTreeMap::new(),
            snapshot_backing: BTreeSet::new(),
        })
    }

    fn validate(&self, values: usize) -> Result<(), BackendFailure> {
        if self.blocks.is_empty()
            || self.entry_parameters.iter().any(|value| *value >= values)
            || self.blocks.iter().any(|block| {
                block
                    .parameters
                    .iter()
                    .chain(&block.terminal_uses)
                    .any(|value| *value >= values)
                    || block
                        .successors
                        .iter()
                        .any(|target| *target >= self.blocks.len())
                    || block
                        .transfers
                        .iter()
                        .any(|(a, b)| *a >= values || *b >= values)
                    || block.instructions.iter().any(|instruction| {
                        instruction.result.is_some_and(|value| value >= values)
                            || instruction.operands.iter().any(|value| *value >= values)
                            || instruction.reuse.is_some_and(|value| value >= values)
                            || instruction.exposed.is_some_and(|value| value >= values)
                    })
            })
        {
            return Err(BackendFailure::InvalidIr);
        }
        Ok(())
    }

    fn live_in(&self) -> Vec<BTreeSet<usize>> {
        let mut entering = vec![BTreeSet::new(); self.blocks.len()];
        loop {
            let mut changed = false;
            for (ordinal, block) in self.blocks.iter().enumerate().rev() {
                let mut live = self.live_after(block, &entering);
                for instruction in block.instructions.iter().rev() {
                    if let Some(result) = instruction.result {
                        live.remove(&result);
                    }
                    live.extend(instruction.operands.iter().copied());
                }
                for parameter in &block.parameters {
                    live.remove(parameter);
                }
                // Function parameters are defined in the activation's
                // prologue, not by executing block zero. Keep their uses in
                // this fixed point: an edge back to block zero must preserve
                // an original parameter across the previous iteration.
                if entering[ordinal] != live {
                    entering[ordinal] = live;
                    changed = true;
                }
            }
            if !changed {
                return entering;
            }
        }
    }

    fn live_after(&self, block: &FlowBlock, entering: &[BTreeSet<usize>]) -> BTreeSet<usize> {
        let mut live: BTreeSet<_> = block.terminal_uses.iter().copied().collect();
        for successor in &block.successors {
            live.extend(entering[*successor].iter().copied());
        }
        live
    }

    fn interference(&self, types: &[Option<IrType>]) -> (Vec<BTreeSet<usize>>, BTreeSet<usize>) {
        self.interference_with_field_reuse(types, None)
    }

    fn interference_with_field_reuse(
        &self,
        types: &[Option<IrType>],
        reuse: Option<&FieldReuse>,
    ) -> (Vec<BTreeSet<usize>>, BTreeSet<usize>) {
        let entering = self.live_in();
        let mut conflicts = vec![BTreeSet::new(); types.len()];
        let mut frozen = BTreeSet::new();
        let mut conflict = |a: usize, b: usize| {
            if a != b && types[a].is_some() && types[b].is_some() {
                conflicts[a].insert(b);
                conflicts[b].insert(a);
            }
        };
        for (ordinal, block) in self.blocks.iter().enumerate() {
            let mut live = self.live_after(block, &entering);
            for instruction in block.instructions.iter().rev() {
                if let Some(exposed) = instruction.exposed {
                    frozen.insert(exposed);
                }
                if let Some(result) = instruction.result {
                    // Even an unused definition writes its assigned backing.
                    for other in &live {
                        if !reuse
                            .is_some_and(|reuse| result == reuse.projection && *other == reuse.call)
                        {
                            conflict(result, *other);
                        }
                    }
                    // An arbitrary result destination may be written before
                    // a call/constructor has finished reading its operands.
                    // Only a selected update has an explicit read-then-write
                    // contract permitting its base operand's reuse.
                    for operand in &instruction.operands {
                        let field_transfer = reuse.is_some_and(|reuse| {
                            (result == reuse.call && *operand == reuse.argument)
                                || (result == reuse.projection && *operand == reuse.call)
                        });
                        if Some(*operand) != instruction.reuse && !field_transfer {
                            conflict(result, *operand);
                        }
                    }
                    live.remove(&result);
                }
                live.extend(instruction.operands.iter().copied());
            }
            let parameters: Vec<_> = block
                .parameters
                .iter()
                .chain(self.entry_parameters.iter().filter(|_| ordinal == 0))
                .copied()
                .collect();
            // Phi and function parameter stores happen even for unused
            // parameters. Keep all destinations distinct, and protect every
            // value live across those writes, including outer loop values.
            for parameter in &parameters {
                for other in live.iter().chain(&parameters) {
                    conflict(*parameter, *other);
                }
            }
        }
        (conflicts, frozen)
    }
}

/// Selects the one checked owned binding whose backing may receive this
/// ordinary call's whole result: a consumed input, or a copy input for which
/// `admit_copy` holds. Planning keeps the ordinary interference checks, so an
/// input read after the call, or exposed, keeps its backing. A callee whose
/// result crosses through a destination preserves original indirect inputs
/// across result writes, using entry captures or proved path-local captures
/// before invalidation, so making that destination equal this one input
/// address preserves argument evaluation; the callee receives a copied input
/// exactly as a consumed one. A callee whose result returns as a value or in
/// registers may read an input in place, and its caller stores the result
/// only after the call returns (compiler/storage-placement).
/// Calls which can leave the current synchronous extent keep distinct storage.
fn call_reuse_operand(
    program: &IrProgram,
    caller: &IrFunction,
    result: IrValueId,
    operation: &IrOperation,
    sequential: bool,
    admit_copy: impl Fn(IrValueId) -> bool,
) -> Result<Option<IrValueId>, BackendFailure> {
    let ty = caller.value_type(result).ok_or(BackendFailure::InvalidIr)?;
    call_reuse_operand_for_type(program, caller, result, operation, ty, sequential, admit_copy)
}

fn call_reuse_operand_for_type(
    program: &IrProgram,
    caller: &IrFunction,
    result: IrValueId,
    operation: &IrOperation,
    input_type: IrType,
    sequential: bool,
    admit_copy: impl Fn(IrValueId) -> bool,
) -> Result<Option<IrValueId>, BackendFailure> {
    let IrOperation::Call {
        function,
        arguments,
    } = operation
    else {
        return Err(BackendFailure::InvalidIr);
    };
    if !sequential && !caller.overlaps().is_empty() {
        return Ok(None);
    }
    let mut source_calls = caller
        .source_calls()
        .iter()
        .filter(|call| call.result() == result);
    let Some(source_call) = source_calls.next() else {
        return Ok(None);
    };
    if source_calls.next().is_some() || source_call.arguments().len() != arguments.len() {
        return Err(BackendFailure::InvalidIr);
    }
    let callee = program
        .functions()
        .get(*function as usize)
        .ok_or(BackendFailure::InvalidIr)?;
    let Some(signature) = callee.source_signature() else {
        return Ok(None);
    };
    if (!sequential && !callee.overlaps().is_empty())
        || signature.result() != IrSourceMode::Own
        || signature.parameters().len() != arguments.len()
        || callee.result() != caller.value_type(result).ok_or(BackendFailure::InvalidIr)?
        || !is_stored_aggregate(program, callee.result())?
    {
        return Ok(None);
    }
    let mut candidate = None;
    for ((argument, source), mode) in arguments
        .iter()
        .zip(source_call.arguments())
        .zip(signature.parameters())
    {
        // A non-consuming occurrence of an owned stored aggregate binding is
        // a copy [OWN-1], so same-typed inputs are all consumed or all copies.
        let binding = match source {
            IrSourceArgument::Binding { consume_root } => *consume_root || admit_copy(*argument),
            _ => false,
        };
        if binding
            && *mode == IrSourceMode::Own
            && caller.value_type(*argument) == Some(input_type)
        {
            if candidate.is_some() {
                return Ok(None);
            }
            candidate = Some(*argument);
        }
    }
    Ok(candidate)
}

/// Values whose storage may instead be read in place: entry parameters
/// (incoming places) and Load snapshots (read-through), with every value
/// carrying one of them unchanged through CFG transfers. Joining such storage
/// with a non-consumed input's call result would force the private copy the
/// in-place read avoids (compiler/storage-placement).
fn in_place_inputs(function: &IrFunction, origins: &[Option<usize>]) -> BTreeSet<usize> {
    let roots: BTreeSet<_> = function
        .parameters()
        .iter()
        .map(|(value, _)| index(*value))
        .chain(
            function
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .filter_map(|instruction| match instruction {
                    IrInstruction::Define {
                        result,
                        operation: IrOperation::Load { .. },
                        ..
                    } => Some(index(*result)),
                    _ => None,
                }),
        )
        .collect();
    origins
        .iter()
        .enumerate()
        .filter_map(|(value, origin)| {
            origin
                .is_some_and(|origin| roots.contains(&origin))
                .then_some(value)
        })
        .collect()
}

impl FlowInstruction {
    /// Call reuse needs the complete graph's origins; `FlowGraph::from_function`
    /// selects it afterwards.
    fn from_ir(instruction: &IrInstruction) -> Self {
        let (result, reuse, exposed) = match instruction {
            IrInstruction::Define {
                result, operation, ..
            } => {
                let reuse = match operation {
                    IrOperation::InsertStruct { aggregate, .. } => Some(index(*aggregate)),
                    _ => None,
                };
                let exposed = match operation {
                    IrOperation::AddressOf { value, .. } => Some(index(*value)),
                    IrOperation::SliceFromRun { run, .. } => Some(index(*run)),
                    _ => None,
                };
                (Some(index(*result)), reuse, exposed)
            }
            IrInstruction::StoreSlice { .. }
            | IrInstruction::IndexedMark { .. }
            | IrInstruction::Store { .. }
            | IrInstruction::Drops(_)
            | IrInstruction::Analysis(_) => (None, None, None),
        };
        Self {
            result,
            operands: instruction.operands().into_iter().map(index).collect(),
            reuse,
            exposed,
        }
    }
}

fn index(value: IrValueId) -> usize {
    value.ordinal() as usize
}

#[cfg(test)]
mod tests {
    #![allow(clippy::panic)]

    use super::*;

    const AGGREGATE: IrType = IrType::Buffer {
        element: crate::IrElement(0),
    };

    fn define(result: usize, operands: &[usize], reuse: Option<usize>) -> FlowInstruction {
        FlowInstruction {
            result: Some(result),
            operands: operands.to_vec(),
            reuse,
            exposed: None,
        }
    }

    fn block(
        parameters: &[usize],
        instructions: Vec<FlowInstruction>,
        uses: &[usize],
    ) -> FlowBlock {
        FlowBlock {
            parameters: parameters.to_vec(),
            instructions,
            terminal_uses: uses.to_vec(),
            successors: Vec::new(),
            transfers: Vec::new(),
        }
    }

    fn plan(graph: &FlowGraph, values: usize) -> FunctionStoragePlan {
        plan_returning(graph, values, &[])
    }

    fn plan_returning(graph: &FlowGraph, values: usize, returned: &[usize]) -> FunctionStoragePlan {
        let types = vec![Some(AGGREGATE); values];
        let (conflicts, _) = graph.interference(&types);
        let plan = graph.plan(types, returned).expect("well-formed flow graph");
        for (value, others) in conflicts.iter().enumerate() {
            for other in others {
                assert_ne!(
                    plan.values[value], plan.values[*other],
                    "interfering values {value} and {other}"
                );
            }
        }
        compare_execution(graph, &plan);
        plan
    }

    #[test]
    fn unchanged_loop_carries_keep_one_origin_but_updates_do_not() {
        for update in [false, true] {
            let mut entry = block(&[], Vec::new(), &[0]);
            entry.successors.push(1);
            entry.transfers.push((1, 0));
            let instructions = if update {
                vec![define(2, &[1], Some(1))]
            } else {
                Vec::new()
            };
            let carried = if update { 2 } else { 1 };
            let mut body = block(&[1], instructions, &[carried]);
            body.successors.push(1);
            body.transfers.push((1, carried));
            let graph = FlowGraph {
                entry_parameters: vec![0],
                blocks: vec![entry, body],
                coalesce: true,
            };
            let storage = plan(&graph, 3);
            assert_eq!(storage.values[0], storage.values[1]);
            assert_eq!(storage.holds_only(IrValueId(0)), !update);
            if update {
                assert_eq!(storage.values[0], storage.values[2]);
            }
        }
    }

    #[test]
    fn carried_origins_follow_all_predecessors_without_relying_on_slot_equality() {
        let mut entry = block(&[], Vec::new(), &[0]);
        entry.successors.push(1);
        entry.transfers.push((1, 0));
        let mut body = block(&[1], Vec::new(), &[0, 1]);
        body.successors.push(2);
        body.transfers.push((2, 1));
        let mut graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![entry, body, block(&[2], Vec::new(), &[2])],
            coalesce: true,
        };
        let storage = plan(&graph, 3);
        assert_ne!(storage.values[0], storage.values[1]);
        assert_eq!(storage.origins, vec![Some(0); 3]);

        let mut alternative = block(&[], vec![define(3, &[], None)], &[3]);
        alternative.successors.push(2);
        alternative.transfers.push((2, 3));
        graph.blocks[0].successors.push(3);
        graph.blocks.push(alternative);
        assert_eq!(graph.origins(4), vec![Some(0), Some(0), None, Some(3)]);

        let mut cycle = block(&[1], Vec::new(), &[1]);
        cycle.successors.push(1);
        cycle.transfers.push((1, 1));
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(&[], Vec::new(), &[0]), cycle],
            coalesce: true,
        };
        assert_eq!(graph.origins(2), vec![Some(0), None]);
    }

    #[test]
    fn field_transfer_exceptions_are_local_and_preserve_frozen_values() {
        let reuse = FieldReuse {
            call: 1,
            argument: 0,
            projection: 2,
        };
        let types = vec![Some(AGGREGATE); 5];
        let mut graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(
                &[],
                vec![
                    define(1, &[0], None),
                    define(2, &[1], None),
                    define(4, &[], None),
                    define(3, &[1], None),
                ],
                &[2, 3],
            )],
            coalesce: true,
        };
        let (ordinary, _) = graph.interference(&types);
        assert!(ordinary[1].contains(&0));
        assert!(ordinary[1].contains(&2));
        let (selected, _) = graph.interference_with_field_reuse(&types, Some(&reuse));
        assert!(!selected[1].contains(&0));
        assert!(!selected[1].contains(&2));
        assert!(selected[1].contains(&3), "other projection still writes");
        assert!(selected[1].contains(&4), "other definition still writes");

        graph.blocks[0].terminal_uses.push(0);
        graph.blocks[0].instructions[0].exposed = Some(0);
        let (selected, frozen) = graph.interference_with_field_reuse(&types, Some(&reuse));
        assert!(selected[1].contains(&0), "live input is not a dead operand");
        assert_eq!(frozen, BTreeSet::from([0]));
    }

    #[test]
    fn a_nonzero_result_field_can_back_an_owned_parameter_and_returned_child() {
        with_program(
            br#"nocopy struct Row {
  left: u64;
  right: u64;
}

fn split(value: Row) -> (observed: u64, updated: Row) pure {
  let observed = value.left;
  return observed, move value;
}

fn relay(value: Row) -> result: Row pure {
  let (observed, updated) = split(value: move value);
  return move updated;
}

fn main() -> status: std::process::ExitStatus pure {
  let value = Row(left: 3_u64, right: 5_u64);
  let result = relay(value: move value);
  if result.right != 5_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let relay = program
                    .functions()
                    .iter()
                    .find(|function| function.name() == "relay")
                    .expect("relay");
                let plan = FunctionStoragePlan::build(program, relay).expect("plan");
                let parameter = plan.slot(relay.parameters()[0].0).expect("owned input");
                let returned = relay
                    .blocks()
                    .iter()
                    .find_map(|block| match block.terminator() {
                        IrTerminator::Return { value, .. } => plan.slot(*value),
                        _ => None,
                    })
                    .expect("owned result");
                let field = plan.field_destination(parameter).expect("input field");
                assert_eq!(field.field, 1);
                assert_eq!(plan.field_destination(returned), Some(field));
                assert_eq!(plan.allocation_root(parameter), field.parent_slot);
                assert_eq!(plan.allocation_root(returned), field.parent_slot);
                assert_eq!(plan.field_destination(field.parent_slot), None);
                assert_eq!(plan.destination(parameter), None);
                assert_eq!(plan.destination(returned), None);
                assert_eq!(
                    super::super::emitter::places::returned_storage_slot(relay, &plan),
                    None,
                    "the complete parent cannot use the smaller caller result buffer"
                );
            },
        );
    }

    #[test]
    fn exclusive_returns_construct_in_one_destination() {
        for successors in [[1, 2], [2, 1]] {
            let mut entry = block(&[], Vec::new(), &[]);
            entry.successors.extend(successors);
            let graph = FlowGraph {
                entry_parameters: Vec::new(),
                blocks: vec![
                    entry,
                    block(&[], vec![define(0, &[], None)], &[0]),
                    block(&[], vec![define(1, &[], None)], &[1]),
                ],
                coalesce: true,
            };
            let plan = plan_returning(&graph, 2, &[0, 1]);
            assert_eq!(plan.slots.len(), 1);
        }
    }

    #[test]
    fn an_alternative_return_cannot_overwrite_a_value_read_in_a_successor() {
        let mut entry = block(&[], vec![define(0, &[], None)], &[]);
        entry.successors.extend([2, 1]);
        let mut alternative = block(&[], vec![define(1, &[], None)], &[]);
        alternative.successors.push(3);
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![
                entry,
                block(&[], Vec::new(), &[0]),
                alternative,
                block(&[], Vec::new(), &[0, 1]),
            ],
            coalesce: true,
        };
        let plan = plan_returning(&graph, 2, &[0, 1]);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    #[test]
    fn an_exposed_return_keeps_its_backing_after_its_last_direct_read() {
        let mut expose = define(1, &[0], None);
        expose.exposed = Some(0);
        let mut entry = block(&[], vec![define(0, &[], None), expose], &[]);
        entry.successors.extend([2, 1]);
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![
                entry,
                block(&[], Vec::new(), &[0]),
                block(&[], vec![define(2, &[], None)], &[1, 2]),
            ],
            coalesce: true,
        };
        let plan = plan_returning(&graph, 3, &[0, 2]);
        assert_ne!(plan.values[0], plan.values[2]);
    }

    #[test]
    fn an_alternative_return_preserves_values_read_after_a_backedge() {
        let mut entry = block(&[], Vec::new(), &[]);
        entry.successors.extend([2, 1]);
        let mut body = block(&[], vec![define(1, &[0], None), define(2, &[], None)], &[]);
        body.successors.extend([2, 3]);
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![
                entry,
                block(&[], Vec::new(), &[0]),
                body,
                block(&[], Vec::new(), &[2]),
            ],
            coalesce: true,
        };
        let plan = plan_returning(&graph, 3, &[0, 2]);
        assert_ne!(plan.values[0], plan.values[2]);
    }

    #[test]
    fn deferred_return_values_keep_distinct_destinations() {
        let mut entry = block(&[], Vec::new(), &[]);
        entry.successors.extend([1, 2]);
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![
                entry,
                block(&[], vec![define(0, &[], None)], &[0]),
                block(&[], vec![define(1, &[], None)], &[1]),
            ],
            coalesce: false,
        };
        let plan = plan_returning(&graph, 2, &[0, 1]);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    /// A separate concrete oracle executes value snapshots and physical
    /// slots together. It does not read liveness or interference. Definitions
    /// write even when dead, every operand is checked, and loop transfers are
    /// simultaneous. Eight trips exercise reuse across dynamic definitions;
    /// this finite test trace is unrelated to source proof acceptance.
    fn compare_execution(graph: &FlowGraph, plan: &FunctionStoragePlan) {
        let mut values = vec![None; plan.values.len()];
        let mut storage = vec![None; plan.slots.len()];
        for parameter in &graph.entry_parameters {
            let value = 100 + *parameter as u64;
            values[*parameter] = Some(value);
            storage[plan.values[*parameter].expect("aggregate parameter")] = Some(value);
        }
        let read = |value: usize, values: &[Option<u64>], storage: &[Option<u64>]| {
            let expected = values[value].expect("read defined value");
            let slot = plan.values[value].expect("aggregate operand");
            assert_eq!(
                storage[slot],
                Some(expected),
                "value {value} changed in slot {slot}"
            );
            expected
        };
        let mut at = 0;
        let mut previous: Option<usize> = None;
        for _ in 0..graph.blocks.len() * 8 {
            let block = &graph.blocks[at];
            if let Some(previous) = previous {
                let transfers: Vec<_> = graph.blocks[previous]
                    .transfers
                    .iter()
                    .map(|(destination, source)| (*destination, read(*source, &values, &storage)))
                    .collect();
                for (destination, value) in transfers {
                    values[destination] = Some(value);
                    storage[plan.values[destination].expect("aggregate phi")] = Some(value);
                }
            }
            for instruction in &block.instructions {
                let answer = instruction.operands.iter().fold(1_u64, |answer, operand| {
                    answer
                        .wrapping_mul(31)
                        .wrapping_add(read(*operand, &values, &storage))
                });
                if let Some(result) = instruction.result {
                    let answer = answer.wrapping_mul(17).wrapping_add(result as u64);
                    values[result] = Some(answer);
                    storage[plan.values[result].expect("aggregate definition")] = Some(answer);
                }
            }
            for operand in &block.terminal_uses {
                read(*operand, &values, &storage);
            }
            let Some(successor) = block.successors.first() else {
                break;
            };
            previous = Some(at);
            at = *successor;
        }
    }

    #[test]
    fn dense_loop_updates_and_edges_share_one_backing() {
        // bb0: a = fixed_vector; jump bb1(a)
        // bb1(p): next = run_boundary(p); jump bb1(next)
        let mut entry = block(&[], vec![define(0, &[], None)], &[0]);
        entry.successors.push(1);
        entry.transfers.push((1, 0));
        let mut body = block(&[1], vec![define(2, &[1], Some(1))], &[2]);
        body.successors.push(1);
        body.transfers.push((1, 2));
        let plan = plan(
            &FlowGraph {
                entry_parameters: Vec::new(),
                blocks: vec![entry, body],
                coalesce: true,
            },
            3,
        );
        assert_eq!(plan.slots.len(), 1);
    }

    #[test]
    fn an_old_snapshot_live_after_an_update_stays_separate() {
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(&[], vec![define(1, &[0], Some(0))], &[0, 1])],
            coalesce: true,
        };
        assert_ne!(plan(&graph, 2).values[0], plan(&graph, 2).values[1]);
    }

    #[test]
    fn a_backedge_to_entry_preserves_original_function_parameters() {
        let mut body = block(&[], vec![define(1, &[0], Some(0))], &[1]);
        body.successors.push(0);
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![body],
            coalesce: true,
        };
        let plan = plan(&graph, 2);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    #[test]
    fn an_unused_definition_still_cannot_clobber_a_live_value() {
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(&[], vec![define(1, &[0], Some(0))], &[0])],
            coalesce: true,
        };
        let plan = plan(&graph, 2);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    #[test]
    fn swapped_loop_parameters_require_distinct_destinations() {
        // Both backedge sources must be snapshotted before either parameter
        // slot is overwritten. Storage coalescing cannot turn this into two
        // sequential copies, even though each transfer is individually legal.
        let mut entry = block(&[], Vec::new(), &[0, 1]);
        entry.successors.push(1);
        entry.transfers.extend([(2, 0), (3, 1)]);
        let mut body = block(&[2, 3], Vec::new(), &[3, 2]);
        body.successors.push(1);
        body.transfers.extend([(2, 3), (3, 2)]);
        let graph = FlowGraph {
            entry_parameters: vec![0, 1],
            blocks: vec![entry, body],
            coalesce: true,
        };
        let plan = plan(&graph, 4);
        assert_ne!(plan.values[2], plan.values[3]);
        assert_eq!(plan.values[0], plan.values[2]);
        assert_eq!(plan.values[1], plan.values[3]);
    }

    #[test]
    fn a_dead_phi_write_protects_an_outer_value() {
        let mut entry = block(&[], vec![define(0, &[], None)], &[0]);
        entry.successors.push(1);
        entry.transfers.push((1, 0));
        let body = block(&[1], Vec::new(), &[0]);
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![entry, body],
            coalesce: true,
        };
        let plan = plan(&graph, 2);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    #[test]
    fn a_phi_destination_may_reuse_an_owner_dropped_on_another_incoming_edge() {
        // bb0(old): branch left or right
        // left: jump joined(old)
        // right: fresh = construct; jump joined(fresh), dropping old
        // joined(answer): return answer
        // Coalescing answer with old is valid, but the right edge must read
        // old for cleanup before writing fresh to answer's backing. The
        // terminal-use oracle executes the right edge with that ordering.
        let mut entry = block(&[], Vec::new(), &[]);
        entry.successors.extend([2, 1]);
        let mut left = block(&[], Vec::new(), &[0]);
        left.successors.push(3);
        left.transfers.push((2, 0));
        let mut right = block(&[], vec![define(1, &[], None)], &[0, 1]);
        right.successors.push(3);
        right.transfers.push((2, 1));
        let joined = block(&[2], Vec::new(), &[2]);
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![entry, left, right, joined],
            coalesce: true,
        };
        let plan = plan(&graph, 3);
        assert_eq!(plan.values[0], plan.values[2]);
        assert_ne!(plan.values[1], plan.values[2]);
    }

    #[test]
    fn exposed_values_are_frozen_even_after_their_last_direct_use() {
        let mut expose = define(1, &[0], None);
        expose.exposed = Some(0);
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(&[], vec![expose, define(2, &[0], Some(0))], &[2])],
            coalesce: true,
        };
        let plan = plan(&graph, 3);
        assert_ne!(plan.values[0], plan.values[2]);
        assert!(plan.is_exposed(plan.values[0].expect("stored exposed input")));
        assert!(!plan.is_exposed(plan.values[2].expect("stored update result")));
    }

    #[test]
    fn a_call_cannot_alias_a_last_use_argument_via_transitive_edge_unions() {
        let mut entry = block(&[], vec![define(0, &[], None)], &[0]);
        entry.successors.push(1);
        entry.transfers.push((1, 0));
        let mut body = block(
            &[1],
            vec![define(2, &[1], Some(1)), define(3, &[2], None)],
            &[3],
        );
        body.successors.push(1);
        body.transfers.push((1, 3));
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![entry, body],
            coalesce: true,
        };
        let plan = plan(&graph, 4);
        assert_eq!(plan.values[1], plan.values[2]);
        assert_ne!(plan.values[2], plan.values[3]);
    }

    #[test]
    fn deferred_schedules_keep_distinct_backing() {
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(&[], vec![define(1, &[0], Some(0))], &[1])],
            coalesce: false,
        };
        let plan = plan(&graph, 2);
        assert_ne!(plan.values[0], plan.values[1]);
    }

    #[test]
    fn projections_and_loads_keep_snapshot_storage() {
        let graph = FlowGraph {
            entry_parameters: vec![0],
            blocks: vec![block(
                &[],
                vec![define(1, &[0], None), define(2, &[0], Some(0))],
                &[1, 2],
            )],
            coalesce: true,
        };
        let plan = plan(&graph, 3);
        assert_eq!(plan.values[0], plan.values[2]);
        assert_ne!(plan.values[1], plan.values[2]);
    }

    fn with_program(source: &[u8], test: impl FnOnce(&IrProgram)) {
        use crate::*;

        let limits = CompilerLimits::default();
        let inputs = [SourceInput::new("storage.wf", source)];
        let bundle = SourceBundle::with_prelude(&inputs, limits.source).expect("valid source");
        let LexOutcome::Complete(lexed) = lex(&bundle, limits.lexer) else {
            panic!("lex")
        };
        let TerminalOutcome::Complete(classified) =
            classify_terminals(&lexed, lexed.source_bundle().rule_set().grammar_hash(), limits.terminals)
        else {
            panic!("terminals")
        };
        let parsed = match parse(classified, limits.parser) {
            ParseOutcome::Complete(parsed) => parsed,
            other => panic!("parse: {other:?}"),
        };
        let FinalizeOutcome::Complete(finalized) = finalize(parsed, limits.finalizer) else {
            panic!("finalize")
        };
        let CanonicalOutcome::Complete(canonical) = audit_canonical(*finalized, limits.canonical)
        else {
            panic!("canonical")
        };
        let ResolutionOutcome::Complete(resolved) = resolve(canonical) else {
            panic!("resolve")
        };
        let checked = match check_semantics(&resolved, crate::VerdictScope::Bundle) {
            SemanticOutcome::Complete(checked) => checked,
            other => panic!("semantics: {other:?}"),
        };
        let program = lower_checked(*checked, OverlapLowering::Off).expect("lower");
        test(&program);
    }

    #[test]
    fn fresh_binding_destinations_keep_call_inputs_and_snapshots_separate() {
        with_program(
            br#"nocopy struct Row {
  left: u64;
  right: u64;
}

fn build(seed: u64) -> result: Row pure {
  let after = seed +wrap 1_u64;
  return Row(left: seed, right: after);
}

fn exchange(old: &Row) -> result: Row writes(old) {
  let previous = build(seed: 11_u64);
  swap(first: old, second: &previous);
  set old^.left = 99_u64;
  return move previous;
}

fn main() -> status: std::process::ExitStatus pure {
  let first = build(seed: 11_u64);
  let previous = exchange(old: &first);
  if first.left != 99_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  if previous.left != 11_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let mut direct_calls = 0;
                for function in program.functions() {
                    let plan = FunctionStoragePlan::build(program, function).expect("plan");
                    for block in function.blocks() {
                        for instruction in block.instructions() {
                            let IrInstruction::Define {
                                result, operation, ..
                            } = instruction
                            else {
                                continue;
                            };
                            let Some(slot) = plan.slot(*result) else {
                                continue;
                            };
                            if let Some(address) = plan.destination(slot) {
                                assert_eq!(
                                    plan.values
                                        .iter()
                                        .filter(|member| **member == Some(slot))
                                        .count(),
                                    1
                                );
                                assert!(block.instructions().iter().any(|instruction| matches!(instruction,
                                    IrInstruction::Define { result: target, operation: IrOperation::AddressOf { value, .. }, .. }
                                    if *target == address && value == result
                                )));
                                if let IrOperation::Call { arguments, .. } = operation {
                                    direct_calls += 1;
                                    for argument in arguments {
                                        assert_ne!(plan.slot(*argument), Some(slot));
                                        assert_ne!(*argument, address);
                                    }
                                }
                            }
                            if let IrOperation::Load { address, .. } = operation {
                                // Reading an existing place remains a snapshot,
                                // even when a later fresh owner adopts that snapshot.
                                assert_ne!(plan.destination(slot), Some(*address));
                            }
                        }
                    }
                }
                assert_eq!(
                    direct_calls, 2,
                    "each fresh owner receives its helper result directly"
                );
            },
        );
    }

    #[test]
    fn repeated_storage_is_distinct_from_acyclic_entry_and_exit_storage() {
        let mut entry = block(&[], Vec::new(), &[]);
        entry.successors.push(1);
        let mut header = block(&[], Vec::new(), &[]);
        header.successors.extend([2, 3]);
        let mut body = block(&[], Vec::new(), &[]);
        body.successors.push(1);
        let graph = FlowGraph {
            entry_parameters: Vec::new(),
            blocks: vec![entry, header, body, block(&[], Vec::new(), &[])],
            coalesce: true,
        };
        assert!(!graph.reentered(0));
        assert!(graph.reentered(1));
        assert!(graph.reentered(2));
        assert!(!graph.reentered(3));
    }

    #[test]
    fn a_synchronous_whole_result_reuses_one_consumed_owned_binding() {
        with_program(
            br#"nocopy struct Row {
  left: u64;
  right: u64;
}

fn pass(value: Row) -> result: Row pure {
  return move value;
}

fn relay(value: Row) -> result: Row pure {
  return pass(value: move value);
}

fn main() -> status: std::process::ExitStatus pure {
  let row = Row(left: 3_u64, right: 5_u64);
  let kept = relay(value: move row);
  if kept.left != 3_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let relay = program
                    .functions()
                    .iter()
                    .find(|function| function.name() == "relay")
                    .expect("relay");
                let plan = FunctionStoragePlan::build(program, relay).expect("plan");
                let (result, argument) = relay
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .find_map(|instruction| match instruction {
                        IrInstruction::Define {
                            result,
                            operation: IrOperation::Call { arguments, .. },
                            ..
                        } => Some((result.to_owned(), arguments[0])),
                        _ => None,
                    })
                    .expect("call");
                assert_eq!(plan.slot(result), plan.slot(argument));
            },
        );
    }

    #[test]
    fn several_same_typed_owned_inputs_do_not_choose_an_alias_candidate() {
        with_program(
            br#"nocopy struct Row {
  left: u64;
  right: u64;
}

fn choose(left: Row, right: Row) -> result: Row pure {
  return move right;
}

fn relay(left: Row, right: Row) -> result: Row pure {
  return choose(left: move left, right: move right);
}

fn main() -> status: std::process::ExitStatus pure {
  let left = Row(left: 1_u64, right: 2_u64);
  let right = Row(left: 3_u64, right: 4_u64);
  let kept = relay(left: move left, right: move right);
  if kept.left != 3_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let relay = program
                    .functions()
                    .iter()
                    .find(|function| function.name() == "relay")
                    .expect("relay");
                let plan = FunctionStoragePlan::build(program, relay).expect("plan");
                let (result, arguments) = relay
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .find_map(|instruction| match instruction {
                        IrInstruction::Define {
                            result,
                            operation: IrOperation::Call { arguments, .. },
                            ..
                        } => Some((result.to_owned(), arguments.as_slice())),
                        _ => None,
                    })
                    .expect("call");
                assert!(
                    arguments
                        .iter()
                        .all(|argument| plan.slot(*argument) != plan.slot(result))
                );
            },
        );
    }

    /// `Quad` is a copy type of four words, so its results cross through a
    /// destination. `advance` and `advance_set` are the Halo interpreter's
    /// shape, with and without a separate binding: a fresh result is kept,
    /// then replaced on one path by a call that reads it for the last time.
    const COPY_INPUTS: &[u8] = br#"struct Quad {
  a: u64;
  b: u64;
  c: u64;
  d: u64;
}

fn start(seed: u64) -> result: Quad pure {
  let next = seed +wrap 1_u64;
  return Quad(a: seed, b: next, c: seed, d: next);
}

fn charge(value: Quad, amount: u64) -> result: Quad pure {
  let total = value.a +wrap amount;
  return Quad(a: total, b: value.b, c: value.c, d: value.d);
}

fn peek(value: &Quad) -> result: u64 reads(value) {
  return value^.a;
}

fn advance(seed: u64, amount: u64) -> result: Quad pure {
  let entered = start(seed: seed);
  let step = entered;
  if amount != 0_u64 {
    set step = charge(value: entered, amount: amount);
  }
  return step;
}

fn advance_set(seed: u64, amount: u64, direct: Bool) -> result: Quad pure {
  let step = Quad(a: 0_u64, b: 0_u64, c: 0_u64, d: 0_u64);
  if direct {
    set step = start(seed: seed);
    if amount != 0_u64 {
      set step = charge(value: step, amount: amount);
    }
  } else {
    set step = start(seed: amount);
  }
  return step;
}

fn reread(seed: u64, amount: u64) -> result: Quad pure {
  let entered = start(seed: seed);
  let charged = charge(value: entered, amount: amount);
  if charged.a == entered.a {
    return entered;
  }
  return charged;
}

fn relay(value: Quad, amount: u64) -> result: Quad pure {
  return charge(value: value, amount: amount);
}

fn borrowed(seed: u64) -> result: Quad pure {
  let entered = start(seed: seed);
  let seen = peek(value: &entered);
  return charge(value: entered, amount: seen);
}

fn main() -> status: std::process::ExitStatus pure {
  let first = advance(seed: 3_u64, amount: 2_u64);
  let base = first.a;
  let second = reread(seed: base, amount: 1_u64);
  let third = relay(value: second, amount: 1_u64);
  let next = third.a;
  let fourth = borrowed(seed: next);
  let direct = True();
  let fifth = advance_set(seed: 1_u64, amount: 1_u64, direct: direct);
  if fifth.a != 2_u64 {
    return std::process::exit_status(code: 2_u8);
  }
  if fourth.a != 14_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

    fn named<'program>(program: &'program IrProgram, name: &str) -> &'program IrFunction {
        program
            .functions()
            .iter()
            .find(|function| function.name() == name)
            .unwrap_or_else(|| panic!("missing function {name}"))
    }

    /// The result and first argument of each call `caller` makes to `callee`.
    fn calls_to(
        program: &IrProgram,
        caller: &IrFunction,
        callee: &str,
    ) -> Vec<(IrValueId, IrValueId)> {
        let target = program
            .functions()
            .iter()
            .position(|function| function.name() == callee)
            .expect("callee");
        caller
            .blocks()
            .iter()
            .flat_map(|block| block.instructions())
            .filter_map(|instruction| match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::Call {
                            function,
                            arguments,
                        },
                    ..
                } if *function as usize == target => Some((*result, arguments[0])),
                _ => None,
            })
            .collect()
    }

    /// Both spellings lower to the same IR: the replacing call reads the
    /// first call's result as a non-consuming copy. Without that copy's
    /// reuse, the call's result conflicts with its own operand, so the first
    /// result or the replacement keeps a separate slot and a transfer into
    /// the returned place on its path.
    #[test]
    fn a_copied_input_dead_after_its_call_shares_the_result_and_join_backing() {
        with_program(COPY_INPUTS, |program| {
            for name in ["advance", "advance_set"] {
                let function = named(program, name);
                let plan = FunctionStoragePlan::build(program, function).expect("plan");
                let returned: BTreeSet<_> = function
                    .blocks()
                    .iter()
                    .filter_map(|block| match block.terminator() {
                        IrTerminator::Return { value, .. } => Some(plan.slot(*value)),
                        _ => None,
                    })
                    .collect();
                let returned: Vec<_> = returned.into_iter().collect();
                let [Some(returned)] = returned.as_slice() else {
                    panic!("{name} returns one stored slot: {returned:?}");
                };
                let returned = *returned;
                let calls = calls_to(program, function, "charge");
                let [(result, argument)] = calls.as_slice() else {
                    panic!("{name} calls charge once: {calls:?}");
                };
                assert_eq!(plan.slot(*result), Some(returned), "{name}");
                assert_eq!(plan.slot(*argument), Some(returned), "{name}");
                for (start, _) in calls_to(program, function, "start") {
                    assert_eq!(plan.slot(start), Some(returned), "{name}");
                }
            }
        });
    }

    #[test]
    fn a_copied_input_read_after_its_call_keeps_separate_backing() {
        with_program(COPY_INPUTS, |program| {
            let reread = named(program, "reread");
            let plan = FunctionStoragePlan::build(program, reread).expect("plan");
            let calls = calls_to(program, reread, "charge");
            let [(result, argument)] = calls.as_slice() else {
                panic!("reread calls charge once: {calls:?}");
            };
            assert!(plan.slot(*result).is_some());
            assert_ne!(plan.slot(*result), plan.slot(*argument));
        });
    }

    #[test]
    fn a_copied_entry_parameter_stays_readable_in_place() {
        with_program(COPY_INPUTS, |program| {
            let relay = named(program, "relay");
            let plan = FunctionStoragePlan::build(program, relay).expect("plan");
            let parameter = relay.parameters()[0].0;
            let calls = calls_to(program, relay, "charge");
            let [(result, argument)] = calls.as_slice() else {
                panic!("relay calls charge once: {calls:?}");
            };
            assert_eq!(*argument, parameter);
            assert!(plan.slot(*result).is_some());
            assert_ne!(plan.slot(*result), plan.slot(parameter));
            assert!(plan.holds_only(parameter));
        });
    }

    #[test]
    fn a_copied_load_snapshot_keeps_its_own_backing() {
        with_program(COPY_INPUTS, |program| {
            let borrowed = named(program, "borrowed");
            let plan = FunctionStoragePlan::build(program, borrowed).expect("plan");
            let calls = calls_to(program, borrowed, "charge");
            let [(result, argument)] = calls.as_slice() else {
                panic!("borrowed calls charge once: {calls:?}");
            };
            let loaded = borrowed
                .blocks()
                .iter()
                .flat_map(|block| block.instructions())
                .any(|instruction| match instruction {
                    IrInstruction::Define {
                        result,
                        operation: IrOperation::Load { .. },
                        ..
                    } => result == argument,
                    _ => false,
                });
            assert!(loaded, "the borrowed binding's read is a Load snapshot");
            assert!(plan.slot(*result).is_some());
            assert_ne!(plan.slot(*result), plan.slot(*argument));
        });
    }

    #[test]
    fn a_multi_result_retains_its_complete_parent_allocation() {
        with_program(
            br#"nocopy struct Row {
  left: u64;
  right: u64;
}

fn split(value: Row) -> (updated: Row, observed: u64) pure {
  let observed = value.left;
  return move value, observed;
}

fn relay(value: Row) -> result: Row pure {
  let (updated, observed) = split(value: move value);
  return move updated;
}

fn main() -> status: std::process::ExitStatus pure {
  let row = Row(left: 3_u64, right: 5_u64);
  let kept = relay(value: move row);
  if kept.left != 3_u64 {
    return std::process::exit_status(code: 1_u8);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let relay = program
                    .functions()
                    .iter()
                    .find(|function| function.name() == "relay")
                    .expect("relay");
                let plan = FunctionStoragePlan::build(program, relay).expect("plan");
                let (result, argument) = relay
                    .blocks()
                    .iter()
                    .flat_map(|block| block.instructions())
                    .find_map(|instruction| match instruction {
                        IrInstruction::Define {
                            result,
                            operation: IrOperation::Call { arguments, .. },
                            ..
                        } => Some((result.to_owned(), arguments[0])),
                        _ => None,
                    })
                    .expect("call");
                assert_ne!(plan.slot(result), plan.slot(argument));
                let parent = plan.slot(result).expect("complete result");
                let input = plan.slot(argument).expect("owned input");
                let field = plan.field_destination(input).expect("consumed input field");
                assert_eq!(field.parent_slot, parent);
                assert_eq!(field.field, 0);
                assert_eq!(plan.allocation_root(input), parent);
                assert_eq!(plan.field_destination(parent), None);
                assert_ne!(plan.slots[parent], plan.slots[input]);
            },
        );
    }

    #[test]
    fn checked_dense_ir_coalesces_without_changing_ownership() {
        with_program(
            br#"fn main() -> status: std::process::ExitStatus pure {
  let built = slots_new::<u64, 8>();
  for @fill (
    at in 0_u64..8_u64,
    invariant grown: built.len >= at,
    invariant spare: built.cap + at >= built.len + 8_u64
  ) {
    place_back(window: &built, value: 1_u64);
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
            |program| {
                let function = &program
                    .functions()
                    .iter()
                    .find(|function| function.name() == "main")
                    .expect("fixture main");
                let plan = FunctionStoragePlan::build(program, function).expect("plan");
                // The construction row and the boundary row are ordinary
                // [PRE-1] calls (compiler/prelude-records), so what this
                // fixture shows is that the window the construction returns
                // and the window each `place_back` addresses are one frame
                // slot: the construction's result, every value of window type,
                // and every address taken of one all share that backing.
                let slots: BTreeSet<_> = function
                    .value_types()
                    .iter()
                    .enumerate()
                    .filter(|(_, ty)| {
                        matches!(
                            ty,
                            IrType::Window { .. }
                                | IrType::Address(crate::IrAddressed::Window { .. })
                        )
                    })
                    .filter_map(|(index, _)| plan.values.get(index).copied().flatten())
                    .collect();
                assert_eq!(slots.len(), 1, "construction and append use one backing");
                // PRE-2's ExitStatus is an ordinary opaque nominal, so its
                // direct-call result owns backing independently of the run.
                let IrType::Nominal(result) = function.result() else {
                    panic!("the source entry returns an ordinary nominal");
                };
                assert!(matches!(
                    program.nominal(result).expect("result nominal").kind(),
                    IrNominalKind::Opaque
                ));
                assert_eq!(
                    plan.slots()
                        .iter()
                        .filter(|ty| **ty == function.result())
                        .count(),
                    1,
                    "the opaque result uses exactly one separate slot"
                );
                assert_ne!(
                    plan.slots()[*slots.first().expect("run slot")],
                    function.result()
                );
                assert_eq!(plan.slots().len(), 2);
            },
        );
    }
}
