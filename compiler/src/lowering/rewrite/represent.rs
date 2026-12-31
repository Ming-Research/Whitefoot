//! Representing: from the expanded phase to the run phase.
//!
//! Every root gets the storage chosen for it from the attached phase
//! ([`super::storage`]) and every type its target form, in one step,
//! because an address type names only a target type. A root held as a value
//! is its contents: a write of the whole root makes the written value its
//! content, and a read of it is the content that reaches the read, so both
//! leave no instruction. Storage the function does not own, such as what an
//! incoming reference names, has no content as a value; its content
//! parameters and their arguments are removed. The function then takes its
//! run-phase signature, calls and block parameters: one parameter for each
//! checked parameter, each call to its physical callee, and each join's
//! parameters in the order of their bindings. A context start runs a
//! wrapper synthesized over a call of its callee.

use std::borrow::Cow;
use std::collections::HashMap;

mod atomic;
mod indexed;
mod map_values;
mod order;
pub(super) mod sources;

use self::atomic::Table;
use self::indexed::{Block, BlockCall, Family};
pub(crate) use self::indexed::{Built, ChunkBlock, ChunkFamily, FamilyCaptures};
use self::order::{processing_order, rejoined, reverse_postorder, successors};
use self::sources::{Deferred, Output};
use super::super::builder::{
    LoweringContext, ParameterFacts, await_site, context_wrapper, guard_function, join_description,
    lower_borrow_mode_type, lower_measure, lower_parameter_type, lower_source_mode,
};
use super::super::lower_type;
use super::RewriteFailure;
use super::expand::{Callback, HeldEntries, Layout, OutlinedFamily};
use super::storage::{Storage, Storages};
use crate::semantic::{
    CheckedFunction, CheckedMode, CheckedPlaceMap, CheckedPlaceRoot, CheckedProjectedDrop,
    MeasureCell, MeasuredKind,
};
use crate::{
    IrAddressed, IrAnalysisInstruction, IrAnalysisTables, IrBlockId, IrConstant, IrDrop,
    IrDropSubject, IrFunction, IrInstruction, IrNodeId, IrNominalKind, IrOperation, IrOwnAccess,
    IrParameterOf, IrPhase, IrPlace, IrPlaceStep, IrProbeNeedle, IrRegionId, IrRegionKind,
    IrRootId, IrRootKey, IrSourceCall, IrSourceSignature, IrStep, IrTerminator, IrType, IrValueId,
    IrWindowShape, NodePath,
};

const U8: IrType = IrType::Integer {
    width: 8,
    signed: false,
};
const U64: IrType = IrType::Integer {
    width: 64,
    signed: false,
};

/// Where storage the function does not own as values begins.
#[derive(Clone, Copy, Debug)]
enum MemoryBase {
    /// The address a reference parameter came in with, and its referent.
    Incoming(IrValueId, IrAddressed),
    /// A constant's storage, whose address each access defines anew.
    Constant(crate::IrConstantId, IrAddressed),
}

/// Puts the pending releases of an atomic statement's block in one list.
fn flush(out: &mut Output, drops: &mut Vec<IrDrop>) {
    if !drops.is_empty() {
        out.push(IrInstruction::Drops(std::mem::take(drops)));
    }
}

/// The content of each root at one point, by root id.
type State = Vec<Option<IrValueId>>;

/// The range a place reaches through, the steps below it, and the offsets
/// taken off the output to be put where each is projected, when forming the
/// range took them.
type RangeThrough<'p> = (IrValueId, &'p [IrStep], Option<Deferred>);

/// How a function passes one capture to a chunk it splits a loop into.
#[derive(Clone, Copy, Debug)]
pub(crate) enum CaptureSource {
    /// The content, or the slot of a root kept in one, passed as it is.
    Direct(IrValueId),
    /// A `Box` owner's slot: the owner is passed, and the chunk keeps it in
    /// a slot of its own.
    BoxSlot {
        address: IrValueId,
        referent: IrAddressed,
    },
    /// A `Box` of a runtime array's slot: the element base is passed, and the
    /// chunk rebuilds the owner from it.
    Payload {
        address: IrValueId,
        nominal: crate::IrNominalId,
        referent: IrAddressed,
    },
    /// What an indexed family gives each leaf [PAR-2]: its run's range, the
    /// flag that says the range is a private one, or the run's length. The
    /// value is the one the split's built instructions at `built` define
    /// where the split stands; it has no root of the chunk's.
    Built(usize),
}

impl CaptureSource {
    /// Replaces the value the capture is taken from.
    fn remap(&mut self, map: impl Fn(IrValueId) -> IrValueId) {
        match self {
            Self::Direct(value) => *value = map(*value),
            Self::BoxSlot { address, .. } | Self::Payload { address, .. } => {
                *address = map(*address)
            }
            // The instructions that define it are remapped where they are kept.
            Self::Built(_) => {}
        }
    }
}

/// One capture of a split: its root, how it is passed, the type passed, and
/// whether it is a reference parameter only read.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Capture {
    pub(crate) root: IrRootId,
    pub(crate) source: CaptureSource,
    pub(crate) ty: IrType,
    pub(crate) readonly: bool,
}

/// What a chunk takes: its seed's and result's type and its captures; or,
/// with no seed, what a wake callback takes.
#[derive(Clone, Debug)]
pub(crate) struct ChunkSignature {
    pub(crate) result: IrType,
    pub(crate) captures: Vec<Capture>,
    /// Whether each capture comes in as the value it holds, wherever the
    /// function it is outlined from keeps it: a wake callback's do.
    pub(crate) by_value: bool,
    /// The indexed families whose cells the chunk reaches through the
    /// private range and flag its captures give.
    pub(crate) families: Vec<ChunkFamily>,
}

/// A range split the representing step met: where its placeholder stood,
/// and what the completing step needs to put the split there.
#[derive(Clone, Debug)]
pub(crate) struct PendingSplit {
    pub(crate) node: IrNodeId,
    pub(crate) block: usize,
    pub(crate) at: usize,
    pub(crate) chunk: u32,
    pub(crate) result: IrValueId,
    pub(crate) lower: IrValueId,
    pub(crate) upper: IrValueId,
    /// The accumulator's content where the loop is entered.
    pub(crate) seed: Option<IrValueId>,
    pub(crate) signature: ChunkSignature,
    /// How many source calls the function made before the loop.
    pub(crate) calls: usize,
    /// The instructions that define each built capture's value where the
    /// split stands, and the value.
    pub(crate) built: Vec<Built>,
    /// The captures of each indexed family, in the placeholder's order.
    pub(crate) families: Vec<FamilyCaptures>,
}

/// Represents `function`, the physical function `index` of `checked`, whose
/// symbol is `symbol` and whose roots keep their contents as `storages`
/// says; or, with `chunk`, a chunk outlined from it. Gives the range splits
/// whose placeholders it met,
/// and the other helpers its statements need (guard functions, context
/// wrappers, wake callbacks), which the completing step files among the
/// splits' helpers in statement order.
#[allow(clippy::too_many_arguments)]
pub(crate) fn represent<'c>(
    function: &mut IrFunction,
    layout: &mut Layout,
    checked: &CheckedFunction,
    storages: &Storages,
    context: &LoweringContext<'c>,
    index: usize,
    symbol: &'c str,
    chunk: Option<&ChunkSignature>,
) -> Result<(Vec<PendingSplit>, Vec<PendingHelper>), RewriteFailure> {
    super::expect_phase(function, IrPhase::Expanded)?;
    let mut storage = storages.by_root();
    if storage.len() != function.analysis.roots.len() {
        return Err(RewriteFailure::malformed());
    }
    // Each addressed root's slot address, which its declaration defines.
    let mut addresses = HashMap::new();
    for (index, (root, storage)) in function.analysis.roots.iter().zip(&storage).enumerate() {
        if *storage == Storage::Address {
            let ty = lowered(IrType::Checked(root.ty), &function.analysis.types, context)?;
            let referent = IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?;
            let address =
                IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
            function.values.push(IrType::Address(referent));
            addresses.insert(
                IrRootId::from_index(index).ok_or(RewriteFailure::malformed())?,
                address,
            );
        }
    }

    // The signature: one parameter for each checked parameter, which is the
    // entry content of the root its binding's value is; or a chunk's seed,
    // endpoints and captures.
    let mut parameters = Vec::with_capacity(checked.parameters.len());
    let mut entry_values = HashMap::new();
    let mut captured = HashMap::new();
    let mut families = Vec::new();
    if let Some(chunk) = chunk {
        let given = std::mem::take(&mut function.parameters);
        for ((value, _), ty) in given.iter().zip([chunk.result, U64, U64]) {
            parameters.push((*value, ty));
        }
        let first = parameters.len();
        for capture in &chunk.captures {
            let value =
                IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
            function.values.push(capture.ty);
            parameters.push((value, capture.ty));
            if capture.readonly {
                function.readonly_reference_parameters.push(value);
            }
            // What an indexed family gives stands for no root.
            if matches!(capture.source, CaptureSource::Built(_)) {
                continue;
            }
            captured.insert(capture.root, (value, capture.source));
            if chunk.by_value {
                *storage
                    .get_mut(capture.root.index())
                    .ok_or(RewriteFailure::malformed())? = Storage::Value;
                addresses.remove(&capture.root);
            }
        }
        let parameter = |at: usize| {
            parameters
                .get(first + at)
                .map(|(value, _)| *value)
                .ok_or(RewriteFailure::malformed())
        };
        // The families a leaf's block copy holds are entered with it.
        for family in chunk
            .families
            .iter()
            .filter(|family| family.block.is_none())
        {
            families.push(Family {
                resolved: family.resolved.clone(),
                fields: family.fields.clone(),
                slice: parameter(family.range)?,
                private: parameter(family.private)?,
                projection: family.projection.clone(),
                private_type: family.private_type,
                mark: family.mark,
            });
        }
    }
    for parameter in checked.parameters.iter().filter(|_| chunk.is_none()) {
        let ty = lower_parameter_type(context.erasure, parameter, context.nominals)
            .map_err(RewriteFailure::Lowering)?;
        let value =
            IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
        function.values.push(ty);
        parameters.push((value, ty));
        let facts = ParameterFacts::of(checked, parameter);
        for (holds, list) in [
            (facts.readonly, &mut function.readonly_reference_parameters),
            (
                facts.whole_read,
                &mut function.whole_read_reference_parameters,
            ),
            (
                facts.whole_write,
                &mut function.whole_write_reference_parameters,
            ),
            (
                facts.box_keeping,
                &mut function.box_keeping_reference_parameters,
            ),
            (facts.unnamed, &mut function.unnamed_reference_parameters),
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
    // In a function that transfers to itself, the body starts at the tail
    // entry, whose parameters stand for the function's.
    let mut tail_parameters = Vec::new();
    if layout.tail_entry.is_some() {
        let mut renamed = HashMap::new();
        for (value, ty) in &parameters {
            let parameter =
                IrValueId::from_index(function.values.len()).ok_or(RewriteFailure::malformed())?;
            function.values.push(*ty);
            tail_parameters.push((parameter, *ty));
            renamed.insert(*value, parameter);
        }
        for value in entry_values.values_mut() {
            *value = *renamed.get(value).ok_or(RewriteFailure::malformed())?;
        }
    }

    let rejoined = rejoined(&function.blocks, &layout.added);
    let held = held_values(function);
    let arguments = argument_values(function);
    let records = map_values::first_free_record(function);
    let callbacks = std::mem::take(&mut layout.callbacks)
        .into_iter()
        .map(Some)
        .collect();
    let mut representation = Representation {
        function,
        context,
        checked,
        storages,
        index,
        symbol,
        storage,
        entry_values,
        substitute: HashMap::new(),
        source_calls: Vec::new(),
        awaited: HashMap::new(),
        addresses,
        objects: HashMap::new(),
        tables: HashMap::new(),
        captured,
        splits: Vec::new(),
        rejoined,
        statement_start: 0,
        scrutinees: HashMap::new(),
        scrutinee_addresses: HashMap::new(),
        held,
        arguments,
        own: map_values::UNKNOWN_ACCESS,
        passing: std::collections::HashSet::new(),
        cleared: HashMap::new(),
        records,
        destructured: HashMap::new(),
        tail_entry: layout.tail_entry,
        tail_parameters,
        tail_calls: HashMap::new(),
        tail_jumps: HashMap::new(),
        callbacks,
        helpers: Vec::new(),
        states: HashMap::new(),
        held_entries: std::mem::take(&mut layout.held_entries),
        entry_keys: std::mem::take(&mut layout.entry_keys),
        read_borrows: std::mem::take(&mut layout.read_borrows),
        places: chunk
            .is_some_and(|chunk| !chunk.families.is_empty())
            .then(|| CheckedPlaceMap::for_function(checked)),
        families,
        blocks: Vec::new(),
        block_calls: Vec::new(),
        outlined_families: layout
            .chunks
            .iter()
            .map(|chunk| chunk.indexed.clone())
            .collect(),
        exits: std::mem::take(&mut layout.exits),
        carried: HashMap::new(),
    };
    let entered = match chunk {
        Some(chunk) => {
            let given = parameters
                .iter()
                .skip(3)
                .map(|(value, _)| *value)
                .collect::<Vec<_>>();
            representation.enter_blocks(chunk, &given)?
        }
        None => Vec::new(),
    };
    representation.awaited_types()?;
    let mut entry_states = representation.entry_states()?;
    // Each block after the blocks that enter it other than by a back edge,
    // so that a join's reference parameters take the types of the paths
    // its edges carry before the block reads them.
    for block in processing_order(&representation.function.blocks) {
        representation.type_holder_parameters(Some(block))?;
        let state = entry_states[block].take().unwrap_or_default();
        representation.block(block, state)?;
    }
    // Each exit's edge comes after the block its releases are in.
    if !representation.carried.is_empty() {
        return Err(RewriteFailure::malformed());
    }
    // [PAR-2] the leaf's block copies, after the captures are rebuilt.
    if let Some(chunk) = chunk.filter(|_| !entered.is_empty()) {
        let rebuilt = chunk
            .captures
            .iter()
            .map(|capture| match capture.source {
                CaptureSource::BoxSlot { .. } => 1,
                CaptureSource::Payload { .. } => 2,
                CaptureSource::Direct(_) | CaptureSource::Built(_) => 0,
            })
            .sum::<usize>();
        let entry = representation
            .function
            .blocks
            .first_mut()
            .ok_or(RewriteFailure::malformed())?;
        // Expansion gives every entry instruction the outlined loop's node.
        let node = entry
            .origins
            .first()
            .ok_or(RewriteFailure::malformed())?
            .node;
        sources::insert(entry, rebuilt, node, entered)?;
    }
    in_statement_order(&mut representation.helpers);
    representation.remove_memory_parameters()?;
    representation.order_parameters()?;
    representation.tail_arguments(&parameters)?;
    representation.type_holder_parameters(None)?;
    let Representation {
        function,
        substitute,
        source_calls,
        mut splits,
        helpers,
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
    for split in &mut splits {
        split.lower = resolve(split.lower);
        split.upper = resolve(split.upper);
        split.seed = split.seed.map(resolve);
        // In a chunk, the slot of a root it was given the address of is that
        // address, however the split passes the root on.
        for capture in &mut split.signature.captures {
            capture.source.remap(resolve);
        }
        for (instructions, value) in &mut split.built {
            for instruction in instructions {
                instruction.remap_operands(resolve);
            }
            *value = resolve(*value);
        }
    }
    for counted in &mut layout.counted {
        counted.lower = resolve(counted.lower);
        counted.upper = resolve(counted.upper);
    }
    let mut helpers = helpers;
    for helper in &mut helpers {
        helper.result = resolve(helper.result);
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
    function.analysis = IrAnalysisTables {
        nodes: std::mem::take(&mut function.analysis.nodes),
        ..IrAnalysisTables::default()
    };
    function.phase = IrPhase::Run;
    if let Some(chunk) = chunk {
        // Named once the completing step gives it its ordinal.
        function.result = chunk.result;
        function.name = String::new();
        function.waits = false;
        function.source_signature = None;
        return Ok((splits, helpers));
    }
    function.result = *context
        .function_results
        .get(index)
        .ok_or(RewriteFailure::malformed())?;
    function.name = symbol.to_owned();
    function.waits = checked.waiting.waits;
    function.source_signature = Some(IrSourceSignature {
        parameters: checked
            .parameters
            .iter()
            .map(|parameter| lower_source_mode(parameter.mode))
            .collect(),
        result: lower_source_mode(checked.result_mode),
    });
    Ok((splits, helpers))
}

/// The run-phase form of an analysis-phase type.
fn lowered(
    ty: IrType,
    types: &[crate::semantic::CheckedType],
    context: &LoweringContext<'_>,
) -> Result<IrType, RewriteFailure> {
    match ty {
        IrType::Checked(checked) => {
            let checked = types
                .get(checked.index())
                .ok_or(RewriteFailure::malformed())?;
            lower_type(context.erasure, *checked).map_err(RewriteFailure::Lowering)
        }
        other => Ok(other),
    }
}

struct Representation<'f, 'c> {
    function: &'f mut IrFunction,
    context: &'f LoweringContext<'c>,
    checked: &'f CheckedFunction,
    /// The storage of each root of the function the body is outlined from,
    /// which a wake callback outlined from it keeps too.
    storages: &'f Storages,
    /// The physical function's index, and its symbol.
    index: usize,
    symbol: &'c str,
    storage: Vec<Storage>,
    /// The value each entry content stands for: a parameter.
    entry_values: HashMap<IrRootKey, IrValueId>,
    /// The value each removed value stands for.
    substitute: HashMap<IrValueId, IrValueId>,
    source_calls: Vec<IrSourceCall>,
    /// The type of each bound context start's awaited result.
    awaited: HashMap<IrValueId, IrType>,
    /// The slot address of each addressed root.
    addresses: HashMap<IrRootId, IrValueId>,
    /// The object and nominal each atomic target's hold loaded.
    objects: HashMap<IrRootId, (IrValueId, crate::IrNominalId)>,
    /// The address of each atomic target's state and what it holds.
    states: HashMap<IrRootId, (IrValueId, IrAddressed)>,
    /// Each map's table that a statement locks and how it takes it.
    tables: HashMap<crate::IrAtomicUnit, Table>,
    /// In a chunk, the parameter each captured root comes in by, and how.
    captured: HashMap<IrRootId, (IrValueId, CaptureSource)>,
    splits: Vec<PendingSplit>,
    /// Whether each block is past a join or a loop header ([`rejoined`]).
    rejoined: Vec<bool>,
    /// Where the current statement's instructions begin in the block being
    /// rewritten.
    statement_start: usize,
    /// Each match whose arms borrow payloads, by its region: the place its
    /// scrutinee was read from and that place's address.
    scrutinees: HashMap<IrRegionId, (IrPlace, IrValueId)>,
    /// The address each such scrutinee was loaded from, by the value read.
    scrutinee_addresses: HashMap<IrValueId, IrValueId>,
    /// The values a holder is bound to: among a match's payloads, those
    /// whose binder borrows the payload rather than owning it.
    held: std::collections::HashSet<IrValueId>,
    /// The values the function's calls take as arguments.
    arguments: std::collections::HashSet<IrValueId>,
    /// What an exclusive write of a map's entry by the instruction being
    /// rewritten tells the runtime.
    own: IrOwnAccess,
    /// The statements that passed an entry's address to a call they make.
    passing: std::collections::HashSet<IrRegionId>,
    /// Each atomic statement's list of the maps it clears.
    cleared: HashMap<IrRegionId, crate::IrRecord>,
    /// The first record number the function's statements leave free.
    records: u32,
    /// Each field a destructuring `let` binds, by its value: the struct it
    /// is projected from where its binding is written, its ordinal and the
    /// node of the destructuring.
    destructured: HashMap<IrValueId, (IrValueId, u32, IrNodeId)>,
    /// The tail entry of a function that transfers to itself, and its
    /// parameters, which stand for the function's in its body.
    tail_entry: Option<IrBlockId>,
    tail_parameters: Vec<(IrValueId, IrType)>,
    /// The arguments of each self transfer, by the result its call gave.
    tail_calls: HashMap<IrValueId, Vec<IrValueId>>,
    /// The arguments of each jump back to the tail entry, by its block.
    tail_jumps: HashMap<usize, Vec<IrValueId>>,
    /// Each helper guard's wake callback until its watch files it.
    callbacks: Vec<Option<Callback>>,
    /// Each helper met, until the completing step files it.
    helpers: Vec<PendingHelper>,
    /// Each borrow of the entries a key set names in a held map, by the key
    /// set's value.
    held_entries: HashMap<IrValueId, HeldEntries>,
    /// Each subscript that names an entry its statement holds alone, by its
    /// offset, with the map's lock.
    entry_keys: HashMap<IrValueId, crate::IrAtomicUnit>,
    /// The borrows of entries of maps their statements only read.
    read_borrows: std::collections::HashSet<IrValueId>,
    /// The indexed families a chunk reaches through its captures.
    families: Vec<Family>,
    /// The function's place map, where it has families, which resolves
    /// their cells' runs [OWN-7].
    places: Option<CheckedPlaceMap>,
    /// The leaf's copies of the blocks a chunk's families lie in.
    blocks: Vec<Block>,
    /// The call arguments that pass storage a leaf's block holds or owns.
    block_calls: Vec<BlockCall>,
    /// The indexed families of each chunk outlined from the function, by
    /// the chunk numbers its placeholders name.
    outlined_families: Vec<Vec<OutlinedFamily>>,
    /// [`Layout::exits`], and the releases each of those edges is given.
    exits: HashMap<IrBlockId, IrBlockId>,
    carried: HashMap<IrBlockId, Vec<IrDrop>>,
}

/// A helper a statement needs, not synthesized yet: the node it is met at,
/// which orders it among the other helpers, the result of the instruction
/// that names it, and what it is. The completing step files every helper of
/// a function in statement order, the order their ordinals and names are
/// reserved in.
pub(crate) struct PendingHelper {
    pub(crate) site: NodePath,
    result: IrValueId,
    kind: HelperKind,
}

enum HelperKind {
    /// A guarded call's guard function: the function it calls, the types of
    /// the condition and the arguments, and the condition's tag that calls.
    Guard {
        callee: u32,
        types: Vec<IrType>,
        tag: u32,
    },
    /// A context start's wrapper over a call of `callee` with arguments of
    /// `types`; an unbound start's wrapper releases the result by `drops`.
    Wrapper {
        callee: u32,
        types: Vec<IrType>,
        drops: Option<Vec<CheckedProjectedDrop>>,
    },
    /// A helper guard's wake callback, represented, with the helpers its
    /// own body needs.
    Callback {
        function: Box<IrFunction>,
        helpers: Vec<PendingHelper>,
    },
}

/// The function ordinal an instruction names until the completing step files
/// the helper it names.
const UNFILED: u32 = u32::MAX;

/// Puts `helpers` in statement order; of two at one node, the one met first
/// stays first.
pub(crate) fn in_statement_order(helpers: &mut [PendingHelper]) {
    helpers.sort_by(|left, right| left.site.cmp(&right.site));
}

impl PendingHelper {
    /// Synthesizes the helper of `function`, whose symbol is `symbol`, filed
    /// among the function's helpers, and has the instruction that names it
    /// name its ordinal.
    pub(crate) fn file<'c>(
        self,
        function: &mut IrFunction,
        context: &LoweringContext<'c>,
        symbol: &'c str,
    ) -> Result<(), RewriteFailure> {
        let ordinal = match self.kind {
            HelperKind::Guard { callee, types, tag } => {
                guard_function(*context, symbol, callee, &types, tag)
                    .map_err(RewriteFailure::Lowering)?
            }
            HelperKind::Wrapper {
                callee,
                types,
                drops,
            } => context_wrapper(*context, symbol, callee, &types, drops.as_deref())
                .map_err(RewriteFailure::Lowering)?,
            HelperKind::Callback {
                function: mut callback,
                mut helpers,
            } => {
                in_statement_order(&mut helpers);
                for helper in helpers {
                    helper.file(&mut callback, context, symbol)?;
                }
                super::validated(&callback)?;
                let mut synthesis = context.synthesis.borrow_mut();
                let (ordinal, name) = synthesis
                    .reserve(symbol)
                    .map_err(RewriteFailure::Lowering)?;
                callback.name = format!("_wake_guard_{name}");
                synthesis
                    .file(ordinal, *callback)
                    .map_err(RewriteFailure::Lowering)?;
                ordinal
            }
        };
        let operation = function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find_map(|instruction| match instruction {
                IrInstruction::Define {
                    result, operation, ..
                } if *result == self.result => Some(operation),
                _ => None,
            })
            .ok_or(RewriteFailure::malformed())?;
        match operation {
            IrOperation::Call { function, .. }
            | IrOperation::ContextStart { function, .. }
            | IrOperation::ContextStartBound { function, .. } => *function = ordinal,
            IrOperation::SharedWatch {
                test: Some(test), ..
            }
            | IrOperation::WatchObject {
                test: Some(test), ..
            } => {
                test.callback = Some(ordinal);
            }
            _ => return Err(RewriteFailure::malformed()),
        }
        Ok(())
    }
}

/// The values `function` binds to holders: the content each holder root
/// is rebound to.
fn held_values(function: &IrFunction) -> std::collections::HashSet<IrValueId> {
    let holder = |root: IrRootId| {
        function
            .analysis
            .roots
            .get(root.index())
            .is_some_and(|root| matches!(root.key, IrRootKey::Holder(_)))
    };
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Rebind { root, value, .. })
                if holder(*root) =>
            {
                Some(*value)
            }
            _ => None,
        })
        .collect()
}

/// The values `function`'s calls take as arguments.
fn argument_values(function: &IrFunction) -> std::collections::HashSet<IrValueId> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(
                IrAnalysisInstruction::Call { call, .. }
                | IrAnalysisInstruction::ContextStart { call, .. }
                | IrAnalysisInstruction::GuardedCall { call, .. },
            ) => Some(&call.arguments),
            _ => None,
        })
        .flatten()
        .map(|argument| argument.value)
        .collect()
}

impl Representation<'_, '_> {
    fn node(&self, node: IrNodeId) -> Result<&NodePath, RewriteFailure> {
        self.function
            .analysis
            .nodes
            .get(node.index())
            .ok_or(RewriteFailure::malformed())
    }

    /// The physical function the call occurrence `site` selects.
    fn callee(&self, site: IrNodeId) -> Result<u32, RewriteFailure> {
        let site = self.node(site)?;
        self.context
            .physical_calls
            .iter()
            .find_map(|(path, target)| (path == site).then_some(*target))
            .ok_or(RewriteFailure::malformed())
    }

    /// The declared result of physical function `callee`.
    fn result_of(&self, callee: u32) -> Result<IrType, RewriteFailure> {
        self.context
            .function_results
            .get(callee as usize)
            .copied()
            .ok_or(RewriteFailure::malformed())
    }

    /// `arguments` of a call of physical function `callee`, with a reference
    /// that names no storage for each parameter `callee`'s declared effects
    /// do not name: nothing is read to form an argument the callee never
    /// reads or writes through [EFF-2].
    fn used_arguments(
        &mut self,
        out: &mut Output,
        callee: u32,
        arguments: Vec<IrValueId>,
    ) -> Result<Vec<IrValueId>, RewriteFailure> {
        let unnamed = self
            .context
            .unnamed_parameters
            .get(callee as usize)
            .filter(|unnamed| unnamed.len() == arguments.len())
            .ok_or(RewriteFailure::malformed())?;
        arguments
            .into_iter()
            .zip(unnamed)
            .map(|(argument, unnamed)| {
                if !unnamed {
                    return Ok(argument);
                }
                let ty = self.value_type(argument)?;
                self.define(out, ty, IrOperation::UnusedReference)
            })
            .collect()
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
            .ok_or(RewriteFailure::malformed())
    }

    /// The contents reaching each block's entry, by reverse postorder: a
    /// block parameter for each root it carries, and for every other root
    /// the content every incoming edge carries alike, so any edge already
    /// walked gives it.
    fn entry_states(&self) -> Result<Vec<Option<State>>, RewriteFailure> {
        let blocks = &self.function.blocks;
        let count = blocks.len();
        let order = reverse_postorder(blocks);
        let mut predecessors = vec![Vec::new(); count];
        for (block, body) in blocks.iter().enumerate() {
            for successor in successors(&body.terminator) {
                predecessors
                    .get_mut(successor.index())
                    .ok_or(RewriteFailure::malformed())?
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
                    *state
                        .get_mut(root.index())
                        .ok_or(RewriteFailure::malformed())? = Some(*value);
                }
            }
            entries[block] = Some(state.clone());
            for instruction in &body.instructions {
                if let IrInstruction::Analysis(analysis) = instruction {
                    for write in analysis.new_contents() {
                        *state
                            .get_mut(write.root.index())
                            .ok_or(RewriteFailure::malformed())? = Some(write.content);
                    }
                }
            }
            exits[block] = Some(state);
        }
        Ok(entries)
    }

    /// The root and the steps below it a place names.
    fn place(&self, place: crate::IrPlaceId) -> Result<&crate::IrPlace, RewriteFailure> {
        self.function
            .analysis
            .places
            .get(place.index())
            .ok_or(RewriteFailure::malformed())
    }

    /// The run-phase type of `value`, as far as it is known here.
    fn value_type(&self, value: IrValueId) -> Result<IrType, RewriteFailure> {
        let value = self.resolve(value);
        let ty = *self
            .function
            .values
            .get(value.index())
            .ok_or(RewriteFailure::malformed())?;
        lowered(ty, &self.function.analysis.types, self.context)
    }

    fn resolve(&self, mut value: IrValueId) -> IrValueId {
        while let Some(next) = self.substitute.get(&value) {
            value = *next;
        }
        value
    }

    /// A new run-phase value of type `ty`.
    fn fresh(&mut self, ty: IrType) -> Result<IrValueId, RewriteFailure> {
        let value =
            IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
        self.function.values.push(ty);
        Ok(value)
    }

    /// Defines a new value of type `ty` by `operation` in `out`.
    fn define(
        &mut self,
        out: &mut Output,
        ty: IrType,
        operation: IrOperation,
    ) -> Result<IrValueId, RewriteFailure> {
        let result = self.fresh(ty)?;
        out.push(IrInstruction::Define {
            result,
            ty,
            operation,
        });
        Ok(result)
    }

    /// Defines `result`, which the expanded phase gave, as a value of type
    /// `ty`.
    fn define_as(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        ty: IrType,
        operation: IrOperation,
    ) -> Result<(), RewriteFailure> {
        *self
            .function
            .values
            .get_mut(result.index())
            .ok_or(RewriteFailure::malformed())? = ty;
        out.push(IrInstruction::Define {
            result,
            ty,
            operation,
        });
        Ok(())
    }

    /// The address and its referent of an addressed root.
    fn address(&self, root: IrRootId) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let address = *self
            .addresses
            .get(&root)
            .ok_or(RewriteFailure::malformed())?;
        match self.function.values.get(address.index()) {
            Some(IrType::Address(referent)) => Ok((address, *referent)),
            _ => Err(RewriteFailure::malformed()),
        }
    }

    /// The address or entries a holder's content is at `state`, and its
    /// referent.
    fn held_address(
        &self,
        root: IrRootId,
        state: &State,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let content = state
            .get(root.index())
            .copied()
            .flatten()
            .ok_or(RewriteFailure::malformed())?;
        self.reference_base(content)?
            .ok_or(RewriteFailure::unsupported(
                "a holder whose path is not an address",
            ))
    }

    /// The object and nominal of the atomic target held at `root`.
    fn object(&self, root: IrRootId) -> Result<(IrValueId, crate::IrNominalId), RewriteFailure> {
        self.objects
            .get(&root)
            .copied()
            .ok_or(RewriteFailure::malformed())
    }

    /// The release of `place`, a binding's root or a field path below it:
    /// the field path's address projected from the root's slot, or its value
    /// projected from the root's content, in `out` [PROV-6].
    fn drop_of(
        &mut self,
        out: &mut Output,
        place: crate::IrPlaceId,
        state: &State,
    ) -> Result<IrDrop, RewriteFailure> {
        let place = self.place(place)?.clone();
        let fields = Self::field_path(&place)?;
        let root = place.base;
        match self.storage(root)? {
            Storage::Address => {
                let (address, referent) = self.address(root)?;
                let (address, referent) =
                    self.project_steps(out, address, referent, &place.steps, &mut Vec::new())?;
                Ok(IrDrop {
                    subject: IrDropSubject::Place(address),
                    ty: referent.ty(),
                })
            }
            Storage::Value => {
                let mut value = state
                    .get(root.index())
                    .copied()
                    .flatten()
                    .ok_or(RewriteFailure::malformed())?;
                for field in fields {
                    let (ty, projection) = self.field_projection(value, field, false)?;
                    value = self.define(out, ty, projection)?;
                }
                Ok(IrDrop {
                    subject: IrDropSubject::Value(value),
                    ty: self.value_type(value)?,
                })
            }
            Storage::Memory => Err(RewriteFailure::unsupported("a release of storage")),
        }
    }

    /// The release of the part at struct field path `fields` of `root`, a
    /// value no place holds, whose checked type is `ty`: each field projected
    /// in `out` in turn, the outermost first.
    fn value_drop(
        &mut self,
        out: &mut Output,
        root: IrValueId,
        fields: &[u32],
        ty: crate::semantic::CheckedType,
    ) -> Result<IrDrop, RewriteFailure> {
        if matches!(self.value_type(root)?, IrType::Address(_)) {
            return Err(RewriteFailure::unsupported(
                "a release of a value's part through its address",
            ));
        }
        let mut value = root;
        for field in fields {
            let (field_type, projection) = self.field_projection(value, *field, false)?;
            value = self.define(out, field_type, projection)?;
        }
        let ty = lower_type(self.context.erasure, ty).map_err(RewriteFailure::Lowering)?;
        if self.value_type(value)? != ty {
            return Err(RewriteFailure::malformed());
        }
        Ok(IrDrop {
            subject: IrDropSubject::Value(value),
            ty,
        })
    }

    /// [WIN-3, STOR-3] the releases a commit owes the live value
    /// `previous` it displaces: each component of its type that derives a
    /// release, a struct's fields in declaration order and each projected
    /// from `previous` in `out`; they are released after the write.
    fn displaced_drops(
        &mut self,
        out: &mut Output,
        previous: IrValueId,
    ) -> Result<Vec<IrDrop>, RewriteFailure> {
        let (nominals, elements) = (self.context.nominals, self.context.elements);
        let derives = |ty| {
            crate::type_derives_release(nominals, elements, ty).ok_or(RewriteFailure::malformed())
        };
        let mut drops = Vec::new();
        let mut pending = vec![(Vec::<u32>::new(), self.value_type(previous)?)];
        while let Some((path, ty)) = pending.pop() {
            if !derives(ty)? {
                continue;
            }
            if let IrType::Nominal(nominal) = ty
                && let IrNominalKind::Struct { fields } = &nominals
                    .get(nominal.index())
                    .ok_or(RewriteFailure::malformed())?
                    .kind
            {
                // The stack is last in, first out.
                for (index, field) in fields.iter().enumerate().rev() {
                    let mut child = path.clone();
                    child.push(u32::try_from(index).map_err(|_| RewriteFailure::malformed())?);
                    pending.push((child, field.ty));
                }
                continue;
            }
            let mut value = previous;
            for field in &path {
                let (field_type, projection) = self.field_projection(value, *field, false)?;
                value = self.define(out, field_type, projection)?;
            }
            drops.push(IrDrop {
                subject: IrDropSubject::Value(value),
                ty,
            });
        }
        Ok(drops)
    }

    /// The releases a commit to `address`, which holds `referent`, owes the
    /// live value it displaces, loaded in `out` before the write.
    fn displaced_at(
        &mut self,
        out: &mut Output,
        address: IrValueId,
        referent: IrAddressed,
    ) -> Result<Vec<IrDrop>, RewriteFailure> {
        let previous = self.define(out, referent.ty(), IrOperation::Load { address, referent })?;
        self.displaced_drops(out, previous)
    }

    /// The type of field `field` of `value`, a struct held as a value, and
    /// the projection that reads it, consuming the root `value` came from
    /// when `consume_root` says so.
    fn field_projection(
        &self,
        value: IrValueId,
        field: u32,
        consume_root: bool,
    ) -> Result<(IrType, IrOperation), RewriteFailure> {
        let IrType::Nominal(nominal) = self.value_type(value)? else {
            return Err(RewriteFailure::malformed());
        };
        let IrNominalKind::Struct { fields } = &self
            .context
            .nominals
            .get(nominal.index())
            .ok_or(RewriteFailure::malformed())?
            .kind
        else {
            return Err(RewriteFailure::malformed());
        };
        let ty = fields
            .get(field as usize)
            .ok_or(RewriteFailure::malformed())?
            .ty;
        Ok((
            ty,
            IrOperation::ProjectStruct {
                aggregate: value,
                nominal,
                field,
                consume_root,
            },
        ))
    }

    /// The struct fields `place`'s steps name, or why a path of other steps
    /// below a root held as a value is not rewritten.
    fn field_path(place: &IrPlace) -> Result<Vec<u32>, RewriteFailure> {
        place
            .steps
            .iter()
            .map(|step| match step {
                IrStep::Field(field) => Ok(*field),
                _ => Err(RewriteFailure::unsupported(
                    "a path below a root held as a value",
                )),
            })
            .collect()
    }

    /// Defines `result` as the field path `fields` of `root`, each field
    /// projected in turn, the outermost first, consuming the root when
    /// `consume_root` says so.
    fn project_fields(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        root: IrValueId,
        fields: &[u32],
        consume_root: bool,
    ) -> Result<(), RewriteFailure> {
        let Some((last, prefix)) = fields.split_last() else {
            return Err(RewriteFailure::malformed());
        };
        let mut value = root;
        for field in prefix {
            let (ty, projection) = self.field_projection(value, *field, consume_root)?;
            value = self.define(out, ty, projection)?;
        }
        let (ty, projection) = self.field_projection(value, *last, consume_root)?;
        if self.value_type(result)? != ty {
            return Err(RewriteFailure::malformed());
        }
        self.define_as(out, result, ty, projection)
    }

    /// A move of the field path below `place`'s root: the root's content,
    /// loaded from its slot when it is kept in one; each part the move leaves
    /// behind projected from it; the path projected consuming the root; then
    /// the parts left behind released.
    fn take_fields(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        place: &IrPlace,
        residual_drops: &[crate::semantic::CheckedProjectedDrop],
        state: &State,
    ) -> Result<(), RewriteFailure> {
        if place.steps.first() == Some(&IrStep::Referent) {
            return Err(RewriteFailure::unsupported("a move below a reference"));
        }
        let fields = Self::field_path(place)?;
        let root = match self.storage(place.base)? {
            Storage::Value => state
                .get(place.base.index())
                .copied()
                .flatten()
                .ok_or(RewriteFailure::malformed())?,
            Storage::Address => {
                let (address, referent) = self.address(place.base)?;
                self.define(out, referent.ty(), IrOperation::Load { address, referent })?
            }
            Storage::Memory => return Err(RewriteFailure::unsupported("a move of storage")),
        };
        let mut released = Vec::with_capacity(residual_drops.len());
        for drop in residual_drops {
            released.push(self.value_drop(out, root, &drop.fields, drop.ty)?);
        }
        self.project_fields(out, result, root, &fields, true)?;
        if !released.is_empty() {
            out.push(IrInstruction::Drops(released));
        }
        Ok(())
    }

    /// [TYPE-9, WIN-3] a move out of a `Box`'s content or of an enum's
    /// payload: the selected value loaded
    /// from the address its path projects from the binding's storage, then
    /// each cell and part the move leaves released from the address its own
    /// path projects there, a part by its release and a cell freed without
    /// its content.
    fn box_take(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        place: &IrPlace,
        cleanup: &[crate::semantic::CheckedOwnedTakeCleanup],
        state: &State,
    ) -> Result<(), RewriteFailure> {
        let (root, base, steps) = self.place_base(out, place, state)?;
        let mut deferred = Deferred::new();
        let (address, referent) = self.project_steps(out, root, base, &steps, &mut deferred)?;
        self.define_as(
            out,
            result,
            referent.ty(),
            IrOperation::Load { address, referent },
        )?;
        for action in cleanup {
            match action {
                crate::semantic::CheckedOwnedTakeCleanup::Drop { path, ty } => {
                    let steps = Self::cleanup_steps(path)?;
                    let (address, referent) =
                        self.project_steps(out, root, base, &steps, &mut deferred)?;
                    let ty =
                        lower_type(self.context.erasure, *ty).map_err(RewriteFailure::Lowering)?;
                    if referent.ty() != ty {
                        return Err(RewriteFailure::malformed());
                    }
                    out.push(IrInstruction::Drops(vec![IrDrop {
                        subject: IrDropSubject::Place(address),
                        ty,
                    }]));
                }
                crate::semantic::CheckedOwnedTakeCleanup::BoxShell { path, nominal, .. } => {
                    let steps = Self::cleanup_steps(path)?;
                    let (address, referent) =
                        self.project_steps(out, root, base, &steps, &mut deferred)?;
                    let owner =
                        self.define(out, referent.ty(), IrOperation::Load { address, referent })?;
                    let nominal = super::super::erased_nominal(self.context.erasure, *nominal)
                        .map_err(RewriteFailure::Lowering)?;
                    self.define(
                        out,
                        IrType::Unit,
                        IrOperation::CellFree {
                            nominal,
                            value: owner,
                        },
                    )?;
                }
            }
        }
        Ok(())
    }

    /// The steps of a path that the cleanup of a move out of `Box` content or
    /// an enum payload names, which selects fields, payloads and `Box`
    /// contents only.
    fn cleanup_steps(
        path: &[crate::semantic::CheckedPlaceStep],
    ) -> Result<Vec<IrStep>, RewriteFailure> {
        path.iter()
            .map(|step| match step {
                crate::semantic::CheckedPlaceStep::Field(field) => Ok(IrStep::Field(*field)),
                crate::semantic::CheckedPlaceStep::Payload { variant, field, .. } => {
                    Ok(IrStep::Payload {
                        variant: *variant,
                        field: *field,
                    })
                }
                crate::semantic::CheckedPlaceStep::BoxReferent(_) => Ok(IrStep::Deref),
                crate::semantic::CheckedPlaceStep::Measure(_)
                | crate::semantic::CheckedPlaceStep::Subscript(_) => {
                    Err(RewriteFailure::unsupported(
                        "an owned take's cleanup below a measure or a subscript",
                    ))
                }
            })
            .collect()
    }

    /// `aggregate` with the field path `fields` replaced by `replacement`:
    /// each struct the path passes through below `aggregate` projected, the
    /// outermost first, then each rebuilt from the innermost field out; the
    /// outermost value is `into` when given.
    fn replace_fields(
        &mut self,
        out: &mut Output,
        aggregate: IrValueId,
        fields: &[u32],
        replacement: IrValueId,
        into: Option<IrValueId>,
    ) -> Result<IrValueId, RewriteFailure> {
        let Some((field, remaining)) = fields.split_first() else {
            return Err(RewriteFailure::malformed());
        };
        let IrType::Nominal(nominal) = self.value_type(aggregate)? else {
            return Err(RewriteFailure::malformed());
        };
        let (field_type, projection) = self.field_projection(aggregate, *field, false)?;
        let value = if remaining.is_empty() {
            if self.value_type(replacement)? != field_type {
                return Err(RewriteFailure::malformed());
            }
            replacement
        } else {
            let selected = self.define(out, field_type, projection)?;
            self.replace_fields(out, selected, remaining, replacement, None)?
        };
        let operation = IrOperation::InsertStruct {
            aggregate,
            nominal,
            field: *field,
            value,
        };
        let ty = IrType::Nominal(nominal);
        match into {
            Some(result) => {
                self.define_as(out, result, ty, operation)?;
                Ok(result)
            }
            None => self.define(out, ty, operation),
        }
    }

    /// The type of field `field` of variant `variant` of enum `nominal`, and
    /// the projection that reads it from `value`, by which a match arm binds
    /// its payload.
    fn variant_projection(
        &self,
        value: IrValueId,
        nominal: crate::IrNominalId,
        variant: u32,
        field: u32,
    ) -> Result<(IrType, IrOperation), RewriteFailure> {
        let IrNominalKind::Enum { variants } = &self
            .context
            .nominals
            .get(nominal.index())
            .ok_or(RewriteFailure::malformed())?
            .kind
        else {
            return Err(RewriteFailure::malformed());
        };
        let ty = variants
            .get(variant as usize)
            .and_then(|declared| declared.fields.get(field as usize))
            .ok_or(RewriteFailure::malformed())?
            .ty;
        // A match through a reference binds the payload's address.
        if let IrType::Address(referent) = self.value_type(value)? {
            let (projection, next) =
                self.projection(referent, IrStep::Payload { variant, field })?;
            return Ok((
                IrType::Address(next),
                IrOperation::ProjectAddress {
                    address: value,
                    projection,
                },
            ));
        }
        Ok((
            ty,
            IrOperation::ProjectVariant {
                aggregate: value,
                nominal,
                variant,
                field,
            },
        ))
    }

    /// The match region whose scrutinee `result`, read from `place`, is when
    /// one of its arms borrows a payload below that place: a binder that is
    /// not owned, which is bound at the scrutinee's address.
    fn borrowing_match(
        &self,
        block: usize,
        region: IrRegionId,
        result: IrValueId,
        place: crate::IrPlaceId,
    ) -> Result<Option<IrRegionId>, RewriteFailure> {
        let matched = matches!(
            &self.function.blocks[block].terminator,
            IrTerminator::Match {
                scrutinee,
                enum_type: crate::IrEnumType::Source(_),
                ..
            } if *scrutinee == result
        );
        if !matched
            || !matches!(
                self.function.analysis.regions[region.index()].kind,
                IrRegionKind::Branch | IrRegionKind::Initializer(_)
            )
        {
            return Ok(None);
        }
        if self.binds_held_payload(region, result) {
            return Ok(Some(region));
        }
        let read = self.place(place)?;
        for body in &self.function.blocks {
            for (instruction, origin) in body.instructions.iter().zip(&body.origins) {
                let arm = &self.function.analysis.regions[origin.statement.index()];
                if !matches!(arm.kind, IrRegionKind::Arm) || arm.parent != Some(region) {
                    continue;
                }
                if let IrInstruction::Analysis(IrAnalysisInstruction::Borrow { place, .. }) =
                    instruction
                {
                    let borrowed = self.place(*place)?;
                    if borrowed.base == read.base
                        && let Some((IrStep::Payload { .. }, prefix)) = borrowed.steps.split_last()
                        && prefix == read.steps.as_slice()
                    {
                        return Ok(Some(region));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Whether an arm of the match `region` binds a payload of its
    /// scrutinee `value` to a holder: a binder that borrows the payload,
    /// which the analysis form destructures from a scrutinee it has no
    /// place for.
    fn binds_held_payload(&self, region: IrRegionId, value: IrValueId) -> bool {
        self.function.blocks.iter().any(|body| {
            body.instructions.iter().zip(&body.origins).any(|(instruction, origin)| {
                let arm = &self.function.analysis.regions[origin.statement.index()];
                matches!(arm.kind, IrRegionKind::Arm)
                    && arm.parent == Some(region)
                    && matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Destructure { value: matched, fields, .. })
                            if *matched == value && fields.iter().any(|(_, field)| self.held.contains(field))
                    )
            })
        })
    }

    /// The enum and variant of the arm whose first block is `block`: the
    /// target of the match that enters it.
    fn arm_variant(&self, block: IrBlockId) -> Result<(crate::IrNominalId, u32), RewriteFailure> {
        for candidate in &self.function.blocks {
            let IrTerminator::Match {
                enum_type, targets, ..
            } = &candidate.terminator
            else {
                continue;
            };
            let Some(target) = targets.iter().find(|target| target.block == block) else {
                continue;
            };
            let nominal = match *enum_type {
                crate::IrEnumType::Source(nominal) => {
                    super::super::erased_nominal(self.context.erasure, nominal)
                        .map_err(RewriteFailure::Lowering)?
                }
                crate::IrEnumType::Nominal(nominal) => nominal,
                crate::IrEnumType::Bool => return Err(RewriteFailure::malformed()),
            };
            return Ok((nominal, target.tag));
        }
        Err(RewriteFailure::malformed())
    }

    /// Rewrites one block's instructions from the contents at its entry.
    fn block(&mut self, block: usize, mut state: State) -> Result<(), RewriteFailure> {
        let instructions = std::mem::take(&mut self.function.blocks[block].instructions);
        let origins = self.function.blocks[block].origins.clone();
        let mut rewritten = Output::with_capacity(instructions.len());
        // The releases the block's edge performs, and those an atomic
        // statement's block performs at its end, which form one list.
        let mut edge_drops = Vec::new();
        let mut block_drops: Vec<IrDrop> = Vec::new();
        self.statement_start = 0;
        let mut statement = None;
        // Where the evaluation of each value stands, for a call argument a
        // leaf's block copy is put around.
        let mut spans: HashMap<IrValueId, (usize, usize)> = HashMap::new();
        let mut evaluated: Option<(Vec<IrValueId>, usize)> = None;
        for (position, instruction) in instructions.into_iter().enumerate() {
            if let Some((results, from)) = evaluated.take() {
                for result in results {
                    spans.insert(result, (from, rewritten.instructions.len()));
                }
            }
            let origin = origins.get(position).ok_or(RewriteFailure::malformed())?;
            if Some(origin.statement) != statement {
                statement = Some(origin.statement);
                self.statement_start = rewritten.instructions.len();
            }
            // Finish the preceding releases while their node is current.
            if !matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Release { .. })
            ) {
                flush(&mut rewritten, &mut block_drops);
            }
            rewritten.node = Some(origin.node);
            let IrInstruction::Analysis(analysis) = instruction else {
                rewritten.push(instruction);
                continue;
            };
            let new_contents = analysis.new_contents();
            self.own = map_values::UNKNOWN_ACCESS;
            let borrowing = match &analysis {
                IrAnalysisInstruction::Read { result, place, .. } => {
                    self.borrowing_match(block, origin.statement, *result, *place)?
                }
                _ => None,
            };
            if !self.block_calls.is_empty() {
                evaluated = Some((analysis.results(), rewritten.instructions.len()));
            }
            match analysis {
                IrAnalysisInstruction::EntryContent { result, root }
                    if self.captured.contains_key(&root) =>
                {
                    let (parameter, source) = self.captured[&root];
                    match (self.storage(root)?, source) {
                        (Storage::Value, CaptureSource::Direct(_)) => {
                            self.substitute.insert(result, parameter);
                        }
                        (Storage::Address, CaptureSource::Direct(_)) => {
                            let (address, _) = self.address(root)?;
                            self.substitute.insert(address, parameter);
                        }
                        (Storage::Address, CaptureSource::BoxSlot { referent, .. }) => {
                            let (address, _) = self.address(root)?;
                            rewritten.push(IrInstruction::Define {
                                result: address,
                                ty: IrType::Address(referent),
                                operation: IrOperation::AddressOf {
                                    value: parameter,
                                    referent,
                                },
                            });
                        }
                        (
                            Storage::Address,
                            CaptureSource::Payload {
                                nominal, referent, ..
                            },
                        ) => {
                            let owner = self.define(
                                &mut rewritten,
                                IrType::Nominal(nominal),
                                IrOperation::RuntimeBoxOwner {
                                    nominal,
                                    payload: parameter,
                                },
                            )?;
                            let (address, _) = self.address(root)?;
                            rewritten.push(IrInstruction::Define {
                                result: address,
                                ty: IrType::Address(referent),
                                operation: IrOperation::AddressOf {
                                    value: owner,
                                    referent,
                                },
                            });
                        }
                        _ => return Err(RewriteFailure::malformed()),
                    }
                }
                IrAnalysisInstruction::EntryContent { result, root } => {
                    let key = self.function.analysis.roots[root.index()].key;
                    match self.storage(root)? {
                        Storage::Value => {
                            let value = *self
                                .entry_values
                                .get(&key)
                                .ok_or(RewriteFailure::malformed())?;
                            self.substitute.insert(result, value);
                        }
                        Storage::Address => {
                            let value = *self
                                .entry_values
                                .get(&key)
                                .ok_or(RewriteFailure::malformed())?;
                            self.substitute.insert(result, value);
                            let (address, referent) = self.address(root)?;
                            rewritten.push(IrInstruction::Define {
                                result: address,
                                ty: IrType::Address(referent),
                                operation: IrOperation::AddressOf { value, referent },
                            });
                        }
                        Storage::Memory => {}
                    }
                }
                IrAnalysisInstruction::Write {
                    place,
                    value,
                    new_contents,
                    declares,
                    displaces_live_value,
                    ..
                } => {
                    if let Some((aggregate, field, node)) = self.destructured.remove(&value) {
                        let (ty, projection) = self.field_projection(aggregate, field, true)?;
                        if self.value_type(value)? != ty {
                            return Err(RewriteFailure::malformed());
                        }
                        rewritten.node = Some(node);
                        self.define_as(&mut rewritten, value, ty, projection)?;
                        rewritten.node = Some(origin.node);
                    }
                    let written = self.place(place)?.clone();
                    self.own = self.own_access(origin.statement, false)?;
                    // [WIN-3] a commit over a live value whose type derives a
                    // release reads that value after the right-hand side and
                    // before the write, and releases it after the write.
                    let releases = displaces_live_value
                        && crate::type_derives_release(
                            self.context.nominals,
                            self.context.elements,
                            self.value_type(value)?,
                        )
                        .ok_or(RewriteFailure::malformed())?;
                    let mut displaced = Vec::new();
                    match written.steps.as_slice() {
                        // [SHARE-3] a map another statement may reach stays
                        // where it is.
                        _ if self.keeps_maps(&written, self.value_type(value)?)? => {
                            let (address, referent) =
                                self.place_address(&mut rewritten, &written, &state)?;
                            displaced = self.store_keeping_maps(
                                &mut rewritten,
                                address,
                                referent,
                                value,
                                releases,
                            )?;
                        }
                        [] => match self.storage(written.base)? {
                            Storage::Value => {
                                let [content] = new_contents.as_slice() else {
                                    return Err(RewriteFailure::malformed());
                                };
                                if releases {
                                    let previous = state
                                        .get(written.base.index())
                                        .copied()
                                        .flatten()
                                        .ok_or(RewriteFailure::malformed())?;
                                    displaced = self.displaced_drops(&mut rewritten, previous)?;
                                }
                                self.substitute.insert(content.content, value);
                            }
                            Storage::Address => {
                                let (address, referent) = self.address(written.base)?;
                                if declares {
                                    rewritten.push(IrInstruction::Define {
                                        result: address,
                                        ty: IrType::Address(referent),
                                        operation: IrOperation::AddressOf { value, referent },
                                    });
                                } else {
                                    if releases {
                                        displaced =
                                            self.displaced_at(&mut rewritten, address, referent)?;
                                    }
                                    rewritten.push(IrInstruction::Store {
                                        address,
                                        value,
                                        referent,
                                    });
                                }
                            }
                            Storage::Memory => {
                                return Err(RewriteFailure::unsupported("a write to storage"));
                            }
                        },
                        [crate::IrStep::Referent] => {
                            let (address, referent) = self.held_address(written.base, &state)?;
                            if releases {
                                displaced = self.displaced_at(&mut rewritten, address, referent)?;
                            }
                            rewritten.push(IrInstruction::Store {
                                address,
                                value,
                                referent,
                            });
                        }
                        _ => match self.range_through(&mut rewritten, &written, &state)? {
                            Some((
                                slice,
                                [
                                    IrStep::Index {
                                        offset,
                                        target_domain: Some(domain),
                                    },
                                ],
                                mut taken,
                            )) => {
                                if let Some(taken) = taken.as_mut() {
                                    Self::put_offset(&mut rewritten, taken, *offset);
                                }
                                if taken.is_some_and(|taken| !Self::all_put(&taken)) {
                                    return Err(RewriteFailure::malformed());
                                }
                                if releases {
                                    let previous = self.define(
                                        &mut rewritten,
                                        self.value_type(value)?,
                                        IrOperation::SliceIndex {
                                            slice,
                                            offset: *offset,
                                            target_domain: (*domain).into(),
                                        },
                                    )?;
                                    displaced = self.displaced_drops(&mut rewritten, previous)?;
                                }
                                rewritten.push(IrInstruction::StoreSlice {
                                    slice,
                                    index: *offset,
                                    value,
                                });
                            }
                            // A path below a range element: the value stored
                            // at the address the element's path projects.
                            Some((slice, steps, taken)) => {
                                let mut deferred = match taken {
                                    Some(taken) => taken,
                                    None => self.take_offsets(&mut rewritten, &written),
                                };
                                let (address, referent) = self.range_address(
                                    &mut rewritten,
                                    slice,
                                    steps,
                                    &mut deferred,
                                    true,
                                )?;
                                if !Self::all_put(&deferred)
                                    || self.value_type(value)? != referent.ty()
                                {
                                    return Err(RewriteFailure::malformed());
                                }
                                if releases {
                                    displaced =
                                        self.displaced_at(&mut rewritten, address, referent)?;
                                }
                                rewritten.push(IrInstruction::Store {
                                    address,
                                    value,
                                    referent,
                                });
                            }
                            // [SET-1] a field path of a root held as a value:
                            // the root rebuilt around the written field.
                            None if written.steps.first() != Some(&IrStep::Referent)
                                && self.storage(written.base)? == Storage::Value =>
                            {
                                let [content] = new_contents.as_slice() else {
                                    return Err(RewriteFailure::malformed());
                                };
                                if content.root != written.base {
                                    return Err(RewriteFailure::malformed());
                                }
                                let fields = Self::field_path(&written)?;
                                let root = state
                                    .get(written.base.index())
                                    .copied()
                                    .flatten()
                                    .ok_or(RewriteFailure::malformed())?;
                                if releases {
                                    let mut previous = root;
                                    for field in &fields {
                                        let (ty, projection) =
                                            self.field_projection(previous, *field, false)?;
                                        previous = self.define(&mut rewritten, ty, projection)?;
                                    }
                                    displaced = self.displaced_drops(&mut rewritten, previous)?;
                                }
                                self.replace_fields(
                                    &mut rewritten,
                                    root,
                                    &fields,
                                    value,
                                    Some(content.content),
                                )?;
                            }
                            // Storage in a slot: the value stored at the
                            // address its steps project.
                            None => {
                                let (address, referent) =
                                    self.place_access(&mut rewritten, &written, &state, true)?;
                                if self.value_type(value)? != referent.ty() {
                                    return Err(RewriteFailure::malformed());
                                }
                                // [PAR-2] a mark family's cell is marked
                                // where the leaf's storage keeps it.
                                if let Some((private, constant)) = self.family_mark(&written) {
                                    rewritten.push(IrInstruction::IndexedMark {
                                        address,
                                        private,
                                        constant,
                                        value_type: referent.ty(),
                                    });
                                } else {
                                    if releases {
                                        displaced =
                                            self.displaced_at(&mut rewritten, address, referent)?;
                                    }
                                    rewritten.push(IrInstruction::Store {
                                        address,
                                        value,
                                        referent,
                                    });
                                }
                            }
                        },
                    }
                    if !displaced.is_empty() {
                        rewritten.push(IrInstruction::Drops(displaced));
                    }
                }
                // [REF-1] a match whose arms borrow payloads reads its
                // scrutinee from the address of its place, and its arms
                // project each payload they borrow from that address.
                IrAnalysisInstruction::Read { result, place, .. } if borrowing.is_some() => {
                    let region = borrowing.ok_or(RewriteFailure::malformed())?;
                    let read = self.place(place)?.clone();
                    let address = self.fresh(IrType::Unit)?;
                    self.borrow(&mut rewritten, address, &read, &state, false)?;
                    let IrType::Address(referent) = self.value_type(address)? else {
                        return Err(RewriteFailure::malformed());
                    };
                    self.define_as(
                        &mut rewritten,
                        result,
                        referent.ty(),
                        IrOperation::Load { address, referent },
                    )?;
                    self.scrutinees.insert(region, (read, address));
                    self.scrutinee_addresses.insert(result, address);
                }
                IrAnalysisInstruction::Read { result, place, .. } => {
                    let read = self.place(place)?.clone();
                    match read.steps.as_slice() {
                        // [OP-12] a value that holds a map is read only to
                        // be moved and written back.
                        _ if self.reads_out_maps(result, &read)? => {
                            self.take_keeping_maps(&mut rewritten, result, &read, &state)?;
                        }
                        [] => match self.storage(read.base)? {
                            Storage::Value => {
                                let content = state
                                    .get(read.base.index())
                                    .copied()
                                    .flatten()
                                    .ok_or(RewriteFailure::malformed())?;
                                self.substitute.insert(result, content);
                            }
                            Storage::Address => {
                                let (address, referent) = self.address(read.base)?;
                                self.define_as(
                                    &mut rewritten,
                                    result,
                                    referent.ty(),
                                    IrOperation::Load { address, referent },
                                )?;
                            }
                            // The whole referent a reference parameter came
                            // in with, loaded; a named constant, given inline
                            // when it is a scalar and loaded from its storage
                            // otherwise.
                            Storage::Memory => match self.memory_base(read.base)? {
                                MemoryBase::Incoming(address, referent) => self.define_as(
                                    &mut rewritten,
                                    result,
                                    referent.ty(),
                                    IrOperation::Load { address, referent },
                                )?,
                                MemoryBase::Constant(constant, referent) => {
                                    let value = &self
                                        .context
                                        .constants
                                        .iter()
                                        .find(|candidate| candidate.id() == constant)
                                        .ok_or(RewriteFailure::malformed())?
                                        .value;
                                    if let crate::IrGlobalValue::Scalar(scalar) = value {
                                        let scalar = *scalar;
                                        self.define_as(
                                            &mut rewritten,
                                            result,
                                            referent.ty(),
                                            IrOperation::Constant(scalar),
                                        )?;
                                    } else {
                                        let address = self.define(
                                            &mut rewritten,
                                            IrType::Address(referent),
                                            IrOperation::ConstantAddress { constant },
                                        )?;
                                        self.define_as(
                                            &mut rewritten,
                                            result,
                                            referent.ty(),
                                            IrOperation::Load { address, referent },
                                        )?;
                                    }
                                }
                            },
                        },
                        [crate::IrStep::Referent] => {
                            let (address, referent) = self.held_address(read.base, &state)?;
                            self.define_as(
                                &mut rewritten,
                                result,
                                referent.ty(),
                                IrOperation::Load { address, referent },
                            )?;
                        }
                        _ => self.read_below(&mut rewritten, result, &read, &state)?,
                    }
                }
                IrAnalysisInstruction::Take {
                    result,
                    place,
                    residual_drops,
                    cleanup,
                    ..
                } => {
                    let taken = self.place(place)?.clone();
                    // A payload with nothing beside it leaves no cleanup, and
                    // its path is still read from storage.
                    let below_field = taken
                        .steps
                        .iter()
                        .any(|step| matches!(step, IrStep::Payload { .. } | IrStep::Deref));
                    if self.reads_out_maps(result, &taken)? {
                        if !cleanup.is_empty() || !residual_drops.is_empty() {
                            return Err(RewriteFailure::malformed());
                        }
                        self.take_keeping_maps(&mut rewritten, result, &taken, &state)?;
                    } else if !cleanup.is_empty() || below_field {
                        if !residual_drops.is_empty() {
                            return Err(RewriteFailure::malformed());
                        }
                        self.box_take(&mut rewritten, result, &taken, &cleanup, &state)?;
                    } else if !taken.steps.is_empty() {
                        self.take_fields(&mut rewritten, result, &taken, &residual_drops, &state)?;
                    } else if !residual_drops.is_empty() {
                        return Err(RewriteFailure::malformed());
                    } else {
                        match self.storage(taken.base)? {
                            Storage::Value => {
                                let content = state
                                    .get(taken.base.index())
                                    .copied()
                                    .flatten()
                                    .ok_or(RewriteFailure::malformed())?;
                                self.substitute.insert(result, content);
                            }
                            Storage::Address => {
                                let (address, referent) = self.address(taken.base)?;
                                self.define_as(
                                    &mut rewritten,
                                    result,
                                    referent.ty(),
                                    IrOperation::Load { address, referent },
                                )?;
                            }
                            Storage::Memory => {
                                return Err(RewriteFailure::unsupported("a move of storage"));
                            }
                        }
                    }
                }
                IrAnalysisInstruction::Borrow {
                    result,
                    place,
                    writable,
                    ..
                } => {
                    let borrowed = self.place(place)?.clone();
                    // An arm's payload binder borrows below its match's
                    // scrutinee, from the address that scrutinee was read at.
                    let arm = origin.statement;
                    let matched = self.function.analysis.regions[arm.index()]
                        .parent
                        .filter(|_| {
                            matches!(
                                self.function.analysis.regions[arm.index()].kind,
                                IrRegionKind::Arm
                            )
                        })
                        .and_then(|branch| self.scrutinees.get(&branch));
                    match (matched, borrowed.steps.split_last()) {
                        (
                            Some((scrutinee, address)),
                            Some((payload @ IrStep::Payload { .. }, prefix)),
                        ) if scrutinee.base == borrowed.base && scrutinee.steps == prefix => {
                            let address = *address;
                            let IrType::Address(referent) = self.value_type(address)? else {
                                return Err(RewriteFailure::malformed());
                            };
                            let (projection, next) = self.projection(referent, *payload)?;
                            self.define_as(
                                &mut rewritten,
                                result,
                                IrType::Address(next),
                                IrOperation::ProjectAddress {
                                    address,
                                    projection,
                                },
                            )?;
                        }
                        _ => {
                            // A borrow may write what it names unless a
                            // statement holds that storage only to read it.
                            // A match that borrows an entry creates none: an
                            // arm that has a payload to write has a present
                            // one.
                            let matched = self.matches_borrow(block, arm, result);
                            let kept =
                                self.held.contains(&result) || !self.arguments.contains(&result);
                            let write = writable == Some(true)
                                && !self.read_borrows.contains(&result)
                                && !matched;
                            if Self::selects_entry(&borrowed) {
                                if write {
                                    self.own = self.own_access(arm, kept)?;
                                }
                                if !kept {
                                    self.passing.insert(arm);
                                }
                            }
                            self.borrow(&mut rewritten, result, &borrowed, &state, write)?;
                        }
                    }
                }
                IrAnalysisInstruction::Rebind {
                    value, new_content, ..
                } => {
                    self.substitute.insert(new_content, value);
                }
                IrAnalysisInstruction::Release { place } => {
                    let drop = self.drop_of(&mut rewritten, place, &state)?;
                    let region = origin.statement;
                    if matches!(
                        self.function.analysis.regions[region.index()].kind,
                        IrRegionKind::Atomic
                    ) {
                        block_drops.push(drop);
                    } else {
                        edge_drops.push(drop);
                    }
                }
                IrAnalysisInstruction::Hold {
                    root,
                    handle,
                    new_content,
                    kept_by_place,
                    ..
                } => self.hold(&mut rewritten, root, handle, new_content, kept_by_place)?,
                IrAnalysisInstruction::Atomic(step) if self.context.clears_maps => {
                    self.clearing_step(&mut rewritten, origin.statement, step)?;
                }
                IrAnalysisInstruction::Atomic(step) => self.atomic_step(&mut rewritten, step)?,
                // A self transfer in tail position passes its arguments back
                // to the tail entry in place of a call; the return it ends
                // in becomes that jump.
                IrAnalysisInstruction::Call { result, call } if call.tail_transfer => {
                    let arguments = call
                        .arguments
                        .iter()
                        .map(|argument| argument.value)
                        .collect();
                    let callee =
                        u32::try_from(self.index).map_err(|_| RewriteFailure::malformed())?;
                    let arguments = self.used_arguments(&mut rewritten, callee, arguments)?;
                    self.tail_calls.insert(result, arguments);
                }
                IrAnalysisInstruction::Call { result, call } => {
                    rewritten.node = Some(call.site);
                    // A call writes through the addresses its reference
                    // arguments pass, so a root kept in a slot, or storage
                    // the function reaches through a reference, takes its
                    // new contents with no instruction of its own.
                    for write in &call.new_contents {
                        if self.storage(write.root)? == Storage::Value {
                            return Err(RewriteFailure::unsupported(
                                "a call that writes a root held as a value",
                            ));
                        }
                    }
                    let site = self.node(call.site)?.clone();
                    let callee = self.callee(call.site)?;
                    let ty = self.result_of(callee)?;
                    *self
                        .function
                        .values
                        .get_mut(result.index())
                        .ok_or(RewriteFailure::malformed())? = ty;
                    let arguments = call
                        .arguments
                        .iter()
                        .map(|argument| argument.value)
                        .collect();
                    let arguments =
                        self.block_arguments(&mut rewritten, &spans, &site, arguments)?;
                    let arguments = self.used_arguments(&mut rewritten, callee, arguments)?;
                    rewritten.push(IrInstruction::Define {
                        result,
                        ty,
                        operation: IrOperation::Call {
                            function: callee,
                            arguments,
                        },
                    });
                    self.source_calls.push(IrSourceCall {
                        result,
                        arguments: call
                            .arguments
                            .iter()
                            .map(|argument| argument.source)
                            .collect(),
                        returned_borrow_argument: call.returned_borrow_argument,
                    });
                }
                // The guard function is synthesized once the function's
                // guarded calls are all met, in their source order.
                IrAnalysisInstruction::GuardedCall {
                    result,
                    condition,
                    tag,
                    call,
                } => {
                    rewritten.node = Some(call.site);
                    for write in &call.new_contents {
                        if self.storage(write.root)? == Storage::Value {
                            return Err(RewriteFailure::unsupported(
                                "a call that writes a root held as a value",
                            ));
                        }
                    }
                    let site = self.node(call.site)?.clone();
                    let callee = self.callee(call.site)?;
                    let given = call
                        .arguments
                        .iter()
                        .map(|argument| argument.value)
                        .collect();
                    let given = self.block_arguments(&mut rewritten, &spans, &site, given)?;
                    let given = self.used_arguments(&mut rewritten, callee, given)?;
                    let arguments = std::iter::once(condition).chain(given).collect::<Vec<_>>();
                    let types = arguments
                        .iter()
                        .map(|value| self.value_type(*value))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.define_as(
                        &mut rewritten,
                        result,
                        IrType::Unit,
                        IrOperation::Call {
                            function: callee,
                            arguments,
                        },
                    )?;
                    self.helpers.push(PendingHelper {
                        site,
                        result,
                        kind: HelperKind::Guard { callee, types, tag },
                    });
                }
                // A literal that is not a scalar constant has no run-phase
                // form, so a checked program that holds one is invalid.
                IrAnalysisInstruction::Literal { .. } => {
                    return Err(RewriteFailure::Lowering(
                        crate::LoweringFailure::InvalidCheckedProgram,
                    ));
                }
                IrAnalysisInstruction::Construct {
                    result,
                    nominal,
                    variant,
                    fields,
                } => {
                    let nominal = super::super::erased_nominal(self.context.erasure, nominal)
                        .map_err(RewriteFailure::Lowering)?;
                    let operation = match variant {
                        None => IrOperation::ConstructStruct { nominal, fields },
                        Some(variant) => IrOperation::ConstructEnum {
                            nominal,
                            variant,
                            fields,
                        },
                    };
                    self.define_as(&mut rewritten, result, IrType::Nominal(nominal), operation)?;
                }
                // A match arm's payload binder: the field projected from the
                // scrutinee, typed as the binder.
                IrAnalysisInstruction::Destructure {
                    value,
                    nominal,
                    variant: Some(variant),
                    fields,
                    covered,
                } if covered.is_empty() => {
                    let nominal = super::super::erased_nominal(self.context.erasure, nominal)
                        .map_err(RewriteFailure::Lowering)?;
                    for (field, result) in fields {
                        // A binder that borrows its payload projects it from
                        // the address its scrutinee was read from.
                        let source = match self.scrutinee_addresses.get(&self.resolve(value)) {
                            Some(address) if self.held.contains(&result) => *address,
                            _ => value,
                        };
                        let (projected, projection) =
                            self.variant_projection(source, nominal, variant, field)?;
                        let IrType::Address(referent) = projected else {
                            let ty = self.value_type(result)?;
                            self.define_as(&mut rewritten, result, ty, projection)?;
                            continue;
                        };
                        // [REF-1] a borrowed payload a reference does not
                        // carry by its address, a range, is loaded from it.
                        let carried = lower_borrow_mode_type(
                            CheckedMode::Reference,
                            referent.ty(),
                            self.context.nominals,
                        )
                        .map_err(RewriteFailure::Lowering)?;
                        if carried == projected {
                            self.define_as(&mut rewritten, result, projected, projection)?;
                        } else {
                            let address = self.define(&mut rewritten, projected, projection)?;
                            self.define_as(
                                &mut rewritten,
                                result,
                                carried,
                                IrOperation::Load { address, referent },
                            )?;
                        }
                    }
                }
                // [GRAM-4, REL-3] a destructuring `let` of a struct, which
                // [TYPE-2] keeps from a `Box`: the fields a final `..` covers
                // released first [WIN-3], then each field it binds projected,
                // consuming the value, one field at a time where its binding
                // is written.
                IrAnalysisInstruction::Destructure {
                    value,
                    nominal,
                    variant: None,
                    fields,
                    covered,
                } => {
                    let nominal = super::super::erased_nominal(self.context.erasure, nominal)
                        .map_err(RewriteFailure::Lowering)?;
                    if self.value_type(value)? != IrType::Nominal(nominal) {
                        return Err(RewriteFailure::malformed());
                    }
                    let mut released = Vec::with_capacity(covered.len());
                    for drop in &covered {
                        released.push(self.value_drop(
                            &mut rewritten,
                            value,
                            &drop.fields,
                            drop.ty,
                        )?);
                    }
                    if !released.is_empty() {
                        rewritten.push(IrInstruction::Drops(released));
                    }
                    for (field, result) in fields {
                        self.destructured
                            .insert(result, (value, field, origin.node));
                    }
                }
                IrAnalysisInstruction::Destructure { .. } => {
                    return Err(RewriteFailure::malformed());
                }
                IrAnalysisInstruction::Project {
                    result,
                    value,
                    step,
                } => {
                    let IrType::Nominal(nominal) = self.value_type(value)? else {
                        return Err(RewriteFailure::malformed());
                    };
                    match step {
                        IrStep::Field(field) => {
                            let (ty, projection) = self.field_projection(value, field, false)?;
                            if self.value_type(result)? != ty {
                                return Err(RewriteFailure::malformed());
                            }
                            self.define_as(&mut rewritten, result, ty, projection)?;
                        }
                        IrStep::Deref => {
                            let IrNominalKind::Box { referent, .. } = self
                                .context
                                .nominals
                                .get(nominal.index())
                                .ok_or(RewriteFailure::malformed())?
                                .kind
                            else {
                                return Err(RewriteFailure::malformed());
                            };
                            self.define_as(
                                &mut rewritten,
                                result,
                                referent,
                                IrOperation::BoxDeref { nominal, value },
                            )?;
                        }
                        _ => {
                            return Err(RewriteFailure::unsupported(
                                "a projection of a value by a payload, index or measure",
                            ));
                        }
                    }
                }
                IrAnalysisInstruction::Await { .. } => return Err(RewriteFailure::malformed()),
                IrAnalysisInstruction::Discard { value, drops } => {
                    let region = origin.statement;
                    let (kind, entry) = self
                        .function
                        .analysis
                        .regions
                        .get(region.index())
                        .map(|region| (region.kind, region.entry))
                        .ok_or(RewriteFailure::malformed())?;
                    let mut released = Vec::with_capacity(drops.len());
                    match kind {
                        IrRegionKind::Statement => {
                            for drop in &drops {
                                released.push(self.value_drop(
                                    &mut rewritten,
                                    value,
                                    &drop.fields,
                                    drop.ty,
                                )?);
                            }
                        }
                        // [GRAM-8, WIN-3] the payloads an arm's `..` covers,
                        // each projected from the scrutinee and released as a
                        // value where the arm begins.
                        IrRegionKind::Arm => {
                            let (nominal, variant) = self.arm_variant(entry)?;
                            for drop in &drops {
                                let [field] = drop.fields.as_slice() else {
                                    return Err(RewriteFailure::malformed());
                                };
                                let (_, projection) =
                                    self.variant_projection(value, nominal, variant, *field)?;
                                let ty = lower_type(self.context.erasure, drop.ty)
                                    .map_err(RewriteFailure::Lowering)?;
                                let payload = self.define(&mut rewritten, ty, projection)?;
                                released.push(IrDrop {
                                    subject: IrDropSubject::Value(payload),
                                    ty,
                                });
                            }
                        }
                        _ => return Err(RewriteFailure::malformed()),
                    }
                    if !released.is_empty() {
                        rewritten.push(IrInstruction::Drops(released));
                    }
                }
                IrAnalysisInstruction::ContextStart {
                    start,
                    call,
                    bound,
                    drops,
                } => {
                    if !call.new_contents.is_empty()
                        || call
                            .arguments
                            .iter()
                            .any(|argument| argument.reference.is_some())
                    {
                        return Err(RewriteFailure::malformed());
                    }
                    let callee = self.callee(call.site)?;
                    let arguments = call
                        .arguments
                        .iter()
                        .map(|argument| argument.value)
                        .collect::<Vec<_>>();
                    let types = arguments
                        .iter()
                        .map(|value| self.value_type(*value))
                        .collect::<Result<Vec<_>, _>>()?;
                    // The wrapper's ordinal comes when the completing step
                    // files it, in statement order.
                    let function = UNFILED;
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
                    self.define_as(&mut rewritten, start, IrType::Unit, operation)?;
                    let site = self.node(call.site)?.clone();
                    self.helpers.push(PendingHelper {
                        site,
                        result: start,
                        kind: HelperKind::Wrapper {
                            callee,
                            types,
                            drops: (!bound).then_some(drops),
                        },
                    });
                }
                IrAnalysisInstruction::ContextAwait {
                    result,
                    start,
                    statement,
                } => {
                    let ty = *self
                        .awaited
                        .get(&start)
                        .ok_or(RewriteFailure::malformed())?;
                    let site = await_site(self.context.wait_report_sources, self.node(statement)?)
                        .ok_or_else(|| {
                            RewriteFailure::missing_source_location("bound context join")
                        })?;
                    self.define_as(
                        &mut rewritten,
                        result,
                        ty,
                        IrOperation::ContextAwait { start, site },
                    )?;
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
                    )
                    .ok_or_else(|| {
                        RewriteFailure::missing_source_location("activation exit or unbound spawn")
                    })?;
                    self.define_as(
                        &mut rewritten,
                        result,
                        IrType::Unit,
                        IrOperation::ContextJoin { site },
                    )?;
                }
                IrAnalysisInstruction::ByteProbe {
                    result,
                    run,
                    index,
                    limit,
                    needles,
                } => {
                    let run = self.place(run)?.clone();
                    let buffer = if run.steps.is_empty() {
                        // An inline array a binding names: its value, or
                        // the slot that holds it.
                        match self.storage(run.base)? {
                            Storage::Value => state
                                .get(run.base.index())
                                .copied()
                                .flatten()
                                .ok_or(RewriteFailure::malformed())?,
                            Storage::Address => self.address(run.base)?.0,
                            Storage::Memory => return Err(RewriteFailure::malformed()),
                        }
                    } else {
                        self.place_address(&mut rewritten, &run, &state)?.0
                    };
                    let mut bytes = Vec::with_capacity(needles.len());
                    for needle in needles {
                        bytes.push(match needle {
                            IrProbeNeedle::Byte(bits) => self.define(
                                &mut rewritten,
                                U8,
                                IrOperation::Constant(IrConstant::Integer {
                                    ty: U8,
                                    bits: u64::from(bits),
                                }),
                            )?,
                            IrProbeNeedle::Value(value) => value,
                        });
                    }
                    self.define_as(
                        &mut rewritten,
                        result,
                        U64,
                        IrOperation::BufferProbeSkip {
                            buffer,
                            index,
                            limit,
                            needles: bytes,
                        },
                    )?;
                }
                IrAnalysisInstruction::LoopSplit {
                    result,
                    chunk,
                    lower,
                    upper,
                    captures,
                    replaced,
                    accumulator,
                    new_contents,
                    indexed,
                } => {
                    let mut captures = captures
                        .iter()
                        .map(|root| self.capture(*root, &state, block, replaced.contains(root)))
                        .collect::<Result<Vec<_>, _>>()?;
                    let outlined = self
                        .outlined_families
                        .get(chunk as usize)
                        .cloned()
                        .ok_or(RewriteFailure::malformed())?;
                    let runs = outlined
                        .iter()
                        .map(|family| (family.run, family.owner.as_ref().map(|owner| owner.place)));
                    if !runs.eq(indexed.iter().map(|run| (run.run, run.owner))) {
                        return Err(RewriteFailure::malformed());
                    }
                    let (built, families) =
                        self.indexed_captures(&outlined, &state, &mut captures)?;
                    let seed = match accumulator {
                        Some(root) => Some(
                            state
                                .get(root.index())
                                .copied()
                                .flatten()
                                .ok_or(RewriteFailure::malformed())?,
                        ),
                        None => None,
                    };
                    // The accumulator's value after the loop is the split's;
                    // a split loop carries no other value, and what else it
                    // writes is in storage it reaches through an address.
                    for write in &new_contents {
                        if Some(write.root) == accumulator {
                            self.substitute.insert(write.content, result);
                        } else if self.storage(write.root)? == Storage::Value {
                            return Err(RewriteFailure::unsupported(
                                "a split loop that carries a value",
                            ));
                        }
                    }
                    let ty = self.value_type(result)?;
                    self.splits.push(PendingSplit {
                        node: origin.node,
                        block,
                        at: rewritten.instructions.len(),
                        chunk,
                        result,
                        lower,
                        upper,
                        seed,
                        signature: ChunkSignature {
                            result: ty,
                            captures,
                            by_value: false,
                            families: Vec::new(),
                        },
                        calls: self.source_calls.len(),
                        built,
                        families,
                    });
                }
                IrAnalysisInstruction::Proof(_) => return Err(RewriteFailure::malformed()),
            }
            for write in new_contents {
                *state
                    .get_mut(write.root.index())
                    .ok_or(RewriteFailure::malformed())? = Some(write.content);
            }
        }
        flush(&mut rewritten, &mut block_drops);
        // Every field a destructuring projects is bound in its block.
        if !self.destructured.is_empty() {
            return Err(RewriteFailure::malformed());
        }
        self.function.blocks[block].instructions = rewritten.instructions;
        self.function.blocks[block].sources = rewritten.sources;
        let id = IrBlockId::from_index(block).ok_or(RewriteFailure::malformed())?;
        if let Some(mut carried) = self.carried.remove(&id) {
            carried.append(&mut edge_drops);
            edge_drops = carried;
        }
        if let Some(edge) = self.exits.get(&id) {
            self.carried
                .entry(*edge)
                .or_default()
                .append(&mut edge_drops);
        }
        if !edge_drops.is_empty() {
            match &mut self.function.blocks[block].terminator {
                IrTerminator::Jump { drops, .. } | IrTerminator::Return { drops, .. } => {
                    drops.extend(edge_drops);
                }
                _ => return Err(RewriteFailure::malformed()),
            }
        }
        if let IrTerminator::Match {
            enum_type: enum_type @ crate::IrEnumType::Source(_),
            ..
        } = &mut self.function.blocks[block].terminator
        {
            let crate::IrEnumType::Source(nominal) = *enum_type else {
                return Err(RewriteFailure::malformed());
            };
            *enum_type = crate::IrEnumType::Nominal(
                super::super::erased_nominal(self.context.erasure, nominal)
                    .map_err(RewriteFailure::Lowering)?,
            );
        }
        let terminator = &mut self.function.blocks[block].terminator;
        if let IrTerminator::Return { value, drops } = terminator
            && let Some(arguments) = self.tail_calls.remove(&*value)
        {
            let target = self.tail_entry.ok_or(RewriteFailure::malformed())?;
            *terminator = IrTerminator::Jump {
                target,
                arguments: Vec::new(),
                drops: std::mem::take(drops),
            };
            self.tail_jumps.insert(block, arguments);
        }
        Ok(())
    }

    /// Gives the tail entry its parameters, one for each of the function's,
    /// and each jump to it its arguments: the function's parameters from the
    /// entry, and a self transfer's arguments from where it returns.
    fn tail_arguments(&mut self, parameters: &[(IrValueId, IrType)]) -> Result<(), RewriteFailure> {
        let Some(tail) = self.tail_entry else {
            return Ok(());
        };
        self.function.blocks[tail.index()].parameters = std::mem::take(&mut self.tail_parameters);
        for (index, block) in self.function.blocks.iter_mut().enumerate() {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &mut block.terminator
                && *target == tail
            {
                *arguments = if index == 0 {
                    parameters.iter().map(|(value, _)| *value).collect()
                } else {
                    self.tail_jumps
                        .remove(&index)
                        .ok_or(RewriteFailure::malformed())?
                };
            }
        }
        if self.tail_jumps.is_empty() && self.tail_calls.is_empty() {
            Ok(())
        } else {
            Err(RewriteFailure::malformed())
        }
    }

    /// A read of what `place`, which has steps below its root, names: the
    /// measure its last step names of the run before it, a range element or
    /// a path below one, the value a path of a root held as a value
    /// projects, or the value at the address its steps project.
    fn read_below(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        place: &IrPlace,
        state: &State,
    ) -> Result<(), RewriteFailure> {
        // [MSR-1] a measure an element's type fixes, of an element of a
        // segment: the constant, with no segment formed for it.
        if let Some((IrStep::Measure(measure), _)) = place.steps.split_last()
            && let Some(referent) = self.segment_element_measured(place, state)?
            && let Some(bits) = Self::fixed_measure(*measure, referent)?
        {
            return self.define_as(
                out,
                result,
                U64,
                IrOperation::Constant(IrConstant::Integer { ty: U64, bits }),
            );
        }
        if let Some((slice, steps, mut taken)) = self.range_through(out, place, state)? {
            match steps {
                // [REF-4] a range's one measure: its descriptor's length,
                // or the constant the measure table fixes.
                [IrStep::Measure(measure)] => match measure.cell(MeasuredKind::Range) {
                    MeasureCell::ExactConstant(bits) => self.define_as(
                        out,
                        result,
                        U64,
                        IrOperation::Constant(IrConstant::Integer { ty: U64, bits }),
                    )?,
                    _ => self.define_as(out, result, U64, IrOperation::SliceMeasure { slice })?,
                },
                [
                    IrStep::Index {
                        offset,
                        target_domain: Some(domain),
                    },
                ] => {
                    if let Some(taken) = taken.as_mut() {
                        Self::put_offset(out, taken, *offset);
                    }
                    let ty = self.range_element(slice)?.ty();
                    self.define_as(
                        out,
                        result,
                        ty,
                        IrOperation::SliceIndex {
                            slice,
                            offset: *offset,
                            target_domain: (*domain).into(),
                        },
                    )?;
                }
                // [MSR-1] a measure of a run a range element holds.
                [element @ .., IrStep::Measure(measure)] => {
                    let mut referent = self.range_element(slice)?;
                    for step in element.get(1..).unwrap_or_default() {
                        referent = self.projection(referent, *step)?.1;
                    }
                    let mut deferred = match taken.take() {
                        Some(taken) => taken,
                        None => self.take_offsets(out, place),
                    };
                    if let Some(bits) = Self::fixed_measure(*measure, referent)? {
                        // A measure the element's type fixes evaluates none
                        // of the place's offsets: they stay taken off.
                        return self.define_as(
                            out,
                            result,
                            U64,
                            IrOperation::Constant(IrConstant::Integer { ty: U64, bits }),
                        );
                    }
                    let (container, referent) =
                        self.range_address(out, slice, element, &mut deferred, false)?;
                    taken = Some(deferred);
                    self.define_as(
                        out,
                        result,
                        U64,
                        Self::runtime_measure(*measure, referent, container),
                    )?;
                }
                _ => {
                    let mut deferred = match taken.take() {
                        Some(taken) => taken,
                        None => self.take_offsets(out, place),
                    };
                    let (address, referent) =
                        self.range_address(out, slice, steps, &mut deferred, false)?;
                    taken = Some(deferred);
                    self.define_as(
                        out,
                        result,
                        referent.ty(),
                        IrOperation::Load { address, referent },
                    )?;
                }
            }
            if taken.is_some_and(|taken| !Self::all_put(&taken)) {
                return Err(RewriteFailure::malformed());
            }
            return Ok(());
        }
        if let Some((IrStep::Measure(measure), prefix)) = place.steps.split_last() {
            let run = IrPlace {
                base: place.base,
                steps: prefix.to_vec(),
                possible_roots: place.possible_roots.clone(),
            };
            return self.read_measure(out, result, *measure, &run, state);
        }
        // [TYPE-9] a `Box`'s content reached through fields alone is read as
        // a chain of values: the value below the first content step is read
        // whole, loaded from its address when the root is kept in a slot or
        // reached through a reference, and each step from there on projects
        // that value.
        let through = usize::from(place.steps.first() == Some(&IrStep::Referent));
        let below = &place.steps[through..];
        if let Some(first) = below.iter().position(|step| *step == IrStep::Deref)
            && below
                .iter()
                .all(|step| matches!(step, IrStep::Field(_) | IrStep::Deref))
            && !self.held_as_value(place)?
        {
            let whole = if through == 1 || self.storage(place.base)? == Storage::Memory {
                let prefix = IrPlace {
                    base: place.base,
                    steps: place.steps[..through + first].to_vec(),
                    possible_roots: place.possible_roots.clone(),
                };
                let (address, referent) = self.place_address(out, &prefix, state)?;
                self.define(out, referent.ty(), IrOperation::Load { address, referent })?
            } else {
                let (address, referent) = self.address(place.base)?;
                let root =
                    self.define(out, referent.ty(), IrOperation::Load { address, referent })?;
                self.value_path(out, root, &below[..first], &mut Deferred::new(), None)?
            };
            self.value_path(
                out,
                whole,
                &below[first..],
                &mut Deferred::new(),
                Some(result),
            )?;
            return Ok(());
        }
        if self.held_as_value(place)? {
            let mut deferred = self.take_offsets(out, place);
            let root = state
                .get(place.base.index())
                .copied()
                .flatten()
                .ok_or(RewriteFailure::malformed())?;
            self.value_path(out, root, &place.steps, &mut deferred, Some(result))?;
            if !Self::all_put(&deferred) {
                return Err(RewriteFailure::malformed());
            }
            return Ok(());
        }
        let (address, referent) = self.place_address(out, place, state)?;
        self.define_as(
            out,
            result,
            referent.ty(),
            IrOperation::Load { address, referent },
        )?;
        Ok(())
    }

    /// A borrow of what `place` names: the address of the storage, the range
    /// a range formation's last step takes of the run before it, or a
    /// segment of a `Segments` block.
    fn borrow(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        place: &IrPlace,
        state: &State,
        write: bool,
    ) -> Result<(), RewriteFailure> {
        if place.steps.is_empty() && self.storage(place.base)? == Storage::Value {
            return Err(RewriteFailure::unsupported("a borrow of a value"));
        }
        let mut deferred = self.take_offsets(out, place);
        let Some((last, prefix)) = place.steps.split_last() else {
            let (address, _, _) = self.place_base(out, place, state)?;
            self.substitute.insert(result, address);
            return Ok(());
        };
        match *last {
            // [REF-4] a range formed over the run before the step.
            IrStep::Range { start, end } => {
                let range = match self.formed_below(out, place, state, &mut deferred)? {
                    Some((slice, steps)) => Some((slice, steps)),
                    None => self.range_base(place, state)?,
                };
                let (slice, ty) = match range {
                    // A range of a range: the descriptor itself.
                    Some((slice, [_])) => (slice, self.value_type(slice)?),
                    Some((slice, steps)) => {
                        let element_steps = steps
                            .get(..steps.len() - 1)
                            .ok_or(RewriteFailure::malformed())?;
                        let (address, referent) =
                            self.range_address(out, slice, element_steps, &mut deferred, false)?;
                        self.run_slice(out, address, referent)?
                    }
                    None => {
                        let (address, referent, steps) = self.place_base(out, place, state)?;
                        let steps = steps
                            .get(..steps.len() - 1)
                            .ok_or(RewriteFailure::malformed())?;
                        let (address, referent) =
                            self.project_steps(out, address, referent, steps, &mut deferred)?;
                        self.run_slice(out, address, referent)?
                    }
                };
                Self::put_offset(out, &mut deferred, start);
                Self::put_offset(out, &mut deferred, end);
                self.define_as(
                    out,
                    result,
                    ty,
                    IrOperation::SliceRange { slice, start, end },
                )?;
            }
            // [REF-4, TYPE-9] one segment, one page, or every segment.
            IrStep::Index {
                target_domain: None,
                ..
            }
            | IrStep::Page(_)
            | IrStep::All => {
                let run = IrPlace {
                    base: place.base,
                    steps: prefix.to_vec(),
                    possible_roots: place.possible_roots.clone(),
                };
                // The run is reached through a range a holder holds, through
                // a selection before it, or from the place's base.
                let range = match self.formed_below(out, &run, state, &mut deferred)? {
                    Some(range) => Some(range),
                    None => self.range_base(&run, state)?,
                };
                let (segments, referent) = match range {
                    Some((slice, steps)) => {
                        self.range_address(out, slice, steps, &mut deferred, false)?
                    }
                    None => {
                        let (address, referent, steps) = self.place_base(out, &run, state)?;
                        self.project_steps(out, address, referent, &steps, &mut deferred)?
                    }
                };
                let element = match referent {
                    IrAddressed::Segments { element } | IrAddressed::Window { element, .. } => {
                        element
                    }
                    _ => return Err(RewriteFailure::malformed()),
                };
                let ty = IrType::Range { element };
                let operation = match *last {
                    IrStep::Index { offset, .. } => {
                        Self::put_offset(out, &mut deferred, offset);
                        IrOperation::SegmentSlice {
                            segments,
                            index: offset,
                        }
                    }
                    IrStep::Page(index) => {
                        Self::put_offset(out, &mut deferred, index);
                        IrOperation::PagedPage {
                            paged: segments,
                            index,
                        }
                    }
                    _ => IrOperation::SegmentsAll { segments },
                };
                self.define_as(out, result, ty, operation)?;
            }
            // The address of the storage the place names: an indexed
            // family's cell in a chunk, or what the steps project.
            _ => {
                let address = match self.indexed_access(out, place, &mut deferred)? {
                    Some((address, _)) => address,
                    None => {
                        let range = match self.formed_below(out, place, state, &mut deferred)? {
                            Some((slice, steps)) => Some((slice, steps)),
                            None => self.range_base(place, state)?,
                        };
                        match range {
                            Some((slice, steps)) => {
                                self.range_address(out, slice, steps, &mut deferred, write)?
                                    .0
                            }
                            None => {
                                let (address, referent, steps) =
                                    self.place_base(out, place, state)?;
                                self.project_access(
                                    out,
                                    address,
                                    referent,
                                    &steps,
                                    &mut deferred,
                                    write,
                                )?
                                .0
                            }
                        }
                    }
                };
                self.substitute.insert(result, address);
            }
        }
        if !Self::all_put(&deferred) {
            return Err(RewriteFailure::malformed());
        }
        Ok(())
    }

    /// The descriptor a subrange of the run at `address`, which holds
    /// `referent`, is cut from, and its type: a run of a paged window, a range
    /// of anything else. The subrange's own endpoints give its length, so a
    /// window's is not read.
    fn run_slice(
        &mut self,
        out: &mut Output,
        address: IrValueId,
        referent: IrAddressed,
    ) -> Result<(IrValueId, IrType), RewriteFailure> {
        let (element, paged, buffer) = match referent {
            IrAddressed::Buffer { element } => (element, false, true),
            IrAddressed::Array { element, .. } => (element, false, false),
            IrAddressed::Window { element, shape, .. } => {
                (element, shape == IrWindowShape::Paged, false)
            }
            _ => return Err(RewriteFailure::malformed()),
        };
        let ty = if paged {
            IrType::Run { element }
        } else {
            IrType::Range { element }
        };
        let operation = if buffer {
            IrOperation::SliceFromBuffer { buffer: address }
        } else {
            IrOperation::SliceFromRun {
                run: address,
                measured: false,
            }
        };
        Ok((self.define(out, ty, operation)?, ty))
    }

    /// Whether `place` starts at a root held as a value, not through a
    /// reference.
    fn held_as_value(&self, place: &IrPlace) -> Result<bool, RewriteFailure> {
        Ok(place.steps.first() != Some(&IrStep::Referent)
            && self.storage(place.base)? == Storage::Value)
    }

    /// [MSR-1] a read of `measure` of the run `run` names: the constant the
    /// measure table fixes for its shape, with no read of the run, or the
    /// word read from the run's value or address.
    fn read_measure(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        measure: crate::semantic::CheckedMeasure,
        run: &IrPlace,
        state: &State,
    ) -> Result<(), RewriteFailure> {
        let referent = if self.held_as_value(run)? {
            let root = state
                .get(run.base.index())
                .copied()
                .flatten()
                .ok_or(RewriteFailure::malformed())?;
            let ty = self.value_path_type(self.value_type(root)?, &run.steps)?;
            IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?
        } else {
            self.place_referent(run, state)?
        };
        if let Some(bits) = Self::fixed_measure(measure, referent)? {
            // A run that is not read has none of its offsets evaluated.
            self.take_offsets(out, run);
            return self.define_as(
                out,
                result,
                U64,
                IrOperation::Constant(IrConstant::Integer { ty: U64, bits }),
            );
        }
        let container =
            if matches!(referent, IrAddressed::Segments { .. }) || !self.held_as_value(run)? {
                self.place_address(out, run, state)?.0
            } else {
                let mut deferred = self.take_offsets(out, run);
                let root = state
                    .get(run.base.index())
                    .copied()
                    .flatten()
                    .ok_or(RewriteFailure::malformed())?;
                let value = self.value_path(out, root, &run.steps, &mut deferred, None)?;
                if !Self::all_put(&deferred) {
                    return Err(RewriteFailure::malformed());
                }
                value
            };
        self.define_as(
            out,
            result,
            U64,
            Self::runtime_measure(measure, referent, container),
        )
    }

    /// The constant `measure` has for a run holding `referent` when the
    /// measure table fixes it, and none when it is read at run time.
    fn fixed_measure(
        measure: crate::semantic::CheckedMeasure,
        referent: IrAddressed,
    ) -> Result<Option<u64>, RewriteFailure> {
        let (measured, constant) = match referent {
            IrAddressed::Array { length, .. } => (MeasuredKind::ConstantArray, Some(length)),
            IrAddressed::Buffer { .. } => (MeasuredKind::RuntimeArray, None),
            IrAddressed::Segments { .. } => (MeasuredKind::Segments, None),
            IrAddressed::KeySet => (MeasuredKind::KeySet, None),
            IrAddressed::Entries { .. } => (MeasuredKind::Entries, None),
            IrAddressed::Window {
                shape: IrWindowShape::Slots,
                capacity,
                ..
            } => (
                if capacity.is_some() {
                    MeasuredKind::ConstantSlots
                } else {
                    MeasuredKind::RuntimeSlots
                },
                capacity,
            ),
            IrAddressed::Window {
                shape: IrWindowShape::Ring,
                capacity,
                ..
            } => (
                if capacity.is_some() {
                    MeasuredKind::ConstantRing
                } else {
                    MeasuredKind::RuntimeRing
                },
                capacity,
            ),
            IrAddressed::Window {
                shape: IrWindowShape::Paged,
                ..
            } => (MeasuredKind::Paged, None),
            _ => return Err(RewriteFailure::malformed()),
        };
        Ok(match measure.cell(measured) {
            MeasureCell::ExactConstant(bits) => Some(bits),
            MeasureCell::ExactTypeConstant => Some(constant.ok_or(RewriteFailure::malformed())?),
            MeasureCell::ExactExtent if measured == MeasuredKind::ConstantArray => {
                Some(constant.ok_or(RewriteFailure::malformed())?)
            }
            MeasureCell::ExactExtent | MeasureCell::ExactRuntime | MeasureCell::Bounded => None,
            MeasureCell::Absent => return Err(RewriteFailure::malformed()),
        })
    }

    /// The run-time read of `measure` of the run `container` gives, which
    /// holds `referent`: a `Segments` count heads its block, an entries
    /// reference carries its own, the one measure they have, and every other
    /// shape keeps it in its descriptor.
    fn runtime_measure(
        measure: crate::semantic::CheckedMeasure,
        referent: IrAddressed,
        container: IrValueId,
    ) -> IrOperation {
        match referent {
            IrAddressed::Segments { .. } => IrOperation::SegmentsMeasure {
                segments: container,
            },
            IrAddressed::Entries { .. } => IrOperation::EntriesCount { entries: container },
            _ => IrOperation::ContainerMeasure {
                measure: lower_measure(measure),
                container,
            },
        }
    }

    /// The type the value path `steps` reaches from a value of type `ty`.
    fn value_path_type(&self, mut ty: IrType, steps: &[IrStep]) -> Result<IrType, RewriteFailure> {
        for step in steps {
            let referent = IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?;
            ty = match (step, referent) {
                (
                    IrStep::Field(_) | IrStep::Payload { .. } | IrStep::Deref,
                    IrAddressed::Nominal(_),
                )
                | (IrStep::Index { .. }, IrAddressed::Array { .. } | IrAddressed::Window { .. }) => {
                    self.projection(referent, *step)?.1.ty()
                }
                _ => {
                    return Err(RewriteFailure::unsupported(
                        "a path below a root held as a value",
                    ));
                }
            };
        }
        Ok(ty)
    }

    /// Projects the value path `steps` from `root`, a value no slot holds,
    /// one step at a time: a field, a payload field, or an element of an
    /// inline array or window, each subscript's offset put back where it is
    /// read. The last value is `result` when given.
    fn value_path(
        &mut self,
        out: &mut Output,
        root: IrValueId,
        steps: &[IrStep],
        deferred: &mut Deferred,
        result: Option<IrValueId>,
    ) -> Result<IrValueId, RewriteFailure> {
        let mut value = root;
        for (position, step) in steps.iter().enumerate() {
            let (ty, operation) = match step {
                IrStep::Field(field) => self.field_projection(value, *field, false)?,
                IrStep::Payload { variant, field } => {
                    let IrType::Nominal(nominal) = self.value_type(value)? else {
                        return Err(RewriteFailure::malformed());
                    };
                    self.variant_projection(value, nominal, *variant, *field)?
                }
                IrStep::Deref => {
                    let IrType::Nominal(nominal) = self.value_type(value)? else {
                        return Err(RewriteFailure::malformed());
                    };
                    let IrNominalKind::Box { referent, .. } = self
                        .context
                        .nominals
                        .get(nominal.index())
                        .ok_or(RewriteFailure::malformed())?
                        .kind
                    else {
                        return Err(RewriteFailure::malformed());
                    };
                    (referent, IrOperation::BoxDeref { nominal, value })
                }
                IrStep::Index {
                    offset,
                    target_domain: Some(domain),
                } => {
                    Self::put_offset(out, deferred, *offset);
                    let element = |element: crate::IrElement| {
                        self.context
                            .elements
                            .get(element.index())
                            .copied()
                            .ok_or(RewriteFailure::malformed())
                    };
                    match self.value_type(value)? {
                        IrType::Array { element: inner, .. } => (
                            element(inner)?,
                            IrOperation::ArrayIndex {
                                root: value,
                                offset: *offset,
                                target_domain: (*domain).into(),
                            },
                        ),
                        IrType::Window { element: inner, .. } => (
                            element(inner)?,
                            IrOperation::RunIndex {
                                run: value,
                                offset: *offset,
                                target_domain: (*domain).into(),
                            },
                        ),
                        _ => return Err(RewriteFailure::malformed()),
                    }
                }
                _ => {
                    return Err(RewriteFailure::unsupported(
                        "a path below a root held as a value",
                    ));
                }
            };
            value = match result {
                Some(result) if position + 1 == steps.len() => {
                    if self.value_type(result)? != ty {
                        return Err(RewriteFailure::malformed());
                    }
                    self.define_as(out, result, ty, operation)?;
                    result
                }
                _ => self.define(out, ty, operation)?,
            };
        }
        Ok(value)
    }

    /// The range descriptor a place through a range reference starts from,
    /// and the steps below it, when `place` is one.
    fn range_base<'p>(
        &self,
        place: &'p IrPlace,
        state: &State,
    ) -> Result<Option<(IrValueId, &'p [IrStep])>, RewriteFailure> {
        let Some((IrStep::Referent, rest)) = place.steps.split_first() else {
            return Ok(None);
        };
        let slice = state
            .get(place.base.index())
            .copied()
            .flatten()
            .ok_or(RewriteFailure::malformed())?;
        Ok(matches!(
            self.value_type(slice)?,
            IrType::Range { .. } | IrType::Run { .. }
        )
        .then_some((slice, rest)))
    }

    /// The range `place` reaches through and the steps below it: the range
    /// a holder holds, or a segment a `Segments` step selects before the
    /// place's last step. A formed segment's place has its offsets taken off
    /// `out`, given back to be put where each is projected.
    fn range_through<'p>(
        &mut self,
        out: &mut Output,
        place: &'p IrPlace,
        state: &State,
    ) -> Result<Option<RangeThrough<'p>>, RewriteFailure> {
        if Self::selection(&place.steps).is_some() {
            let mut deferred = self.take_offsets(out, place);
            let formed = self.formed_below(out, place, state, &mut deferred)?;
            return Ok(formed.map(|(slice, steps)| (slice, steps, Some(deferred))));
        }
        Ok(self
            .range_base(place, state)?
            .map(|(slice, steps)| (slice, steps, None)))
    }

    /// What the run holds whose measure ends `place`, where `place` selects
    /// a segment, then an element of it, before that measure: found without
    /// forming the segment.
    fn segment_element_measured(
        &self,
        place: &IrPlace,
        state: &State,
    ) -> Result<Option<IrAddressed>, RewriteFailure> {
        if self.range_base(place, state)?.is_some()
            || place
                .steps
                .iter()
                .any(|step| matches!(step, IrStep::Range { .. }))
        {
            return Ok(None);
        }
        // The last selection the place makes, of a run reached through any
        // selection before it.
        let Some(position) = place
            .steps
            .iter()
            .rposition(Self::selects)
            .filter(|position| position + 1 < place.steps.len())
        else {
            return Ok(None);
        };
        // The element of the segment, then the steps below it, before the
        // measure.
        let Some([_, below @ ..]) = place.steps.get(position + 1..place.steps.len() - 1) else {
            return Ok(None);
        };
        let run = IrPlace {
            base: place.base,
            steps: place.steps[..position].to_vec(),
            possible_roots: place.possible_roots.clone(),
        };
        let element = match (place.steps[position], self.place_referent(&run, state)?) {
            (IrStep::Page(_), IrAddressed::Window { element, .. })
            | (IrStep::Index { .. } | IrStep::All, IrAddressed::Segments { element }) => element,
            _ => return Err(RewriteFailure::malformed()),
        };
        let ty = self
            .context
            .elements
            .get(element.index())
            .copied()
            .ok_or(RewriteFailure::malformed())?;
        let mut referent = IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?;
        for step in below {
            referent = self.projection(referent, *step)?.1;
        }
        Ok(Some(referent))
    }

    /// The first selector that supplies a run to a later step.
    fn selection(steps: &[IrStep]) -> Option<usize> {
        let position = steps.iter().position(Self::selects)?;
        (position + 1 < steps.len()).then_some(position)
    }

    const fn selects(step: &IrStep) -> bool {
        matches!(
            step,
            IrStep::Index {
                target_domain: None,
                ..
            } | IrStep::All
                | IrStep::Page(_)
                | IrStep::Range { .. }
        )
    }

    /// Form the runs a place traverses, leaving the steps relative to its
    /// innermost run for the consuming read, borrow or write.
    fn formed_below<'p>(
        &mut self,
        out: &mut Output,
        place: &'p IrPlace,
        state: &State,
        deferred: &mut Deferred,
    ) -> Result<Option<(IrValueId, &'p [IrStep])>, RewriteFailure> {
        let (mut slice, mut rest) = if let Some((slice, steps)) = self.range_base(place, state)? {
            if Self::selection(steps).is_none() {
                return Ok(None);
            }
            (slice, steps)
        } else {
            let Some(position) = Self::selection(&place.steps) else {
                return Ok(None);
            };
            let base = IrPlace {
                base: place.base,
                steps: place.steps[..position].to_vec(),
                possible_roots: place.possible_roots.clone(),
            };
            let (address, referent, steps) = self.place_base(out, &base, state)?;
            let (address, referent) =
                self.project_steps(out, address, referent, &steps, deferred)?;
            let selected = self.select(out, place.steps[position], address, referent, deferred)?;
            (selected, &place.steps[position + 1..])
        };
        while let Some(next) = Self::selection(rest) {
            slice = match (next, rest[next]) {
                (0, IrStep::Range { start, end }) => {
                    self.cut_slice(out, slice, start, end, deferred)?
                }
                (_, step) => {
                    let (address, referent) =
                        self.range_address(out, slice, &rest[..next], deferred, false)?;
                    self.select(out, step, address, referent, deferred)?
                }
            };
            rest = &rest[next + 1..];
        }
        Ok(Some((slice, rest)))
    }

    fn cut_slice(
        &mut self,
        out: &mut Output,
        slice: IrValueId,
        start: IrValueId,
        end: IrValueId,
        deferred: &mut Deferred,
    ) -> Result<IrValueId, RewriteFailure> {
        Self::put_offset(out, deferred, start);
        Self::put_offset(out, deferred, end);
        self.define(
            out,
            self.value_type(slice)?,
            IrOperation::SliceRange { slice, start, end },
        )
    }

    /// The descriptor of what `step` selects of the run at `segments`, which
    /// holds `referent`: a range, one segment, every segment, or one page.
    fn select(
        &mut self,
        out: &mut Output,
        step: IrStep,
        segments: IrValueId,
        referent: IrAddressed,
        deferred: &mut Deferred,
    ) -> Result<IrValueId, RewriteFailure> {
        if let IrStep::Range { start, end } = step {
            let (slice, _) = self.run_slice(out, segments, referent)?;
            return self.cut_slice(out, slice, start, end, deferred);
        }
        let operation = match (step, referent) {
            (IrStep::Index { offset, .. }, IrAddressed::Segments { .. }) => {
                Self::put_offset(out, deferred, offset);
                IrOperation::SegmentSlice {
                    segments,
                    index: offset,
                }
            }
            (IrStep::Page(index), IrAddressed::Window { .. }) => {
                Self::put_offset(out, deferred, index);
                IrOperation::PagedPage {
                    paged: segments,
                    index,
                }
            }
            (IrStep::All, IrAddressed::Segments { .. }) => IrOperation::SegmentsAll { segments },
            _ => return Err(RewriteFailure::malformed()),
        };
        let (IrAddressed::Segments { element } | IrAddressed::Window { element, .. }) = referent
        else {
            return Err(RewriteFailure::malformed());
        };
        self.define(out, IrType::Range { element }, operation)
    }

    /// The address `place`'s steps start from, what it holds, and the steps
    /// below it: the slot of an addressed root, the storage a holder's path
    /// names, a reference parameter's incoming address, or a constant's
    /// address, defined in `out` where it is used.
    fn place_base<'p>(
        &mut self,
        out: &mut Output,
        place: &'p IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrAddressed, Cow<'p, [IrStep]>), RewriteFailure> {
        if let Some(block) = self.block_base(place)? {
            return Ok(block);
        }
        if let Some((IrStep::Referent, rest)) = place.steps.split_first() {
            let (address, referent) = self.held_address(place.base, state)?;
            return Ok((address, referent, Cow::Borrowed(rest)));
        }
        let steps = Cow::Borrowed(place.steps.as_slice());
        match self.storage(place.base)? {
            Storage::Address => {
                let (address, referent) = self.address(place.base)?;
                Ok((address, referent, steps))
            }
            Storage::Memory => match self.memory_base(place.base)? {
                MemoryBase::Incoming(address, referent) => Ok((address, referent, steps)),
                MemoryBase::Constant(constant, referent) => {
                    let address = self.define(
                        out,
                        IrType::Address(referent),
                        IrOperation::ConstantAddress { constant },
                    )?;
                    Ok((address, referent, steps))
                }
            },
            Storage::Value => Err(RewriteFailure::unsupported(
                "a place below a root not kept in a slot",
            )),
        }
    }

    /// What `place`'s base holds and the steps below it, as
    /// [`Self::place_base`] finds them, defining nothing.
    fn base_referent<'p>(
        &self,
        place: &'p IrPlace,
        state: &State,
    ) -> Result<(IrAddressed, Cow<'p, [IrStep]>), RewriteFailure> {
        if let Some((_, referent, steps)) = self.block_base(place)? {
            return Ok((referent, steps));
        }
        if let Some((IrStep::Referent, rest)) = place.steps.split_first() {
            return Ok((self.held_address(place.base, state)?.1, Cow::Borrowed(rest)));
        }
        let steps = Cow::Borrowed(place.steps.as_slice());
        match self.storage(place.base)? {
            Storage::Address => Ok((self.address(place.base)?.1, steps)),
            Storage::Memory => match self.memory_base(place.base)? {
                MemoryBase::Incoming(_, referent) | MemoryBase::Constant(_, referent) => {
                    Ok((referent, steps))
                }
            },
            Storage::Value => Err(RewriteFailure::unsupported(
                "a place below a root not kept in a slot",
            )),
        }
    }

    /// Where storage the function does not own as values begins: the
    /// address a reference parameter came in with, whose referent its
    /// anchor root names, or a constant's program-lifetime storage.
    fn memory_base(&self, root: IrRootId) -> Result<MemoryBase, RewriteFailure> {
        match self.function.analysis.roots[root.index()].key {
            IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => {
                let value = *self.entry_values.get(&IrRootKey::Holder(binding)).ok_or(
                    RewriteFailure::unsupported("storage a local reference names"),
                )?;
                self.reference_base(value)?
                    .map(|(value, referent)| MemoryBase::Incoming(value, referent))
                    .ok_or(RewriteFailure::unsupported(
                        "a reference parameter not passed as an address",
                    ))
            }
            IrRootKey::Storage(CheckedPlaceRoot::Constant(constant)) => {
                let constant = self
                    .context
                    .constants
                    .get(constant.0 as usize)
                    .ok_or(RewriteFailure::malformed())?;
                let referent = IrAddressed::of(constant.ty()).ok_or(RewriteFailure::malformed())?;
                Ok(MemoryBase::Constant(constant.id(), referent))
            }
            IrRootKey::Holder(_) => Err(RewriteFailure::malformed()),
        }
    }

    /// The projection `step` makes from storage holding `referent`, and
    /// what the projected address holds.
    fn projection(
        &self,
        referent: IrAddressed,
        step: IrStep,
    ) -> Result<(IrPlaceStep, IrAddressed), RewriteFailure> {
        let kind = |nominal: crate::IrNominalId| {
            self.context
                .nominals
                .get(nominal.index())
                .map(|nominal| &nominal.kind)
                .ok_or(RewriteFailure::malformed())
        };
        let element = |element: crate::IrElement| {
            self.context
                .elements
                .get(element.index())
                .copied()
                .ok_or(RewriteFailure::malformed())
        };
        let (projection, ty) = match (step, referent) {
            (IrStep::Deref, IrAddressed::Nominal(nominal)) => {
                let IrNominalKind::Box { referent, .. } = kind(nominal)? else {
                    return Err(RewriteFailure::malformed());
                };
                (IrPlaceStep::BoxReferent { nominal }, *referent)
            }
            (IrStep::Field(field), IrAddressed::Nominal(nominal)) => {
                let IrNominalKind::Struct { fields } = kind(nominal)? else {
                    return Err(RewriteFailure::malformed());
                };
                let ty = fields
                    .get(field as usize)
                    .ok_or(RewriteFailure::malformed())?
                    .ty;
                (IrPlaceStep::Field { nominal, field }, ty)
            }
            (IrStep::Payload { variant, field }, IrAddressed::Nominal(nominal)) => {
                let IrNominalKind::Enum { variants } = kind(nominal)? else {
                    return Err(RewriteFailure::malformed());
                };
                let ty = variants
                    .get(variant as usize)
                    .and_then(|variant| variant.fields.get(field as usize))
                    .ok_or(RewriteFailure::malformed())?
                    .ty;
                (
                    IrPlaceStep::EnumVariant {
                        nominal,
                        variant,
                        field,
                    },
                    ty,
                )
            }
            (
                IrStep::Index {
                    offset,
                    target_domain: Some(domain),
                },
                IrAddressed::Array { element: inner, .. },
            ) => (
                IrPlaceStep::ArrayElement {
                    offset,
                    target_domain: domain.into(),
                },
                element(inner)?,
            ),
            (
                IrStep::Index {
                    offset,
                    target_domain: Some(domain),
                },
                IrAddressed::Buffer { element: inner },
            ) => (
                IrPlaceStep::BufferElement {
                    offset,
                    target_domain: domain.into(),
                },
                element(inner)?,
            ),
            (
                IrStep::Index {
                    offset,
                    target_domain: Some(domain),
                },
                IrAddressed::Window { element: inner, .. },
            ) => (
                IrPlaceStep::RunElement {
                    offset,
                    target_domain: domain.into(),
                },
                element(inner)?,
            ),
            // [MSR-1, STATE-1] a measure's cell: its descriptor word, or the
            // immutable storage of a constant the type fixes.
            (IrStep::Measure(measure), referent) => {
                let measure = lower_measure(measure);
                if measure.descriptor_field(referent.ty()).is_none()
                    && measure.type_constant(referent.ty()).is_none()
                {
                    return Err(RewriteFailure::malformed());
                }
                (IrPlaceStep::Measure { measure }, U64)
            }
            (IrStep::Page(_), _) => return Err(RewriteFailure::unsupported("a page place step")),
            (IrStep::Range { .. }, _) => {
                return Err(RewriteFailure::unsupported("a range place step"));
            }
            (IrStep::All, _) => {
                return Err(RewriteFailure::unsupported("an all-segments place step"));
            }
            (IrStep::Index { .. }, _) => {
                return Err(RewriteFailure::unsupported("an index place step"));
            }
            _ => return Err(RewriteFailure::unsupported("a place step")),
        };
        Ok((
            projection,
            IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?,
        ))
    }

    /// What the storage `place` names holds, without projecting to it.
    fn place_referent(
        &self,
        place: &IrPlace,
        state: &State,
    ) -> Result<IrAddressed, RewriteFailure> {
        let (mut referent, steps) = self.base_referent(place, state)?;
        let mut steps = steps.iter();
        while let Some(step) = steps.next() {
            referent = match (step, referent) {
                // A selection's element: what the run holds.
                (IrStep::Page(_), IrAddressed::Window { element, .. })
                | (
                    IrStep::Index {
                        target_domain: None,
                        ..
                    }
                    | IrStep::All,
                    IrAddressed::Segments { element },
                ) => {
                    let Some(IrStep::Index {
                        target_domain: Some(_),
                        ..
                    }) = steps.next()
                    else {
                        return Err(RewriteFailure::unsupported("what a selection names"));
                    };
                    let ty = self
                        .context
                        .elements
                        .get(element.index())
                        .copied()
                        .ok_or(RewriteFailure::malformed())?;
                    IrAddressed::of(ty).ok_or(RewriteFailure::malformed())?
                }
                (IrStep::Index { offset, .. }, IrAddressed::Nominal(map))
                    if self.map_entry(map).is_some() && self.held_entries.contains_key(offset) =>
                {
                    let held = *self
                        .held_entries
                        .get(offset)
                        .ok_or(RewriteFailure::malformed())?;
                    IrAddressed::Entries {
                        element: self.entries_element(held)?,
                    }
                }
                (IrStep::Index { .. }, IrAddressed::Nominal(map))
                    if self.map_entry(map).is_some() =>
                {
                    self.map_entry(map)
                        .and_then(IrAddressed::of)
                        .ok_or(RewriteFailure::malformed())?
                }
                // [SHARE-2] an entry, and the count of the entries.
                (IrStep::Index { .. }, IrAddressed::Entries { element }) => {
                    self.entry_referent(element)?
                }
                (IrStep::Measure(measure), IrAddressed::Entries { .. }) => {
                    self.projection(IrAddressed::KeySet, IrStep::Measure(*measure))?
                        .1
                }
                _ => self.projection(referent, *step)?.1,
            };
        }
        Ok(referent)
    }

    /// The instructions that evaluate `place`'s subscript offsets and range
    /// endpoints, taken off the end of `out` down to where the current
    /// statement's instructions begin, each group with the value it
    /// evaluates, in step order. [SET-1, OP-4] the base of a subscript is
    /// evaluated before its offset atom; the analysis phase evaluates every
    /// offset before the access, so each group is put back where its step is
    /// projected ([`Self::put_offset`]). An atom that reads a place takes
    /// several instructions, each needed by a later one of its group.
    fn take_offsets(&self, out: &mut Output, place: &IrPlace) -> Deferred {
        let values: Vec<IrValueId> = place
            .steps
            .iter()
            .flat_map(|step| match step {
                IrStep::Index { offset, .. } | IrStep::Page(offset) => vec![*offset],
                IrStep::Range { start, end } => vec![*start, *end],
                _ => Vec::new(),
            })
            .collect();
        self.take_values(out, values)
    }

    /// The instructions that evaluate `values`, taken off the end of `out`
    /// as [`Self::take_offsets`] takes a place's offsets, each group with
    /// the value it evaluates.
    fn take_values(&self, out: &mut Output, values: Vec<IrValueId>) -> Deferred {
        let mut owner: HashMap<IrValueId, usize> = HashMap::new();
        for (group, value) in values.iter().enumerate() {
            owner.entry(*value).or_insert(group);
            owner.entry(self.resolve(*value)).or_insert(group);
        }
        let mut groups = vec![Vec::new(); values.len()];
        while out.instructions.len() > self.statement_start {
            let Some(IrInstruction::Define { result, .. }) = out.instructions.last() else {
                break;
            };
            let Some(&group) = owner.get(result) else {
                break;
            };
            let Some((instruction, node)) = out.pop() else {
                break;
            };
            for operand in instruction.operands() {
                owner.entry(operand).or_insert(group);
                owner.entry(self.resolve(operand)).or_insert(group);
            }
            groups[group].push((instruction, node));
        }
        values
            .into_iter()
            .zip(groups)
            .map(|(value, mut group)| {
                group.reverse();
                (value, group)
            })
            .collect()
    }

    /// Puts the taken instructions that evaluate `value`, if any, in `out`.
    fn put_offset(out: &mut Output, deferred: &mut Deferred, value: IrValueId) {
        if let Some((_, group)) = deferred
            .iter_mut()
            .find(|(evaluated, _)| *evaluated == value)
        {
            out.append(group);
        }
    }

    /// Whether every taken instruction was put back.
    fn all_put(deferred: &Deferred) -> bool {
        deferred.iter().all(|(_, group)| group.is_empty())
    }

    /// Projects `steps` from `address`, which holds `referent`, one step at a
    /// time, each subscript's offset put back where it is projected, to read.
    fn project_steps(
        &mut self,
        out: &mut Output,
        address: IrValueId,
        referent: IrAddressed,
        steps: &[IrStep],
        deferred: &mut Deferred,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        self.project_access(out, address, referent, steps, deferred, false)
    }

    /// Projects `steps` as [`Self::project_steps`] does, for an access that
    /// writes when `write`: a map's entry is reached for writing or reading.
    /// An `address` that names entries [`Self::reference_base`] gave is their
    /// reference, and so is the result of a path that ends at entries.
    fn project_access(
        &mut self,
        out: &mut Output,
        mut address: IrValueId,
        mut referent: IrAddressed,
        steps: &[IrStep],
        deferred: &mut Deferred,
        write: bool,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        for (position, step) in steps.iter().enumerate() {
            if let IrStep::Index { offset, .. } = step {
                Self::put_offset(out, deferred, *offset);
            }
            // [SHARE-2] an entry of a map a statement holds whole: the
            // table read from the map's state, then the entry of the key, or
            // the entries of the key set.
            if let (IrStep::Index { offset, .. }, IrAddressed::Nominal(map)) = (step, referent)
                && let Some(entry) = self.map_entry(map)
            {
                if let Some(unit) = self.entry_keys.get(offset).copied() {
                    (address, referent) = self.held_entry(out, unit)?;
                    continue;
                }
                if let Some(held) = self.held_entries.get(offset).copied() {
                    (address, referent) =
                        self.hold_entries(out, map, address, *offset, held, write)?;
                    continue;
                }
                let entry = IrAddressed::of(entry).ok_or(RewriteFailure::malformed())?;
                if matches!(entry, IrAddressed::Entries { .. }) {
                    return Err(RewriteFailure::unsupported(
                        "the entries of a key set a map holds",
                    ));
                }
                let table = self.define(
                    out,
                    IrType::Nominal(map),
                    IrOperation::Load { address, referent },
                )?;
                // Storage below an entry is reached only while the entry
                // holds a value [REF-1], so only an access of the entry
                // itself creates one.
                let operation = if write && position + 1 == steps.len() {
                    IrOperation::MapOwnEntry {
                        nominal: map,
                        table,
                        key: *offset,
                        access: self.own,
                    }
                } else {
                    IrOperation::TableHeldEntry {
                        nominal: map,
                        table,
                        key: *offset,
                        write: false,
                    }
                };
                address = self.define(out, IrType::Address(entry), operation)?;
                referent = entry;
                continue;
            }
            if let IrAddressed::Entries { element } = referent {
                (address, referent) = self.below_entries(out, address, element, *step)?;
                if matches!(step, IrStep::Index { .. }) {
                    continue;
                }
            }
            let (projection, next) = self.projection(referent, *step)?;
            address = self.define(
                out,
                IrType::Address(next),
                IrOperation::ProjectAddress {
                    address,
                    projection,
                },
            )?;
            referent = next;
        }
        Ok((address, referent))
    }

    /// The address of the storage `place` names, projected from its base
    /// one step at a time, and what it holds, to read.
    fn place_address(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        self.place_access(out, place, state, false)
    }

    /// The address [`Self::place_address`] gives, for an access that writes
    /// when `write`.
    fn place_access(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        state: &State,
        write: bool,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let mut deferred = self.take_offsets(out, place);
        let projected = match self.indexed_access(out, place, &mut deferred)? {
            Some(cell) => cell,
            None => {
                let (address, referent, steps) = self.place_base(out, place, state)?;
                self.project_access(out, address, referent, &steps, &mut deferred, write)?
            }
        };
        if !Self::all_put(&deferred) {
            return Err(RewriteFailure::malformed());
        }
        Ok(projected)
    }

    /// The address of one element of the run `slice` describes and of the
    /// path below it, `steps` beginning at the element's subscript: the
    /// element's address in the range, then each step below it projected
    /// from there [REF-4], for an access that writes when `write`.
    fn range_address(
        &mut self,
        out: &mut Output,
        slice: IrValueId,
        steps: &[IrStep],
        deferred: &mut Deferred,
        write: bool,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let [
            IrStep::Index {
                offset,
                target_domain: Some(domain),
            },
            path @ ..,
        ] = steps
        else {
            return Err(RewriteFailure::unsupported("a path below a range element"));
        };
        let referent = self.range_element(slice)?;
        Self::put_offset(out, deferred, *offset);
        let address = self.define(
            out,
            IrType::Address(referent),
            IrOperation::SliceAddress {
                slice,
                offset: *offset,
                target_domain: (*domain).into(),
            },
        )?;
        self.project_access(out, address, referent, path, deferred, write)
    }

    /// What one element of the run `slice` describes holds.
    fn range_element(&self, slice: IrValueId) -> Result<IrAddressed, RewriteFailure> {
        let (IrType::Range { element } | IrType::Run { element }) = self.value_type(slice)? else {
            return Err(RewriteFailure::malformed());
        };
        let ty = self
            .context
            .elements
            .get(element.index())
            .copied()
            .ok_or(RewriteFailure::malformed())?;
        IrAddressed::of(ty).ok_or(RewriteFailure::malformed())
    }

    /// How root `root`, whose content at a split is in `state`, is captured:
    /// a root held as a value by its content, a `Box` owner kept in a slot by
    /// the owner, a `Box` of a runtime array by its element base, and any
    /// other root kept in a slot by the slot's address. So is an owner the
    /// loop may replace, as `replaced` says: what follows the loop goes on
    /// with the owner the loop leaves in the slot [PAR-1].
    fn capture(
        &self,
        root: IrRootId,
        state: &State,
        block: usize,
        replaced: bool,
    ) -> Result<Capture, RewriteFailure> {
        let (source, ty, readonly) = match self.storage(root)? {
            Storage::Value => {
                let value = self.resolve(
                    state
                        .get(root.index())
                        .copied()
                        .flatten()
                        .ok_or(RewriteFailure::malformed())?,
                );
                // A read-only reference parameter stays one only while the
                // binding still holds the function's own parameter.
                let readonly = self.function.readonly_reference_parameters.contains(&value)
                    && !self.rejoined.get(block).copied().unwrap_or(true);
                (
                    CaptureSource::Direct(value),
                    self.value_type(value)?,
                    readonly,
                )
            }
            Storage::Address => {
                let (address, referent) = self.address(root)?;
                let boxed = match referent {
                    IrAddressed::Nominal(nominal) if !replaced => {
                        match self.context.nominals.get(nominal.index()) {
                            Some(crate::IrNominal {
                                kind:
                                    IrNominalKind::Box {
                                        referent: inner, ..
                                    },
                                ..
                            }) => Some((nominal, matches!(inner, IrType::Buffer { .. }))),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match boxed {
                    Some((nominal, true)) => (
                        CaptureSource::Payload {
                            address,
                            nominal,
                            referent,
                        },
                        IrType::RuntimeBoxPayload { nominal },
                        false,
                    ),
                    Some((_, false)) => (
                        CaptureSource::BoxSlot { address, referent },
                        referent.ty(),
                        false,
                    ),
                    None => (
                        CaptureSource::Direct(address),
                        IrType::Address(referent),
                        false,
                    ),
                }
            }
            Storage::Memory => return Err(RewriteFailure::malformed()),
        };
        Ok(Capture {
            root,
            source,
            ty,
            readonly,
        })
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

    /// Puts each block's parameters in order: a value initializer's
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
                        IrParameterOf::Content(root) => {
                            match roots.get(root.index()).map(|root| root.key) {
                                Some(
                                    IrRootKey::Holder(binding)
                                    | IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)),
                                ) => Ok((1, binding.0)),
                                _ => Err(RewriteFailure::malformed()),
                            }
                        }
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

    /// [REF-1] types each parameter for a reference variable of `only`, or
    /// of every block, and each value a value initializer delivers
    /// [GIVE-1], as the value an incoming edge carries is typed, an address
    /// or a range where it is a path: the analysis phase types a holder,
    /// and a delivered path, by its referent.
    fn type_holder_parameters(&mut self, only: Option<usize>) -> Result<(), RewriteFailure> {
        let mut pending = Vec::new();
        for (block, body) in self.function.blocks.iter().enumerate() {
            if only.is_some_and(|only| only != block) {
                continue;
            }
            for (position, role) in body.parameter_roles.iter().enumerate() {
                let typed_by_edges = match role.of {
                    IrParameterOf::Content(root) => matches!(
                        self.function
                            .analysis
                            .roots
                            .get(root.index())
                            .map(|root| root.key),
                        Some(IrRootKey::Holder(_))
                    ),
                    IrParameterOf::Delivered => true,
                };
                if typed_by_edges {
                    pending.push((block, position));
                }
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for (block, position) in &pending {
                let (value, ty) = self.function.blocks[*block].parameters[*position];
                if !matches!(ty, IrType::Checked(_)) {
                    continue;
                }
                let typed = self
                    .function
                    .blocks
                    .iter()
                    .find_map(|from| match &from.terminator {
                        IrTerminator::Jump {
                            target, arguments, ..
                        } if target.index() == *block => arguments
                            .get(*position)
                            .and_then(|argument| {
                                let argument = self.resolve(*argument);
                                self.function.values.get(argument.index()).copied()
                            })
                            .filter(|ty| !matches!(ty, IrType::Checked(_))),
                        _ => None,
                    });
                if let Some(typed) = typed {
                    self.function.blocks[*block].parameters[*position].1 = typed;
                    *self
                        .function
                        .values
                        .get_mut(value.index())
                        .ok_or(RewriteFailure::malformed())? = typed;
                    changed = true;
                }
            }
        }
        Ok(())
    }

    /// Gives every block the parameters `select` lists, by their old
    /// positions, and every jump the matching arguments.
    fn permute_parameters(
        &mut self,
        select: impl Fn(usize) -> Vec<usize>,
    ) -> Result<(), RewriteFailure> {
        let selections = (0..self.function.blocks.len())
            .map(&select)
            .collect::<Vec<_>>();
        for block in &mut self.function.blocks {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &mut block.terminator
            {
                let selection = selections
                    .get(target.index())
                    .ok_or(RewriteFailure::malformed())?;
                *arguments = selection
                    .iter()
                    .map(|position| arguments.get(*position).copied())
                    .collect::<Option<Vec<_>>>()
                    .ok_or(RewriteFailure::malformed())?;
            }
        }
        for (block, selection) in self.function.blocks.iter_mut().zip(&selections) {
            block.parameters = selection
                .iter()
                .map(|position| block.parameters.get(*position).copied())
                .collect::<Option<Vec<_>>>()
                .ok_or(RewriteFailure::malformed())?;
            block.parameter_roles = selection
                .iter()
                .map(|position| block.parameter_roles.get(*position).copied())
                .collect::<Option<Vec<_>>>()
                .ok_or(RewriteFailure::malformed())?;
        }
        Ok(())
    }
}
