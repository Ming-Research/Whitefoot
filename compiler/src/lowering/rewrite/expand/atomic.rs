//! Atomic statements [SHARE-2, SHARE-3]: each statement's targets in lock
//! order with a taken word for each lazily taken group, the retried
//! acquisition and the watch of a guard, the takes each statement of the
//! block owes before it runs, and the release at the block's end and before
//! every exit that leaves it.
//!
//! Each of these is decided from the statement's targets and the bindings
//! each statement reads, which fix the groups, their order and the lock
//! ledger.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::callback::{Callback, outline};
use super::units::{Reaches, Unit, Units};
use super::{HeldEntries, Placement, Regions, RewriteFailure, intern, whole_place};
use crate::lowering::builder::{
    AtomicLedger, Condition, LoweringContext, Operand, Root, WakeScope, block_bindings,
    callback_captures, expression_bindings, field_maps, guard_condition, statement_bindings,
};
use crate::semantic::model::IntegerType;
use crate::semantic::{
    BindingId, CheckedExpression, CheckedFunction, CheckedMode, CheckedPlaceRoot,
    CheckedPlaceListing, CheckedPlaces, CheckedResolvedStep, CheckedStateParts, CheckedStatement, CheckedTarget,
    CheckedTargetKind, CheckedType, CheckedValue, FunctionId,
};
use crate::{
    IrAnalysisInstruction, IrAtomicGroup, IrAtomicStep, IrAtomicUnit, IrBlock, IrBlockId, IrConstant,
    IrEnumType, IrFunction, IrInstruction, IrMatchTarget, IrOperation, IrOrigin, IrPlace,
    IrPlaceId, IrRecord, IrRecordKind, IrRegionId, IrRegionKind, IrRootId, IrRootKey, IrStep,
    IrTableTake, IrTerminator, IrType, IrValueId,
    IrWakeAtom, IrWakeCode, IrWakeOperand, IrWakeTest, NodePath, SourceDescription,
};

/// Expands every atomic statement of `function`, recording the blocks it
/// adds in `placement`, and gives each statement's lock ledger, each helper
/// guard's wake callback and each borrow of the entries a key set names.
pub(super) fn atomics(
    function: &mut IrFunction,
    context: &LoweringContext<'_>,
    regions: &Regions,
    statements: &HashMap<&NodePath, &CheckedStatement>,
    placement: &mut Placement,
    split: &[IrRegionId],
) -> Result<Atomics, RewriteFailure> {
    let mut gathered = Atomics::default();
    let atomics = function
        .analysis
        .regions
        .iter()
        .enumerate()
        .filter(|(_, region)| matches!(region.kind, IrRegionKind::Atomic))
        .map(|(index, _)| IrRegionId::from_index(index).ok_or(RewriteFailure::malformed()))
        .collect::<Result<Vec<_>, _>>()?;
    // The function's records, numbered across its statements.
    let mut records = 0;
    for region in atomics {
        let mut expansion = Expansion {
            function: &mut *function,
            context,
            regions,
            statements,
            placement: &mut *placement,
            records,
            callbacks: &mut gathered.callbacks,
            held_entries: &mut gathered.held_entries,
            entry_keys: &mut gathered.entry_keys,
            read_borrows: &mut gathered.read_borrows,
            exits: &mut gathered.exits,
            split,
        };
        let ledger = expansion.atomic(region)?;
        records = expansion.records;
        gathered.ledgers.push(ledger);
    }
    gathered.held_entries.extend(key_set_borrows(function, |_, origin, _, writable| {
        (!in_atomic(function, origin.statement)).then_some(writable == Some(true))
    })?);
    Ok(gathered)
}

/// Every borrow of `function` whose last step selects a key set's entries
/// in a map [SHARE-2] and that `keep` keeps, by the key set's value; `keep`
/// gives whether the borrow may write, from its value, its origin, the places a write
/// through it may reach and whether the checked tree permits writes through
/// it.
fn key_set_borrows(
    function: &IrFunction,
    keep: impl Fn(IrValueId, &IrOrigin, &CheckedPlaces, Option<bool>) -> Option<bool>,
) -> Result<Vec<(IrValueId, HeldEntries)>, RewriteFailure> {
    let types = &function.analysis.types;
    let key_set = |value: IrValueId| {
        matches!(
            function.values.get(value.index()),
            Some(IrType::Checked(ty)) if types.get(ty.index()) == Some(&CheckedType::KeySet)
        )
    };
    let mut formed = Vec::new();
    for block in &function.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            let IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
                result,
                place,
                writable,
                write_places,
                ..
            }) = instruction
            else {
                continue;
            };
            let place = function
                .analysis
                .places
                .get(place.index())
                .ok_or(RewriteFailure::malformed())?;
            let Some(IrStep::Index { offset, .. }) = place.steps.last() else {
                continue;
            };
            if !key_set(*offset) {
                continue;
            }
            let Some(write) = keep(*result, origin, write_places, *writable) else {
                continue;
            };
            let ty = *function.values.get(result.index()).ok_or(RewriteFailure::malformed())?;
            formed.push((*offset, HeldEntries { write, ty }));
        }
    }
    Ok(formed)
}

/// Whether `region` is an atomic statement or inside one.
fn in_atomic(function: &IrFunction, region: IrRegionId) -> bool {
    let regions = &function.analysis.regions;
    let mut current = Some(region);
    while let Some(described) = current {
        if regions[described.index()].kind == IrRegionKind::Atomic {
            return true;
        }
        current = regions[described.index()].parent;
    }
    false
}

/// What expanding a function's atomic statements gives its layout.
#[derive(Default)]
pub(super) struct Atomics {
    /// Each statement's lock ledger, in statement order.
    pub(super) ledgers: Vec<AtomicLedger>,
    /// Each helper guard's wake callback.
    pub(super) callbacks: Vec<Callback>,
    /// Each borrow of a key set's entries in a held map.
    pub(super) held_entries: HashMap<IrValueId, HeldEntries>,
    /// Each subscript of an entry held alone ([`super::Layout::entry_keys`]).
    pub(super) entry_keys: HashMap<IrValueId, IrAtomicUnit>,
    /// Each borrow of an entry that is only read
    /// ([`super::Layout::read_borrows`]).
    pub(super) read_borrows: HashSet<IrValueId>,
    /// The block that ends each exit whose giving up of a lazily taken
    /// group split its block, by the block its releases are in.
    pub(super) exits: HashMap<IrBlockId, IrBlockId>,
}

/// One lock of the statement: a target's, by the hold that gives its holder
/// root the state, or, where a state's parts have locks of their own, one
/// part's.
struct Target<'a> {
    checked: &'a CheckedTarget,
    unit: IrAtomicUnit,
    written: bool,
    /// The holder's content after the hold: the address of the state.
    state: IrValueId,
    /// How the statement takes a map target.
    table: Option<IrTableTake>,
}

impl Target<'_> {
    /// Whether the target names one entry of a map, which its binding
    /// reaches through an entry step before each use.
    fn entry(&self) -> bool {
        matches!(self.checked.kind, CheckedTargetKind::MapEntry(_))
    }
}

struct Group {
    targets: Vec<usize>,
    flag: Option<IrValueId>,
    /// The record a group of several targets is taken through.
    record: Option<IrRecord>,
}

/// One atomic statement as its expansion reads it.
struct Statement<'a> {
    region: IrRegionId,
    origin: IrOrigin,
    targets: Vec<Target<'a>>,
    /// The objects the statement counted a handle of.
    owned: Vec<IrRootId>,
    /// The locks of the target whose state's parts have their own, with the
    /// place of the first among `groups`: `targets` and `groups` hold one of
    /// each for each of them, beside those of the other targets.
    units: Option<(usize, Units)>,
    groups: Vec<Group>,
    /// The group of each target binding, but for the target of `units`.
    bindings: HashMap<BindingId, usize>,
    ledger: AtomicLedger,
}

impl Statement<'_> {
    fn group(&self, index: usize) -> IrAtomicGroup {
        IrAtomicGroup {
            targets: self.groups[index]
                .targets
                .iter()
                .map(|target| {
                    let target = &self.targets[*target];
                    (target.unit, target.written)
                })
                .collect(),
            record: self.groups[index].record,
        }
    }

    fn reached(&self, roots: &[Root]) -> BTreeSet<usize> {
        let mut reached = roots
            .iter()
            .filter_map(|root| self.bindings.get(&root.binding).copied())
            .collect::<BTreeSet<_>>();
        if let Some((first, units)) = &self.units {
            reached.extend(units.reached(roots).map(|unit| first + unit));
        }
        reached
    }

    /// Whether the group `index` is a part's lock.
    fn part(&self, index: usize) -> bool {
        self.units
            .as_ref()
            .is_some_and(|(first, units)| (*first..first + units.taken.len()).contains(&index))
    }
}

struct Expansion<'f, 'c, 'a> {
    function: &'f mut IrFunction,
    context: &'f LoweringContext<'c>,
    regions: &'f Regions,
    statements: &'f HashMap<&'a NodePath, &'a CheckedStatement>,
    placement: &'f mut Placement,
    /// How many records the function has made so far.
    records: u32,
    callbacks: &'f mut Vec<Callback>,
    held_entries: &'f mut HashMap<IrValueId, HeldEntries>,
    entry_keys: &'f mut HashMap<IrValueId, IrAtomicUnit>,
    read_borrows: &'f mut HashSet<IrValueId>,
    /// The block that ends each exit whose block a group's release split,
    /// by the block its releases are in.
    exits: &'f mut HashMap<IrBlockId, IrBlockId>,
    /// The counted loops the function's range splits outline.
    split: &'f [IrRegionId],
}

/// Where control is while a sequence is written: a block and the place in
/// it where the next instruction goes.
#[derive(Clone, Copy)]
struct Cursor {
    block: IrBlockId,
    at: usize,
}

impl<'a> Expansion<'_, '_, 'a> {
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

    fn origin(&self, region: IrRegionId) -> Result<IrOrigin, RewriteFailure> {
        Ok(IrOrigin {
            node: self.function.analysis.regions[region.index()]
                .node
                .ok_or(RewriteFailure::malformed())?,
            statement: region,
        })
    }

    fn fresh(&mut self, ty: CheckedType) -> Result<IrValueId, RewriteFailure> {
        let ty = IrType::Checked(intern(self.function, ty)?);
        let value = IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
        self.function.values.push(ty);
        Ok(value)
    }

    /// The function's next record, of `kind`.
    fn record(&mut self, kind: IrRecordKind) -> Result<IrRecord, RewriteFailure> {
        let index = self.records;
        self.records = index.checked_add(1).ok_or(RewriteFailure::malformed())?;
        Ok(IrRecord { index, kind })
    }

    fn new_block(&mut self) -> Result<IrBlockId, RewriteFailure> {
        let block = IrBlockId::from_index(self.function.blocks.len()).ok_or(RewriteFailure::malformed())?;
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

    fn insert(&mut self, cursor: &mut Cursor, instruction: IrInstruction, origin: IrOrigin) {
        let block = &mut self.function.blocks[cursor.block.index()];
        block.instructions.insert(cursor.at, instruction);
        block.origins.insert(cursor.at, origin);
        cursor.at += 1;
    }

    fn step(&mut self, cursor: &mut Cursor, step: IrAtomicStep, origin: IrOrigin) {
        self.insert(cursor, IrInstruction::Analysis(IrAnalysisInstruction::Atomic(step)), origin);
    }

    /// Ends the block at `cursor` there: what follows it, its terminator
    /// included, moves to a new block, which the regions from `first` on
    /// that started in the block now start in. The block is left to its
    /// caller to terminate.
    fn split(&mut self, cursor: Cursor, first: IrRegionId) -> Result<IrBlockId, RewriteFailure> {
        let moved = self.new_block()?;
        let block = &mut self.function.blocks[cursor.block.index()];
        let instructions = block.instructions.split_off(cursor.at);
        let origins = block.origins.split_off(cursor.at);
        let terminator = std::mem::replace(&mut block.terminator, IrTerminator::Unreachable);
        let target = &mut self.function.blocks[moved.index()];
        target.instructions = instructions;
        target.origins = origins;
        target.terminator = terminator;
        for region in &mut self.function.analysis.regions[first.index()..] {
            if region.entry == cursor.block {
                region.entry = moved;
            }
        }
        Ok(moved)
    }

    fn terminate(&mut self, block: IrBlockId, terminator: IrTerminator) {
        self.function.blocks[block.index()].terminator = terminator;
    }

    /// Whether `region` is `ancestor` or inside it.
    fn within(&self, mut region: IrRegionId, ancestor: IrRegionId) -> bool {
        loop {
            if region == ancestor {
                return true;
            }
            match self.function.analysis.regions[region.index()].parent {
                Some(parent) => region = parent,
                None => return false,
            }
        }
    }

    /// The last region inside `region`, by creation order.
    fn last_within(&self, region: IrRegionId) -> IrRegionId {
        let mut last = region;
        for index in region.index() + 1..self.function.analysis.regions.len() {
            let Some(id) = IrRegionId::from_index(index) else {
                break;
            };
            if !self.within(id, region) {
                break;
            }
            last = id;
        }
        last
    }

    fn next_region(&self, region: IrRegionId) -> IrRegionId {
        IrRegionId::from_index(self.last_within(region).index() + 1).unwrap_or(region)
    }

    /// The block control is in after the statement `region`, if it can
    /// reach the next statement.
    fn end(&self, region: IrRegionId) -> Result<Option<IrBlockId>, RewriteFailure> {
        let own = &self.regions.own[region.index()];
        let entry = self.function.analysis.regions[region.index()].entry;
        match self.function.analysis.regions[region.index()].kind {
            IrRegionKind::Statement => match self.statement(region)? {
                CheckedStatement::Return { .. }
                | CheckedStatement::Break { .. }
                | CheckedStatement::Continue { .. }
                | CheckedStatement::Give { .. } => Ok(None),
                _ if own.is_empty() => Ok(Some(entry)),
                _ => Err(RewriteFailure::unsupported("blocks of a statement")),
            },
            IrRegionKind::Branch | IrRegionKind::Initializer(_) => match self.statement(region)? {
                CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                    Ok(own.get(arms.len()).copied())
                }
                // A propagation goes on in its `Ok` block.
                CheckedStatement::PropagateLet { .. } => Ok(own.first().copied()),
                _ => Err(RewriteFailure::malformed()),
            },
            IrRegionKind::Loop(_) => Ok(own.get(1).copied()),
            IrRegionKind::CountedLoop(_) => Ok(own.last().copied()),
            IrRegionKind::Atomic | IrRegionKind::Body | IrRegionKind::Arm => {
                Err(RewriteFailure::malformed())
            }
        }
    }

    /// The statement regions inside the atomic statement `region`, in
    /// order.
    fn inner_statements(&self, region: IrRegionId) -> Vec<IrRegionId> {
        (region.index() + 1..=self.last_within(region).index())
            .filter_map(IrRegionId::from_index)
            .filter(|inner| {
                !matches!(
                    self.function.analysis.regions[inner.index()].kind,
                    IrRegionKind::Arm | IrRegionKind::Body
                )
            })
            // A split loop's chunk is a function of its own, in no atomic
            // statement, so what the loop holds takes and enters nothing;
            // the loop itself is a statement of the block, which reaches
            // what its rounds do (`reaches`).
            .filter(|inner| {
                !self
                    .split
                    .iter()
                    .any(|split| split != inner && self.within(*inner, *split))
            })
            .collect()
    }

    /// The places the statement `region` reaches before a statement inside
    /// it can take their locks: those of its own expressions and, where it
    /// is a split loop, of its whole body [SHARE-3, PAR-2].
    fn reaches(&self, region: IrRegionId) -> Result<Vec<Root>, RewriteFailure> {
        let statement = self.statement(region)?;
        let mut roots = Vec::new();
        statement_bindings(statement, &mut roots);
        if self.split.contains(&region) {
            let CheckedStatement::CountedRange { body, .. } = statement else {
                return Err(RewriteFailure::malformed());
            };
            block_bindings(body, &mut roots);
        }
        Ok(roots)
    }

    /// Expands the atomic statement `region` and gives its lock ledger.
    fn atomic(&mut self, region: IrRegionId) -> Result<AtomicLedger, RewriteFailure> {
        let CheckedStatement::Atomic {
            node_path,
            targets,
            guard,
            body,
            ..
        } = self.statement(region)?
        else {
            return Err(RewriteFailure::malformed());
        };
        let origin = self.origin(region)?;
        let entry = self.function.analysis.regions[region.index()].entry;

        // The statement's own instructions before its block: each target's
        // handle and hold, then the guard and its wait.
        let own = self.function.blocks[entry.index()]
            .origins
            .iter()
            .enumerate()
            .filter(|(_, origin)| origin.statement == region)
            .map(|(position, _)| position)
            .collect::<Vec<_>>();
        let first = *own.first().ok_or(RewriteFailure::malformed())?;
        let ledger_site = self
            .context
            .lock_ledger_sources
            .get(node_path)
            .cloned()
            .unwrap_or_else(|| SourceDescription::literal("<unknown site>"));
        let mut holds = Vec::new();
        for position in &own {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Hold {
                root,
                new_content,
                key,
                ..
            }) = &self.function.blocks[entry.index()].instructions[*position]
            {
                holds.push((*position, *root, *new_content, *key));
            }
        }
        if holds.len() != targets.len() {
            return Err(RewriteFailure::malformed());
        }
        let setup_end = holds.last().map_or(first, |(position, ..)| position + 1);
        let wait = match guard {
            Some(_) => own.iter().find_map(|position| {
                match &self.function.blocks[entry.index()].instructions[*position] {
                    IrInstruction::Analysis(IrAnalysisInstruction::Await { guard }) => Some((*position, *guard)),
                    _ => None,
                }
            }),
            None => None,
        };

        let mut statement = Statement {
            region,
            origin,
            targets: Vec::new(),
            owned: targets
                .iter()
                .zip(&holds)
                .filter(|(target, _)| !target.kept_by_place)
                .map(|(_, (_, root, ..))| *root)
                .collect(),
            units: None,
            groups: Vec::new(),
            bindings: HashMap::new(),
            ledger: AtomicLedger::new(ledger_site.clone()),
        };

        let mut guard_roots = Vec::new();
        if let Some(guard) = guard {
            expression_bindings(guard, &mut guard_roots);
        }
        let mut body_roots = Vec::new();
        block_bindings(body, &mut body_roots);
        let guard_site = guard
            .as_deref()
            .and_then(CheckedExpression::carrier)
            .and_then(|path| self.context.lock_ledger_sources.get(path))
            .cloned()
            .unwrap_or_else(|| ledger_site.clone());
        let target_site = |target: &CheckedTarget| {
            self.context
                .target_ledger_sources
                .get(&target.node_path)
                .cloned()
                .unwrap_or_else(|| SourceDescription::literal("<unknown site>"))
        };
        let sites = Sites {
            guard: &guard_site,
            target: &target_site,
        };
        let holds = holds.as_slice();
        let (setup, eager_direct) =
            self.setup(&mut statement, targets, first, holds, &guard_roots, &body_roots, &sites)?;
        let eager = eager_direct.keys().next_back().copied();
        let block = &mut self.function.blocks[entry.index()];
        let (instructions, origins) = setup.into_iter().unzip::<_, _, Vec<_>, Vec<_>>();
        let count = instructions.len();
        let rest = block.instructions.split_off(setup_end);
        let rest_origins = block.origins.split_off(setup_end);
        block.instructions.truncate(first);
        block.origins.truncate(first);
        block.instructions.extend(instructions);
        block.origins.extend(origins);
        block.instructions.extend(rest);
        block.origins.extend(rest_origins);
        let shift = count as isize - (setup_end - first) as isize;
        let wait = wait.map(|(position, guard)| ((position as isize + shift) as usize, guard));
        let mut cursor = Cursor {
            block: entry,
            at: first + count,
        };

        let mut before = Vec::new();
        let body_start = match (guard, wait) {
            (Some(guard), Some((wait, holds_value))) => {
                // The guard's instructions follow the setup up to its wait.
                let block = &mut self.function.blocks[entry.index()];
                let guard_instructions = block
                    .instructions
                    .drain(cursor.at..wait)
                    .zip(block.origins.drain(cursor.at..wait))
                    .collect::<Vec<_>>();
                // The wait itself.
                block.instructions.remove(cursor.at);
                block.origins.remove(cursor.at);
                let proceed_first = IrRegionId::from_index(region.index() + 1).ok_or(RewriteFailure::malformed())?;
                let proceed = self.split(cursor, proceed_first)?;
                let acquire = self.new_block()?;
                before.push(acquire);
                self.terminate(
                    entry,
                    IrTerminator::Jump {
                        target: acquire,
                        arguments: Vec::new(),
                        drops: Vec::new(),
                    },
                );
                let mut at = Cursor {
                    block: acquire,
                    at: 0,
                };
                self.step(&mut at, IrAtomicStep::Begin, origin);
                let mut roots = Vec::new();
                expression_bindings(guard, &mut roots);
                let mut read = statement.reached(&roots);
                let mut direct = eager_direct.clone();
                if read.is_empty() {
                    read.extend(0..statement.groups.len());
                    direct.extend(read.iter().map(|index| (*index, ledger_site.clone())));
                }
                if let Some(last) = read.last().copied().max(eager) {
                    self.take_through(&mut statement, &mut at, last, &direct, true, &mut before)?;
                }
                self.entries(&statement, &mut at, &roots)?;
                let evaluated = Guard {
                    expression: guard,
                    instructions: guard_instructions.clone(),
                    value: holds_value,
                };
                for (instruction, origin) in guard_instructions {
                    self.insert(&mut at, instruction, origin);
                }
                let watch = self.new_block()?;
                // The proceeding block is placed before the watch.
                before.push(proceed);
                before.push(watch);
                self.terminate(
                    at.block,
                    IrTerminator::Match {
                        scrutinee: holds_value,
                        enum_type: IrEnumType::Bool,
                        targets: vec![
                            IrMatchTarget {
                                tag: 1,
                                block: proceed,
                            },
                            IrMatchTarget { tag: 0, block: watch },
                        ],
                    },
                );
                let mut at = Cursor {
                    block: watch,
                    at: 0,
                };
                self.watch(&statement, &mut at, &evaluated, &read, &mut before)?;
                self.terminate(
                    at.block,
                    IrTerminator::Jump {
                        target: acquire,
                        arguments: Vec::new(),
                        drops: Vec::new(),
                    },
                );
                Cursor {
                    block: proceed,
                    at: 0,
                }
            }
            (None, None) => {
                if let Some(last) = eager {
                    self.take_through(&mut statement, &mut cursor, last, &eager_direct, true, &mut before)?;
                }
                cursor
            }
            _ => return Err(RewriteFailure::malformed()),
        };
        statement.ledger.body_entry = Some(body_start.block);
        self.placement.before.entry(region).or_default().extend(before);

        // Each statement of the block first takes the lazy groups it
        // reaches, and each exit gives up every group.
        for inner in self.inner_statements(region) {
            let checked = self.statement(inner)?;
            let roots = self.reaches(inner)?;
            let reached = statement.reached(&roots);
            let mut blocks = Vec::new();
            if let Some(last) = reached.last().copied() {
                let entry = self.function.analysis.regions[inner.index()].entry;
                let body = &self.function.blocks[entry.index()];
                let at = body
                    .origins
                    .iter()
                    .position(|origin| self.within(origin.statement, inner))
                    .ok_or(RewriteFailure::malformed())?;
                let source = checked
                    .ledger_path()
                    .and_then(|path| self.context.lock_ledger_sources.get(path))
                    .cloned()
                    .unwrap_or_else(|| SourceDescription::literal("<unknown site>"));
                let direct: BTreeMap<_, _> =
                    reached.into_iter().map(|group| (group, source.clone())).collect();
                let mut at = Cursor { block: entry, at };
                self.take_lazily_through(&mut statement, &mut at, last, &direct, inner, &mut blocks)?;
                self.entries(&statement, &mut at, &roots)?;
            }
            if (super::contexts::Sites {
                function: self.function,
                regions: self.regions,
                statements: self.statements,
            }).leaves_atomic(inner, region)? {
                // A propagation gives up its groups in its `Err` block, and a
                // `continue` once it has the update it jumps to, so those
                // blocks are placed after the statement's own.
                if matches!(self.function.analysis.regions[inner.index()].kind, IrRegionKind::Branch)
                    || matches!(checked, CheckedStatement::Continue { .. })
                {
                    let mut leaving = Vec::new();
                    self.leave_at_exit(&mut statement, inner, &mut leaving)?;
                    self.placement.after.entry(inner).or_default().extend(leaving);
                } else {
                    self.leave_at_exit(&mut statement, inner, &mut blocks)?;
                }
            }
            self.placement.before.entry(inner).or_default().extend(blocks);
        }

        // The block's end, where it falls through.
        let children = &self.regions.children[region.index()];
        let end = match children.last() {
            Some(last) => self.end(*last)?.map(|block| {
                let body = &self.function.blocks[block.index()];
                let after = body
                    .origins
                    .iter()
                    .rposition(|origin| self.within(origin.statement, region))
                    .map_or(0, |position| position + 1);
                let at = if block == body_start.block {
                    after.max(body_start.at)
                } else {
                    after
                };
                Cursor { block, at }
            }),
            None => Some(body_start),
        };
        if let Some(mut at) = end {
            // The block's own releases come first, as one list.
            let mut blocks = Vec::new();
            let next = self.next_region(region);
            self.leave(&mut statement, &mut at, false, next, &mut blocks)?;
            self.placement.after.entry(region).or_default().extend(blocks);
        }
        self.held_entries(&statement)?;
        Ok(statement.ledger)
    }

    /// The setup of a statement, in lock order: each group's targets, then its
    /// taken word when it is taken lazily. Targets of one type are one group; a
    /// target whose state's parts have locks of their own [SHARE-3] is a group
    /// for each part it takes, in field order, in the place its type has. Gives
    /// also the groups taken before the block runs, each with the site that
    /// takes it.
    #[allow(clippy::too_many_arguments)]
    fn setup(
        &mut self,
        statement: &mut Statement<'a>,
        targets: &'a [CheckedTarget],
        first: usize,
        holds: &[Hold],
        guard_roots: &[Root],
        body_roots: &[Root],
        sites: &Sites<'_>,
    ) -> Result<Setup, RewriteFailure> {
        let origin = statement.origin;
        let entry = self.function.analysis.regions[statement.region.index()].entry;
        let mut apart = None;
        for (index, (target, hold)) in targets.iter().zip(holds).enumerate() {
            let Some(parts) = target.parts.as_deref() else {
                continue;
            };
            let state = crate::lowering::lower_type(self.context.erasure, target.state)
                .map_err(RewriteFailure::Lowering)?;
            // Beside other targets a state without a map has one lock, as each
            // of them does. The one other object a statement may change is the
            // only state that can hold a map [SHARE-2, TYPE-12].
            if targets.len() > 1 && field_maps(self.context.nominals, state).is_empty() {
                continue;
            }
            if apart.is_some() {
                return Err(RewriteFailure::malformed());
            }
            let units = self.units(statement.region, target, parts, state, hold, guard_roots, body_roots)?;
            apart = Some((index, parts, units));
        }

        // Groups in lock order, and which of them are taken before the
        // block runs.
        let mut grouped = BTreeMap::new();
        for (index, target) in targets.iter().enumerate() {
            grouped
                .entry(target.lock_order.clone())
                .or_insert_with(Vec::new)
                .push(index);
        }
        let mut eager_direct = BTreeMap::new();
        let mut group = 0;
        for indexes in grouped.values() {
            if let Some((index, _, units)) = apart.as_ref().filter(|(index, ..)| indexes.contains(index)) {
                if indexes.len() > 1 {
                    return Err(RewriteFailure::malformed());
                }
                for unit in &units.taken {
                    if unit.guard {
                        eager_direct.insert(group, sites.guard.clone());
                    } else if !unit.body {
                        eager_direct.insert(group, (sites.target)(&targets[*index]));
                    }
                    group += 1;
                }
                continue;
            }
            let source = indexes.iter().find_map(|index| {
                let target = &targets[*index];
                // A map entry or key set is taken before the guard.
                if matches!(
                    target.kind,
                    CheckedTargetKind::MapEntry(_) | CheckedTargetKind::MapSet(_)
                ) {
                    Some((sites.target)(target))
                } else if guard_roots.iter().any(|root| root.binding == target.binding) {
                    Some(sites.guard.clone())
                } else if !body_roots.iter().any(|root| root.binding == target.binding) {
                    Some((sites.target)(target))
                } else {
                    None
                }
            });
            if let Some(source) = source {
                eager_direct.insert(group, source);
            }
            group += 1;
        }
        let eager = eager_direct.keys().next_back().copied();

        let mut runs = Vec::with_capacity(holds.len());
        let mut start = first;
        for (position, ..) in holds {
            runs.push(start..position + 1);
            start = position + 1;
        }
        let block = &self.function.blocks[entry.index()];
        let taken = |range: &std::ops::Range<usize>| {
            block.instructions[range.clone()]
                .iter()
                .cloned()
                .zip(block.origins[range.clone()].iter().copied())
                .collect::<Vec<_>>()
        };
        let runs = runs.iter().map(taken).collect::<Vec<_>>();
        let mut setup = vec![(
            IrInstruction::Analysis(IrAnalysisInstruction::Atomic(IrAtomicStep::Begin)),
            origin,
        )];
        for indexes in grouped.into_values() {
            if let Some((index, parts, units)) = apart.take_if(|(index, ..)| indexes.contains(index)) {
                setup.extend(runs[index].iter().cloned());
                self.unit_groups(statement, &targets[index], parts, units, &holds[index], targets.len() > 1, eager, &mut setup)?;
                continue;
            }
            let names = indexes
                .iter()
                .map(|index| targets[*index].ledger_name.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            statement
                .ledger
                .push_group(names, targets[indexes[0]].ledger_state.clone());
            let group = statement.groups.len();
            let grouped = indexes.len() > 1;
            let mut members = Vec::with_capacity(indexes.len());
            for index in indexes {
                setup.extend(runs[index].iter().cloned());
                statement.bindings.insert(targets[index].binding, group);
                // A map target reads its table from the state and numbers
                // its records beside the hold.
                let target = &targets[index];
                let (_, root, state, key) = holds[index];
                let unit = IrAtomicUnit { root, map: None };
                let in_guard = guard_roots.iter().any(|root| root.binding == target.binding);
                let read = target.reads && !in_guard;
                let take = match &target.kind {
                    CheckedTargetKind::Object => None,
                    CheckedTargetKind::MapEntry(_) if !grouped => Some(IrTableTake::Entry {
                        record: self.record(IrRecordKind::TableEntry)?,
                        key: key.ok_or(RewriteFailure::malformed())?,
                        read,
                        // A guard keeps the entry's reservation until its
                        // watch is entered.
                        inserts: target.inserts || in_guard,
                        stable_absence: targets.len() > 1,
                    }),
                    kind => {
                        let record = self.record(IrRecordKind::TableHold)?;
                        let (whole, key, set) = match kind {
                            CheckedTargetKind::MapWhole => (true, None, None),
                            CheckedTargetKind::MapEntry(_) => (false, Some(key.ok_or(RewriteFailure::malformed())?), None),
                            CheckedTargetKind::MapSet(_) => (false, None, Some(key.ok_or(RewriteFailure::malformed())?)),
                            CheckedTargetKind::Object => return Err(RewriteFailure::malformed()),
                        };
                        Some(IrTableTake::Hold {
                            record,
                            whole,
                            key,
                            set,
                            read,
                        })
                    }
                };
                if let Some(take) = &take {
                    setup.push((
                        IrInstruction::Analysis(IrAnalysisInstruction::Atomic(IrAtomicStep::Table {
                            unit,
                            take: take.clone(),
                        })),
                        origin,
                    ));
                }
                members.push(statement.targets.len());
                statement.targets.push(Target {
                    checked: target,
                    unit,
                    written: !target.reads,
                    state,
                    table: take,
                });
            }
            let flag = self.group_flag(eager, group, &mut setup, origin)?;
            // A function numbers its records in statement order: a group's
            // after its targets' and its taken word.
            let record = if grouped {
                let count = u32::try_from(members.len()).map_err(|_| RewriteFailure::malformed())?;
                Some(self.record(IrRecordKind::AtomicGroup { count })?)
            } else {
                None
            };
            statement.groups.push(Group {
                targets: members,
                flag,
                record,
            });
        }
        Ok((setup, eager_direct))
    }

    /// The taken word of the group `group`, made in `setup`, unless the group
    /// is taken before the block runs, as each is through `eager`.
    fn group_flag(
        &mut self,
        eager: Option<usize>,
        group: usize,
        setup: &mut Vec<(IrInstruction, IrOrigin)>,
        origin: IrOrigin,
    ) -> Result<Option<IrValueId>, RewriteFailure> {
        if eager.is_some_and(|last| group <= last) {
            return Ok(None);
        }
        let flag = self.fresh(CheckedType::Integer(IntegerType::U64))?;
        setup.push((
            IrInstruction::Analysis(IrAnalysisInstruction::Atomic(IrAtomicStep::Flag { result: flag })),
            origin,
        ));
        Ok(Some(flag))
    }

    /// The locks the statement `region` takes for the parts of the state
    /// `target` names, of type `state` [SHARE-3].
    #[allow(clippy::too_many_arguments)]
    fn units(
        &self,
        region: IrRegionId,
        target: &CheckedTarget,
        parts: &CheckedStateParts,
        state: IrType,
        hold: &Hold,
        guard_roots: &[Root],
        body_roots: &[Root],
    ) -> Result<Units, RewriteFailure> {
        let (_, root, _, None) = *hold else {
            return Err(RewriteFailure::malformed());
        };
        // A split loop runs in functions of its own, which find no entry
        // through the statement's lock of it.
        let mut split = false;
        for inner in self.split.iter().filter(|inner| self.within(**inner, region)) {
            split |= self.reaches(*inner)?.iter().any(|root| root.binding == target.binding);
        }
        let functions = self.context.checked_functions;
        let reserve = |function: FunctionId| {
            functions
                .get(function.0 as usize)
                .is_some_and(|function| function.body.is_none() && function.symbol == crate::library::MAP_RESERVE_RELEASE)
        };
        let mut written_with = Vec::new();
        loop {
            let units = Units::of(
                self.context.nominals,
                state,
                target,
                parts,
                &Reaches {
                    guard: guard_roots,
                    body: body_roots,
                    whole: split,
                    written_with: &written_with,
                    reserve: &reserve,
                },
            );
            let more = self.written_with(region, root, &units)?;
            if more.is_empty() {
                return Ok(units);
            }
            written_with.extend(more);
        }
    }

    /// Adds to `setup` and to the statement a group for each of `units`, the
    /// locks of the parts of `target`'s state, in the order they are taken:
    /// each part's table, where it is a map, then its taken word when it is
    /// taken lazily. `beside` says whether the statement has other targets.
    #[allow(clippy::too_many_arguments)]
    fn unit_groups(
        &mut self,
        statement: &mut Statement<'a>,
        target: &'a CheckedTarget,
        parts: &CheckedStateParts,
        units: Units,
        hold: &Hold,
        beside: bool,
        eager: Option<usize>,
        setup: &mut Vec<(IrInstruction, IrOrigin)>,
    ) -> Result<(), RewriteFailure> {
        let origin = statement.origin;
        let (_, root, state, _) = *hold;
        let first = statement.groups.len();
        let several = beside || units.taken.len() > 1;
        for unit in &units.taken {
            let named = IrAtomicUnit { root, map: unit.map };
            statement
                .ledger
                .push_group(unit_name(target, parts, unit), unit_mode(target, parts, unit));
            let mut table = None;
            if unit.map.is_some() {
                // A guard takes its locks to write: it keeps what it read
                // until its watch is entered.
                let read = !unit.written && !unit.guard;
                let take = match unit.key {
                    Some(key) => IrTableTake::Entry {
                        record: self.record(IrRecordKind::TableEntry)?,
                        key: self.held_key(key, setup, origin)?,
                        read,
                        inserts: unit.inserts || unit.guard,
                        stable_absence: several,
                    },
                    None => IrTableTake::Hold {
                        record: self.record(IrRecordKind::TableHold)?,
                        whole: true,
                        key: None,
                        set: None,
                        read,
                    },
                };
                setup.push((
                    IrInstruction::Analysis(IrAnalysisInstruction::Atomic(IrAtomicStep::Table {
                        unit: named,
                        take: take.clone(),
                    })),
                    origin,
                ));
                table = Some(take);
            }
            let flag = self.group_flag(eager, statement.groups.len(), setup, origin)?;
            statement.groups.push(Group {
                targets: vec![statement.targets.len()],
                flag,
                record: None,
            });
            statement.targets.push(Target {
                checked: target,
                unit: named,
                written: unit.written,
                state,
                table,
            });
        }
        self.name_entries(root, &units);
        self.note_read_borrows(statement.region, root, &units)?;
        statement.units = Some((first, units));
        Ok(())
    }

    /// The bytes the reference `key` names, read in `setup`.
    fn held_key(
        &mut self,
        key: BindingId,
        setup: &mut Vec<(IrInstruction, IrOrigin)>,
        origin: IrOrigin,
    ) -> Result<IrValueId, RewriteFailure> {
        let root = self
            .function
            .analysis
            .roots
            .iter()
            .position(|root| root.key == IrRootKey::Holder(key))
            .and_then(IrRootId::from_index)
            .ok_or(RewriteFailure::malformed())?;
        let place = whole_place(self.function, root)?;
        let ty = self.function.analysis.roots[root.index()].ty;
        let result = IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
        self.function.values.push(IrType::Checked(ty));
        setup.push((
            IrInstruction::Analysis(IrAnalysisInstruction::Read {
                result,
                place,
                in_place: false,
            }),
            origin,
        ));
        Ok(result)
    }

    /// Notes the subscripts, below the state `root` holds, of each map held
    /// by one entry: every one of them names that entry.
    fn name_entries(&mut self, root: IrRootId, units: &Units) {
        for place in &self.function.analysis.places {
            let Some((map, offset, _)) = selected_entry(place, root, units) else {
                continue;
            };
            if units.of_map(map).is_some_and(|unit| unit.key.is_some()) {
                self.entry_keys.insert(
                    offset,
                    IrAtomicUnit {
                        root,
                        map: Some(map),
                    },
                );
            }
        }
    }

    /// The writable borrows of map entries in the statement `region`, each
    /// with the maps of the state at `root` it may name an entry of, and
    /// whether it may name something else.
    fn entry_borrows(
        &self,
        region: IrRegionId,
        root: IrRootId,
        units: &Units,
    ) -> Result<Vec<(IrValueId, BTreeSet<u32>, bool)>, RewriteFailure> {
        let types = &self.function.analysis.types;
        let mut borrows = Vec::new();
        for block in &self.function.blocks {
            for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
                let IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
                    result,
                    place,
                    writable: Some(true),
                    write_places,
                    ..
                }) = instruction
                else {
                    continue;
                };
                let place = self
                    .function
                    .analysis
                    .places
                    .get(place.index())
                    .ok_or(RewriteFailure::malformed())?;
                let Some(IrStep::Index { offset, .. }) = place.steps.last() else {
                    continue;
                };
                // A map is subscripted by a key's bytes or a key set, and
                // every other run by a position.
                let keyed = matches!(
                    self.function.values.get(offset.index()),
                    Some(IrType::Checked(ty)) if matches!(
                        types.get(ty.index()),
                        Some(CheckedType::KeySet | CheckedType::Integer(IntegerType::U8))
                    )
                );
                if !keyed || !self.within(origin.statement, region) {
                    continue;
                }
                let mut maps = BTreeSet::new();
                let mut other = false;
                if let Some((map, _, true)) = selected_entry(place, root, units) {
                    maps.insert(map);
                } else if write_places.is_empty() {
                    maps.extend(units.taken.iter().filter_map(|unit| unit.map));
                    other = true;
                } else {
                    for place in write_places.list(CheckedPlaceListing::HandOver) {
                        let fields = place
                            .path
                            .iter()
                            .map_while(|step| match step {
                                CheckedResolvedStep::Field(field) => Some(*field),
                                _ => None,
                            })
                            .collect::<Vec<_>>();
                        match units.map(&fields) {
                            // An entry of a map inside an entry is in a map
                            // no other statement reaches at the same time.
                            Some(map)
                                if place.root == CheckedPlaceRoot::Binding(units.binding())
                                    && place.path.len() == fields.len() + 1 =>
                            {
                                maps.insert(map);
                            }
                            _ => other = true,
                        }
                    }
                }
                borrows.push((*result, maps, other));
            }
        }
        Ok(borrows)
    }

    /// The maps the statement only reads that some reference may name an
    /// entry of where it may also name one it may create.
    fn written_with(&self, region: IrRegionId, root: IrRootId, units: &Units) -> Result<Vec<u32>, RewriteFailure> {
        let written = |map: &u32| units.of_map(*map).is_some_and(|unit| unit.written);
        let mut found = BTreeSet::new();
        for (_, maps, other) in self.entry_borrows(region, root, units)? {
            if other || maps.iter().any(written) {
                found.extend(maps.into_iter().filter(|map| units.of_map(*map).is_some() && !written(map)));
            }
        }
        Ok(found.into_iter().collect())
    }

    /// Notes the borrows of entries of the maps the statement only reads.
    fn note_read_borrows(&mut self, region: IrRegionId, root: IrRootId, units: &Units) -> Result<(), RewriteFailure> {
        for (borrow, maps, _) in self.entry_borrows(region, root, units)? {
            if maps
                .iter()
                .any(|map| units.of_map(*map).is_some_and(|unit| !unit.written))
            {
                self.read_borrows.insert(borrow);
            }
        }
        Ok(())
    }

    /// [SHARE-2] notes each borrow in `statement`'s block of the entries a
    /// key set names in a map the statement holds whole. The borrow reaches
    /// the map through a target's binding or an alias of it [REF-1]; it may
    /// write where the checked tree permits writes and no place it may write
    /// is rooted at a target the statement only reads.
    fn held_entries(&mut self, statement: &Statement<'_>) -> Result<(), RewriteFailure> {
        let region = statement.region;
        let formed = key_set_borrows(self.function, |result, origin, write_places, writable| {
            if !self.within(origin.statement, region) {
                return None;
            }
            if statement.units.is_some() {
                return Some(writable == Some(true) && !self.read_borrows.contains(&result));
            }
            let read_only = |root: BindingId| {
                statement
                    .targets
                    .iter()
                    .any(|target| target.checked.reads && target.checked.binding == root)
            };
            Some(
                writable == Some(true)
                    && write_places.roots().into_iter().all(|root| match root {
                        CheckedPlaceRoot::Binding(root) => !read_only(root),
                        CheckedPlaceRoot::Constant(_) => true,
                    }),
            )
        })?;
        self.held_entries.extend(formed);
        Ok(())
    }

    /// Gives up every group before the exit `inner` leaves the statement: a
    /// return, a loop exit, a value initializer's `give` or a propagation's
    /// `Err` block, after its value and the places of its releases, ahead
    /// of a return's join.
    fn leave_at_exit(
        &mut self,
        statement: &mut Statement<'_>,
        inner: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        let propagates = matches!(
            self.function.analysis.regions[inner.index()].kind,
            IrRegionKind::Branch
        );
        // A take before the statement moved its start with it.
        let block = if propagates {
            match self.regions.own[inner.index()].as_slice() {
                [_, error] => *error,
                _ => return Err(RewriteFailure::malformed()),
            }
        } else {
            self.function.analysis.regions[inner.index()].entry
        };
        let body = &self.function.blocks[block.index()];
        if !matches!(body.terminator, IrTerminator::Return { .. } | IrTerminator::Jump { .. }) {
            return Err(RewriteFailure::malformed());
        }
        let at = body
            .instructions
            .iter()
            .zip(&body.origins)
            .position(|(instruction, origin)| {
                origin.statement == inner
                    && matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::ContextJoin { .. })
                    )
            })
            .unwrap_or(body.instructions.len());
        let mut cursor = Cursor { block, at };
        let next = self.next_region(inner);
        self.leave(statement, &mut cursor, false, next, blocks)?;
        // A lazily taken group's test split the block: the releases stay
        // before it and their edge ends the block it went on in.
        if cursor.block != block {
            self.exits.insert(block, cursor.block);
        }
        Ok(())
    }

    /// Gives up every group, last first, ends the snapshot and releases the
    /// objects the statement counted, from `at` on.
    fn leave(
        &mut self,
        statement: &mut Statement<'_>,
        at: &mut Cursor,
        watched: bool,
        next: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        statement.ledger.exits.insert(at.block);
        self.release_groups(statement, at, watched, next, blocks)?;
        if !statement.owned.is_empty() {
            self.step(
                at,
                IrAtomicStep::Drops {
                    targets: statement.owned.clone(),
                },
                statement.origin,
            );
        }
        Ok(())
    }

    /// Gives up every group, last first, and ends the snapshot, from `at` on;
    /// `watched` after a false guard, when the statement wrote nothing.
    fn release_groups(
        &mut self,
        statement: &Statement<'_>,
        at: &mut Cursor,
        watched: bool,
        next: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        let origin = statement.origin;
        for index in (0..statement.groups.len()).rev() {
            let group = statement.group(index);
            match statement.groups[index].flag {
                Some(flag) => {
                    let (work, done) = self.flag_test(at, flag, false, origin, next, blocks)?;
                    let mut work = Cursor { block: work, at: 0 };
                    self.step(&mut work, IrAtomicStep::Release { group, watched }, origin);
                    self.step(&mut work, IrAtomicStep::Mark { flag, taken: false }, origin);
                    self.terminate(
                        work.block,
                        IrTerminator::Jump {
                            target: done,
                            arguments: Vec::new(),
                            drops: Vec::new(),
                        },
                    );
                    *at = Cursor { block: done, at: 0 };
                }
                None => self.step(at, IrAtomicStep::Release { group, watched }, origin),
            }
        }
        self.step(at, IrAtomicStep::End, origin);
        Ok(())
    }

    /// Tests the taken word `flag` at `at`: control continues in a new
    /// block for the work when the group is untaken (`take`) or taken
    /// (otherwise), and both meet in a second new block holding what
    /// followed `at`.
    fn flag_test(
        &mut self,
        at: &mut Cursor,
        flag: IrValueId,
        take: bool,
        origin: IrOrigin,
        next: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(IrBlockId, IrBlockId), RewriteFailure> {
        let untaken = self.fresh(CheckedType::Bool)?;
        self.step(at, IrAtomicStep::Untaken { result: untaken, flag }, origin);
        let work = self.new_block()?;
        let done = self.split(*at, next)?;
        // The work block is placed before the one after.
        blocks.push(work);
        blocks.push(done);
        self.terminate(
            at.block,
            IrTerminator::Match {
                scrutinee: untaken,
                enum_type: IrEnumType::Bool,
                targets: vec![
                    IrMatchTarget {
                        tag: 1,
                        block: if take { work } else { done },
                    },
                    IrMatchTarget {
                        tag: 0,
                        block: if take { done } else { work },
                    },
                ],
            },
        );
        Ok((work, done))
    }

    /// Takes every group through `last` before the block runs, each lazy
    /// one behind its taken word.
    fn take_through(
        &mut self,
        statement: &mut Statement<'_>,
        at: &mut Cursor,
        last: usize,
        direct: &BTreeMap<usize, SourceDescription>,
        before_guard: bool,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        let next = IrRegionId::from_index(statement.region.index() + 1).ok_or(RewriteFailure::malformed())?;
        self.take_groups(statement, at, last, direct, before_guard, false, next, blocks)
    }

    /// Takes the lazy groups through `last` before the statement `inner`.
    fn take_lazily_through(
        &mut self,
        statement: &mut Statement<'_>,
        at: &mut Cursor,
        last: usize,
        direct: &BTreeMap<usize, SourceDescription>,
        inner: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        self.take_groups(statement, at, last, direct, false, true, inner, blocks)
    }

    #[allow(clippy::too_many_arguments)]
    fn take_groups(
        &mut self,
        statement: &mut Statement<'_>,
        at: &mut Cursor,
        last: usize,
        direct: &BTreeMap<usize, SourceDescription>,
        before_guard: bool,
        in_block: bool,
        next: IrRegionId,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        let origin = statement.origin;
        for index in 0..=last.min(statement.groups.len().saturating_sub(1)) {
            let flag = statement.groups[index].flag;
            // An eager group is already held in the block.
            if flag.is_none() && in_block {
                continue;
            }
            statement
                .ledger
                .request(index, at.block, direct, before_guard);
            let group = statement.group(index);
            let take = IrAtomicStep::Take {
                group,
                first: index == 0,
            };
            match flag {
                Some(flag) => {
                    let (work, done) = self.flag_test(at, flag, true, origin, next, blocks)?;
                    let mut work = Cursor { block: work, at: 0 };
                    self.step(&mut work, take, origin);
                    self.step(&mut work, IrAtomicStep::Mark { flag, taken: true }, origin);
                    self.terminate(
                        work.block,
                        IrTerminator::Jump {
                            target: done,
                            arguments: Vec::new(),
                            drops: Vec::new(),
                        },
                    );
                    *at = Cursor { block: done, at: 0 };
                }
                None => self.step(at, take, origin),
            }
        }
        Ok(())
    }

    /// [SHARE-2] the entry step that gives a map entry target's binding the
    /// address of its entry, at `at`, for each time `roots`, the places a
    /// statement or guard reaches, name it.
    fn entries(&mut self, statement: &Statement<'_>, at: &mut Cursor, roots: &[Root]) -> Result<(), RewriteFailure> {
        for root in roots {
            let Some(target) = statement
                .targets
                .iter()
                .find(|target| target.checked.binding == root.binding && target.entry())
            else {
                continue;
            };
            let root = target.unit.root;
            let ty = self.function.analysis.roots[root.index()].ty;
            let result = IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
            self.function.values.push(IrType::Checked(ty));
            self.step(
                at,
                IrAtomicStep::Entry { root, result },
                statement.origin,
            );
        }
        Ok(())
    }

    /// The watch a false guard registers before it parks: a statement's one
    /// object watched at once; or the objects of each group in `read`
    /// entered in a watch record, every group given up, and then the park.
    fn watch(
        &mut self,
        statement: &Statement<'_>,
        at: &mut Cursor,
        guard: &Guard<'_>,
        read: &BTreeSet<usize>,
        blocks: &mut Vec<IrBlockId>,
    ) -> Result<(), RewriteFailure> {
        let site = self
            .function
            .analysis
            .nodes
            .get(statement.origin.node.index())
            .and_then(|path| self.context.wait_report_sources.get(path))
            .cloned()
            .unwrap_or_else(|| {
                SourceDescription::literal("waits for the guard of an atomic statement (source unavailable)")
            });
        if let [target @ Target { table: None, .. }] = statement.targets.as_slice() {
            let test = self.wake_test(statement, target, at, guard)?;
            self.step(
                at,
                IrAtomicStep::Watch {
                    target: target.unit,
                    test,
                    site,
                    record: None,
                },
                statement.origin,
            );
            return Ok(());
        }
        let record = self.record(IrRecordKind::Watch)?;
        self.step(at, IrAtomicStep::WatchBegin { record }, statement.origin);
        let parts = read.iter().filter(|index| statement.part(**index)).count();
        for index in read {
            for member in &statement.groups[*index].targets {
                let target = &statement.targets[*member];
                // A map's watch tests nothing of its own, and a test of the
                // object's reads only what its own lock covers.
                let test = match target.table {
                    Some(_) => None,
                    None if statement.part(*index) && parts > 1 => None,
                    None => self.wake_test(statement, target, at, guard)?,
                };
                self.step(
                    at,
                    IrAtomicStep::Watch {
                        target: target.unit,
                        test,
                        site: site.clone(),
                        record: Some(record),
                    },
                    statement.origin,
                );
            }
        }
        let next = IrRegionId::from_index(statement.region.index() + 1).ok_or(RewriteFailure::malformed())?;
        self.release_groups(statement, at, true, next, blocks)?;
        self.step(at, IrAtomicStep::WatchPark { record, site }, statement.origin);
        Ok(())
    }

    /// The wake test a write of `target`'s state checks for `guard`, its
    /// values evaluated at `at`: a test of the state's scalars, or else, for
    /// a guard that calls a helper, the guard itself, outlined into a
    /// callback.
    fn wake_test(
        &mut self,
        statement: &Statement<'_>,
        target: &Target<'_>,
        at: &mut Cursor,
        guard: &Guard<'_>,
    ) -> Result<Option<IrWakeTest>, RewriteFailure> {
        let targets = statement
            .targets
            .iter()
            .map(|target| target.checked.binding)
            .collect::<Vec<_>>();
        let scope = Scope {
            function: &*self.function,
            context: self.context,
        };
        let condition = guard_condition(&scope, guard.expression, target.checked.binding, &targets)
            .map_err(RewriteFailure::Lowering)?;
        if matches!(condition, Condition::True) {
            let Some(captures) = callback_captures(&scope, guard.expression, target.checked.binding, &targets)
            else {
                return Ok(None);
            };
            return self.callback(statement, target, at, guard, captures).map(Some);
        }
        let mut test = IrWakeTest {
            values: vec![target.state],
            atoms: Vec::new(),
            program: Vec::new(),
            callback: None,
        };
        self.wake_program(&condition, target.unit.root, target.state, &mut test, at, statement.origin)?;
        Ok(Some(test))
    }

    /// The test that calls `guard`'s callback, which takes the state, then
    /// each of `captures`, a local and its type, read at `at`.
    fn callback(
        &mut self,
        statement: &Statement<'_>,
        target: &Target<'_>,
        at: &mut Cursor,
        guard: &Guard<'_>,
        captures: Vec<(BindingId, IrType)>,
    ) -> Result<IrWakeTest, RewriteFailure> {
        let mut values = vec![target.state];
        let mut locals = Vec::with_capacity(captures.len());
        for (binding, ty) in captures {
            let root = self
                .function
                .analysis
                .roots
                .iter()
                .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
                .and_then(IrRootId::from_index)
                .ok_or(RewriteFailure::malformed())?;
            let place = whole_place(self.function, root)?;
            let result = IrValueId::from_index(self.function.values.len()).ok_or(RewriteFailure::malformed())?;
            let checked = self.function.analysis.roots[root.index()].ty;
            self.function.values.push(IrType::Checked(checked));
            self.insert(
                at,
                IrInstruction::Analysis(IrAnalysisInstruction::Read {
                    result,
                    place,
                    in_place: false,
                }),
                statement.origin,
            );
            values.push(result);
            locals.push((root, ty));
        }
        let callback = outline(
            self.function,
            &guard.instructions,
            guard.value,
            target.unit.root,
            locals,
            statement.origin,
        )?;
        let number = u32::try_from(self.callbacks.len()).map_err(|_| RewriteFailure::malformed())?;
        self.callbacks.push(callback);
        Ok(IrWakeTest {
            values,
            atoms: Vec::new(),
            program: Vec::new(),
            callback: Some(number),
        })
    }

    /// Appends `condition`'s atoms, values and postfix codes to `test`,
    /// evaluating each value at `at`, left to right: an atom's field before
    /// its operand, and a connective's code after each of its parts but the
    /// first.
    fn wake_program(
        &mut self,
        condition: &Condition<'_>,
        root: IrRootId,
        state: IrValueId,
        test: &mut IrWakeTest,
        at: &mut Cursor,
        origin: IrOrigin,
    ) -> Result<(), RewriteFailure> {
        match condition {
            Condition::True => Err(RewriteFailure::malformed()),
            Condition::Atom(atom) => {
                let field = self.wake_field(root, state, &atom.field, test, at, origin)?;
                let operand = match &atom.operand {
                    Operand::Field(other) => {
                        IrWakeOperand::Field(self.wake_field(root, state, other, test, at, origin)?)
                    }
                    Operand::Value(value) => {
                        let value = self.captured(value, at, origin)?;
                        test.values.push(value);
                        IrWakeOperand::Value(test.values.len() - 1)
                    }
                    Operand::False => {
                        let value = self.fresh(CheckedType::Bool)?;
                        self.insert(
                            at,
                            IrInstruction::Define {
                                result: value,
                                ty: self.function.values[value.index()],
                                operation: IrOperation::Constant(IrConstant::Bool(false)),
                            },
                            origin,
                        );
                        test.values.push(value);
                        IrWakeOperand::Value(test.values.len() - 1)
                    }
                };
                let index = u8::try_from(test.atoms.len()).map_err(|_| RewriteFailure::malformed())?;
                test.atoms.push(IrWakeAtom {
                    field,
                    comparison: atom.comparison,
                    operand,
                });
                test.program.push(IrWakeCode::Atom(index));
                Ok(())
            }
            Condition::And(parts) | Condition::Or(parts) => {
                let code = if matches!(condition, Condition::And(_)) {
                    IrWakeCode::And
                } else {
                    IrWakeCode::Or
                };
                for (index, part) in parts.iter().enumerate() {
                    self.wake_program(part, root, state, test, at, origin)?;
                    if index > 0 {
                        test.program.push(code);
                    }
                }
                Ok(())
            }
        }
    }

    /// The value of `test` addressing the scalar `path` selects in the
    /// state the holder `root` names, `state` itself for the empty path: the
    /// field's address, borrowed at `at` through the holder's referent and
    /// then each field of the path.
    fn wake_field(
        &mut self,
        root: IrRootId,
        state: IrValueId,
        path: &[u32],
        test: &mut IrWakeTest,
        at: &mut Cursor,
        origin: IrOrigin,
    ) -> Result<usize, RewriteFailure> {
        if path.is_empty() {
            test.values.push(state);
            return Ok(test.values.len() - 1);
        }
        let possible_roots = self
            .function
            .analysis
            .places
            .iter()
            .find(|place| place.base == root && place.steps.first() == Some(&IrStep::Referent))
            .map_or_else(|| vec![root], |place| place.possible_roots.clone());
        let places = &mut self.function.analysis.places;
        places.push(IrPlace {
            base: root,
            steps: std::iter::once(IrStep::Referent)
                .chain(path.iter().map(|field| IrStep::Field(*field)))
                .collect(),
            possible_roots,
        });
        let place = IrPlaceId::from_index(places.len() - 1).ok_or(RewriteFailure::malformed())?;
        let result = self.fresh(CheckedType::Unit)?;
        self.insert(
            at,
            IrInstruction::Analysis(IrAnalysisInstruction::Borrow {
                result,
                place,
                in_place: false,
                mode: CheckedMode::Reference,
                reads_place: false,
                writable: Some(false),
                write_places: CheckedPlaces::default(),
            }),
            origin,
        );
        test.values.push(result);
        Ok(test.values.len() - 1)
    }

    /// A constant or a captured local a wake test compares against,
    /// evaluated at `at`: the constant defined there, or the local read
    /// whole.
    fn captured(
        &mut self,
        expression: &CheckedExpression,
        at: &mut Cursor,
        origin: IrOrigin,
    ) -> Result<IrValueId, RewriteFailure> {
        match expression {
            CheckedExpression::Constant(value) | CheckedExpression::NamedConstant { value, .. } => {
                let constant = match *value {
                    CheckedValue::Bool(value) => IrConstant::Bool(value),
                    CheckedValue::Integer { ty, bits } => IrConstant::Integer {
                        ty: IrType::Checked(intern(self.function, CheckedType::Integer(ty))?),
                        bits,
                    },
                    _ => return Err(RewriteFailure::malformed()),
                };
                let result = self.fresh(value.ty())?;
                self.insert(
                    at,
                    IrInstruction::Define {
                        result,
                        ty: self.function.values[result.index()],
                        operation: IrOperation::Constant(constant),
                    },
                    origin,
                );
                Ok(result)
            }
            CheckedExpression::Binding { binding, ty, .. } => {
                let root = self
                    .function
                    .analysis
                    .roots
                    .iter()
                    .position(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(*binding)))
                    .and_then(IrRootId::from_index)
                    .ok_or(RewriteFailure::malformed())?;
                let place = whole_place(self.function, root)?;
                let result = self.fresh(*ty)?;
                self.insert(
                    at,
                    IrInstruction::Analysis(IrAnalysisInstruction::Read {
                    result,
                    place,
                    in_place: false,
                }),
                    origin,
                );
                Ok(result)
            }
            _ => Err(RewriteFailure::unsupported("a wake test of a constructed value")),
        }
    }
}

/// The instructions a statement's expansion starts with, and the groups it
/// takes before its block runs, each with the site that takes it.
type Setup = (Vec<(IrInstruction, IrOrigin)>, BTreeMap<usize, SourceDescription>);

/// A target's hold: its place in its block, the root it gives the state, the
/// state and the target's key or key set.
type Hold = (usize, IrRootId, IrValueId, Option<IrValueId>);

/// The ledger's sites of a statement's guard and of each target.
struct Sites<'s> {
    guard: &'s SourceDescription,
    target: &'s dyn Fn(&CheckedTarget) -> SourceDescription,
}

/// The map of the state at `root` that `place` selects an entry of, with the
/// subscript's offset and whether the entry is all it selects.
fn selected_entry(place: &IrPlace, root: IrRootId, units: &Units) -> Option<(u32, IrValueId, bool)> {
    let (IrStep::Referent, steps) = place.steps.split_first()? else {
        return None;
    };
    let fields = steps
        .iter()
        .map_while(|step| match step {
            IrStep::Field(field) => Some(*field),
            _ => None,
        })
        .collect::<Vec<_>>();
    let Some(IrStep::Index { offset, .. }) = steps.get(fields.len()) else {
        return None;
    };
    if place.base != root {
        return None;
    }
    Some((units.map(&fields)?, *offset, steps.len() == fields.len() + 1))
}

/// The lock ledger's name of a part's lock: the target's own for the one lock
/// of a state that holds no map.
fn unit_name(target: &CheckedTarget, parts: &CheckedStateParts, unit: &Unit) -> String {
    if parts.maps.is_empty() {
        return target.ledger_name.clone();
    }
    let path = unit
        .map
        .and_then(|map| parts.maps.get(map as usize))
        .map_or("", String::as_str);
    format!("{}^{path}", target.ledger_name)
}

/// What the lock ledger says of a part's lock: what it covers and how it is
/// taken.
fn unit_mode(target: &CheckedTarget, parts: &CheckedStateParts, unit: &Unit) -> String {
    if parts.maps.is_empty() {
        return target.ledger_state.clone();
    }
    let covers = match (unit.map, unit.key) {
        (None, _) => format!("{} but its maps", target.ledger_state),
        (Some(_), None) => "whole map".to_owned(),
        (Some(_), Some(_)) => "one entry".to_owned(),
    };
    let mode = match (unit.written, unit.inserts) {
        (false, _) => "read",
        (true, false) => "written in place",
        (true, true) => "written",
    };
    format!("{covers}, {mode}")
}

/// A statement's guard: its expression, the instructions that evaluate it
/// and the value they give.
struct Guard<'a> {
    expression: &'a CheckedExpression,
    instructions: Vec<(IrInstruction, IrOrigin)>,
    value: IrValueId,
}

/// What the wake-test derivation reads of a function in the expanded phase.
struct Scope<'f, 'c> {
    function: &'f IrFunction,
    context: &'f LoweringContext<'c>,
}

impl<'c> WakeScope<'c> for Scope<'_, 'c> {
    fn lowered(&self, ty: CheckedType) -> Result<IrType, crate::LoweringFailure> {
        crate::lowering::lower_type(self.context.erasure, ty)
    }

    fn wake_nominals(&self) -> &'c [crate::IrNominal] {
        self.context.nominals
    }

    fn wake_functions(&self) -> &'c [CheckedFunction] {
        self.context.checked_functions
    }

    fn captured_scalar(&self, binding: BindingId, ty: IrType) -> Result<bool, crate::LoweringFailure> {
        let roots = &self.function.analysis.roots;
        if roots.iter().any(|root| root.key == IrRootKey::Holder(binding)) {
            return Ok(false);
        }
        let Some(root) = roots
            .iter()
            .find(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        else {
            return Ok(false);
        };
        let checked = self
            .function
            .analysis
            .types
            .get(root.ty.index())
            .copied()
            .ok_or(crate::LoweringFailure::InvalidCheckedProgram)?;
        Ok(self.lowered(checked)? == ty)
    }

    fn captured_type(&self, binding: BindingId) -> Result<Option<IrType>, crate::LoweringFailure> {
        let roots = &self.function.analysis.roots;
        // A reference variable holds an address, which no wake reads.
        if roots.iter().any(|root| root.key == IrRootKey::Holder(binding)) {
            return Ok(None);
        }
        let Some(root) = roots
            .iter()
            .find(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
        else {
            return Ok(None);
        };
        let checked = self
            .function
            .analysis
            .types
            .get(root.ty.index())
            .copied()
            .ok_or(crate::LoweringFailure::InvalidCheckedProgram)?;
        self.lowered(checked).map(Some)
    }
}
