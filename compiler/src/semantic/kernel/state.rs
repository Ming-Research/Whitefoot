//! C2, the state [STATE-1]: the value each place holds at each point of a
//! function's analysis phase, and the facts that hold there, about values.
//!
//! The analysis phase gives each root (a binding, the storage an incoming
//! reference names, the path a reference variable holds) one content value
//! per definition: entry, a write, a call's write effect, a rebinding, an
//! atomic hold or a join's parameter. The state adds the layer below: the
//! value a content holds at a path, looked up on demand from how the content
//! was defined (`table`), every rule that asks whether two paths overlap
//! reading one comparison (`compare`). Facts name values, never places, so
//! a write changes the table and no fact. A value the rules cannot relate to
//! another is a new value, which is always sound, so the state answers every
//! form.
//!
//! The new checker is built beside the active one; until it reads the state,
//! the compiler's tests are its only consumer.

pub(crate) mod compare;
pub(crate) mod facts;
mod graph;
mod point;
#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod rows;
mod table;
pub(crate) mod types;
mod validate;
pub(crate) mod values;

use std::collections::{HashMap, HashSet};

pub(crate) use rows::StorageRow;
pub(crate) use types::Types;

use facts::Fact;
use values::{Node, Path, ValueId};

use super::super::entailment::EntailmentCallee;
use super::super::model::{CheckedMode, CheckedNominalKind, CheckedType, FunctionId};
use crate::IrOperation;
use crate::ir::{IrBlockId, IrFunction, IrRootId, IrRootKey, IrValueId};
use crate::semantic::CheckedPlaceRoot;

/// Why a state cannot be formed or fails its own checks: a defect of the
/// analysis phase or of the state, never a property of the program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateFailure(pub(crate) String);

/// A point of a function: before instruction `index` of `block`, or before
/// its terminator where `index` is the block's length.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Point {
    pub(crate) block: IrBlockId,
    pub(crate) index: usize,
}

impl Point {
    pub(super) fn at(block: usize, index: usize) -> Result<Self, StateFailure> {
        let block = u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?;
        Ok(Self {
            block: IrBlockId(block),
            index,
        })
    }
}

/// The state of one analysis-phase function under its program's callee
/// rows and type declarations.
pub(crate) struct State<'f> {
    form: &'f IrFunction,
    callees: &'f [EntailmentCallee],
    types: Types<'f>,
    /// The storage roots that name a run of elements: those of the
    /// function's range-reference parameters [REF-4].
    runs: HashSet<IrRootId>,
    graph: graph::Graph,
    values: values::Values,
    classes: HashMap<IrValueId, ValueId>,
    leaves: HashMap<(IrValueId, Path), ValueId>,
    /// The paths each loop header's loop writes of a root.
    loop_written: HashMap<(usize, IrRootId), Option<Vec<Path>>>,
    /// Classes and lookups under way, to stop a cycle.
    classing: HashSet<IrValueId>,
    looking: HashSet<(IrValueId, Path)>,
    cache: facts::Cache,
    added: Vec<(Point, Fact)>,
}

impl<'f> State<'f> {
    /// The state of `form`, the analysis phase of `function`.
    pub(crate) fn new(
        form: &'f IrFunction,
        function: FunctionId,
        callees: &'f [EntailmentCallee],
        types: Types<'f>,
    ) -> Result<Self, StateFailure> {
        if form.phase != crate::ir::IrPhase::Analysis {
            return Err(StateFailure(format!("{} is not in the analysis phase", form.name)));
        }
        let mut state = Self {
            form,
            callees,
            types,
            runs: HashSet::new(),
            graph: graph::Graph::new(form)?,
            values: values::Values::default(),
            classes: HashMap::new(),
            leaves: HashMap::new(),
            loop_written: HashMap::new(),
            classing: HashSet::new(),
            looking: HashSet::new(),
            cache: facts::Cache::default(),
            added: Vec::new(),
        };
        let modes = &callees
            .get(function.0 as usize)
            .ok_or_else(|| StateFailure(format!("{} has no callee row", form.name)))?
            .parameter_modes;
        for (position, mode) in modes.iter().enumerate() {
            if !matches!(mode, CheckedMode::Range | CheckedMode::Run) {
                continue;
            }
            let binding = u32::try_from(position)
                .ok()
                .and_then(|position| state.parameter_binding(position))
                .ok_or_else(|| StateFailure(format!("{}'s parameter {position} has no entry", form.name)))?;
            if let Some(root) = state.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding))) {
                state.runs.insert(root);
            }
        }
        Ok(state)
    }

    pub(crate) fn node(&self, value: ValueId) -> &Node {
        self.values.node(value)
    }

    /// Whether `block` is reached from the function's entry.
    pub(crate) fn reachable(&self, block: IrBlockId) -> bool {
        self.graph.reachable(block.index())
    }

    /// The checked type a value is read at, where the table records one.
    pub(crate) fn type_of(&self, value: ValueId) -> Option<CheckedType> {
        self.values.ty(value)
    }

    /// The shared operation row an [`values::Node::Operation`] names, its
    /// operands cleared.
    pub(crate) fn operation_row(&self, row: u32) -> Option<&IrOperation> {
        self.values.row_at(row)
    }

    /// How many variants a value of `ty` may hold: two for `Bool`, an
    /// enum's variants; none for any other type.
    pub(crate) fn variants(&self, ty: CheckedType) -> Option<u32> {
        match ty {
            CheckedType::Bool => Some(2),
            CheckedType::Nominal(nominal) => match &self.types.nominals.get(nominal.0 as usize)?.kind {
                CheckedNominalKind::Enum { variants } => u32::try_from(variants.len()).ok(),
                _ => None,
            },
            _ => None,
        }
    }

    /// The name of the variant `tag` selects of a value of `ty`, and whether
    /// it has no fields: `True` and `False` for `Bool`, an enum's declared
    /// variant; none for any other type.
    pub(crate) fn variant(&self, ty: CheckedType, tag: u32) -> Option<(String, bool)> {
        match ty {
            CheckedType::Bool => Some(((if tag == 1 { "True" } else { "False" }).to_owned(), true)),
            CheckedType::Nominal(nominal) => match &self.types.nominals.get(nominal.0 as usize)?.kind {
                CheckedNominalKind::Enum { variants } => variants
                    .iter()
                    .find(|variant| variant.tag == tag)
                    .map(|variant| (variant.name.clone(), variant.fields.is_empty())),
                _ => None,
            },
            _ => None,
        }
    }

    /// A block's place in the function's reverse postorder: a later block
    /// has a greater one.
    pub(crate) fn rank(&self, block: IrBlockId) -> usize {
        self.graph.rank_of(block.index())
    }

    /// Whether `dominator` dominates `block`, both reached.
    pub(crate) fn dominates(&self, dominator: IrBlockId, block: IrBlockId) -> bool {
        self.graph.dominates(dominator.index(), block.index())
    }

    /// The source block of each arm of the join at `block`, in arm order.
    pub(crate) fn arm_sources(&self, block: IrBlockId) -> Vec<IrBlockId> {
        self.graph
            .arms(block.index())
            .iter()
            .filter_map(|edge| u32::try_from(edge.from).ok().map(IrBlockId))
            .collect()
    }

    /// The block where the arms of the join at `block` fork: its immediate
    /// dominator.
    pub(crate) fn fork(&self, block: IrBlockId) -> Option<IrBlockId> {
        self.graph
            .idom_of(block.index())
            .and_then(|parent| u32::try_from(parent).ok().map(IrBlockId))
    }
}
