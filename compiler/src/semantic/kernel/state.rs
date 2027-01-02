//! C2, the state [STATE-1]: the value each place holds at each point of a
//! function's analysis phase, and the facts that hold there, about values.
//!
//! The analysis phase gives each root (a binding, the storage an incoming
//! reference names, the path a reference variable holds) one content value
//! per definition: entry, a write, a call's write effect, a rebinding, an
//! atomic hold or a join's parameter. The state adds the layer below: the
//! value a content holds at a path, looked up on demand from how the content
//! was defined (`table`), every rule that asks whether two paths overlap
//! reading one comparison of steps (`compare`), the places several
//! references name being nodes of one graph, what a read through a reference
//! that may name several places gives (`reading`), what a join gives whose
//! inputs name more values than a problem holds (`unread`), and each instruction's
//! accesses (`accesses`), which a loop header's write set and the overlap permission
//! both read. What a judgment of places compares is read at the point it is
//! made (`sides`). Facts name values, never places, so
//! a write changes the table and no fact. A value the rules cannot relate to
//! another is a new value, which is always sound, so the state answers every
//! form.
//!
//! The checker reads the state to judge.

pub(crate) mod accesses;
pub(crate) mod compare;
pub(crate) mod conditions;
pub(crate) mod constants;
mod dependencies;
pub(crate) mod exact;
pub(crate) mod fact_chain;
pub(crate) mod facts;
mod graph;
mod killed;
pub(crate) mod loops;
mod point;
mod products;
mod reading;
#[cfg(test)]
pub(crate) mod recording;
mod references;
pub(crate) mod rows;
pub(crate) mod sides;
mod sums;
mod table;
mod targets;
pub(crate) mod type_parts;
pub(crate) mod types;
mod unread;
#[cfg(test)]
mod validate;
pub(crate) mod values;
pub(crate) mod words;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

pub(crate) use point::{Below, Evaluated, Member, Members, ReadBase, SumOf};
#[cfg(test)]
pub(crate) use reading::Trial;
pub(crate) use rows::{GivenResult, StorageRow};
pub(crate) use table::{fixed_measure, fixed_measure_const};
pub(crate) use types::Types;

use facts::Fact;
use values::{Node, Path, Step, ValueId};

use super::super::calls::EntailmentCallee;
use super::super::model::{
    CheckedConst, CheckedMode, CheckedNominalKind, CheckedType, CheckedValue, DerivedConstId,
    FloatType, FunctionId, IntegerType,
};
use super::truth::Stated;
use crate::DeclarationId;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrCheckedType, IrConstant, IrFunction, IrInstruction,
    IrIntegerOperation, IrOperation, IrRegionId, IrRootId, IrRootKey, IrType, IrValueId,
};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::place_graph::{PlaceGraph, PlaceId};

/// Why a state cannot be formed or fails its own checks: a defect of the
/// analysis phase or of the state, never a property of the program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateFailure(pub(crate) String);

/// Where a walk of the fact sources found the facts contradictory: the joins
/// that leave an arm out [STATE-4], and the points whose operation row is
/// silent [OP-17].
#[derive(Clone, Debug, Default)]
pub(crate) struct Contradicted {
    joins: HashSet<usize>,
    points: HashSet<Point>,
}

/// A point of a function: before instruction `index` of `block`, or before
/// its terminator where `index` is the block's length.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Point {
    pub(crate) block: IrBlockId,
    pub(crate) index: usize,
}

/// One edge of a function: its source block and its position among the
/// targets of the source's terminator.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct EdgeId {
    pub(crate) from: IrBlockId,
    pub(crate) slot: usize,
}

impl Point {
    pub(crate) fn at(block: usize, index: usize) -> Result<Self, StateFailure> {
        let block = u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?;
        Ok(Self {
            block: IrBlockId(block),
            index,
        })
    }
}

/// Where a relation's read of a measure states its bound [STATE-2]: the
/// point, the measure and the one that bounds it, and the variant some value
/// holds where the bound is stated.
type BoundedAt = (Point, ValueId, ValueId, Option<(ValueId, u32)>);

/// The state of one analysis-phase function under its program's callee
/// rows and type declarations.
#[derive(Clone)]
pub(crate) struct State<'f> {
    form: &'f IrFunction,
    callees: &'f [EntailmentCallee],
    types: Types<'f>,
    /// The storage roots that name a run of elements: those of the
    /// function's range-reference parameters [REF-4].
    runs: HashSet<IrRootId>,
    /// The atomic statement that holds each root that is a held state.
    held_in: HashMap<IrRootId, IrRegionId>,
    graph: graph::Graph,
    values: values::Values,
    classes: HashMap<IrValueId, ValueId>,
    leaves: HashMap<(IrValueId, Path), ValueId>,
    /// The argument the result of each construction holds, by the result, with
    /// where in the result it is [OP-13].
    given: HashMap<ValueId, (GivenResult, ValueId)>,
    /// The value at a path below each joined or conditional value asked for.
    below_joins: HashMap<(ValueId, Path), ValueId>,
    /// What each value names through joins and conditions, and a count that
    /// is at least as great, where a join's inputs were counted (`unread`).
    names: HashMap<ValueId, unread::Names>,
    most_names: HashMap<ValueId, usize>,
    /// The names a join that stopped at the ceiling is built of: what each
    /// content's own definition says of a path, what the content holds there,
    /// the joins a further step takes apart, and each such step; and the value
    /// a name is of.
    said: HashMap<(IrValueId, Path), unread::Said>,
    asked: HashMap<(IrValueId, Path), ValueId>,
    open_joins: HashSet<ValueId>,
    stepped_joins: HashMap<(ValueId, Path), ValueId>,
    formed_joins: HashMap<ValueId, ValueId>,
    /// How many times a path below a joined value was formed from the
    /// join's inputs, which a test holds to the number of joins.
    #[cfg(test)]
    pub(crate) joined_paths_formed: usize,
    /// The places a rule compares, each shared by the references that name it
    /// (`targets`).
    places: PlaceGraph<IrRootId, Step>,
    /// The places each reference value names, by how their subscripts are
    /// given. A value whose origin is a header's description is stored only
    /// once every description is solved, since `described` solves them first.
    reference_nodes: HashMap<(ValueId, table::Subscripts), Option<targets::Placed>>,
    /// The most atoms a problem holds [DER-2], which the values one definition
    /// names may not pass (`reading`); the state's tests lower it.
    ceiling: usize,
    /// How many integers and measures each type has where a join bounds the
    /// parts of its values.
    part_counts: type_parts::PartCounts,
    /// The values the definition of each leaf names, where writes through
    /// references formed some.
    tallies: HashMap<(IrValueId, Path), reading::Tally>,
    /// Those of each definition under way, the innermost last.
    collecting: Vec<reading::Collector>,
    /// What each read through a reference that may name several places gives,
    /// and where the newest definition that may meet it is.
    reads: HashMap<(values::Reading, Option<values::Taken>), reading::Held>,
    traces: HashMap<values::Reading, reading::Traced>,
    /// The distinct places of each node asked for, `None` where they pass the
    /// ceiling.
    distinct: HashMap<PlaceId, Option<Rc<Vec<PlaceId>>>>,
    /// Whether each two nodes asked for may meet.
    met: HashMap<(PlaceId, PlaceId, reading::Conditions), bool>,
    #[cfg(test)]
    trial: reading::Trial,
    /// The places each loop header's loop writes where it may reach a root.
    loop_written: HashMap<(usize, IrRootId), Option<Vec<PlaceId>>>,
    /// The places each loop header's references may name, solved together
    /// once one is asked for.
    descriptions: Option<targets::Descriptions>,
    /// The same of the key sets those references follow, and those
    /// each reference value asked for follows [SHARE-2].
    key_set_descriptions: Option<targets::Descriptions>,
    key_sets: HashMap<ValueId, Option<targets::KeySets>>,
    /// How many rounds the descriptions took.
    #[cfg(test)]
    pub(crate) description_rounds: usize,
    /// The reference values and the nodes of the graphs the descriptions were
    /// formed on, over all rounds.
    #[cfg(test)]
    pub(crate) description_places: usize,
    /// Classes and lookups under way, to stop a cycle.
    classing: HashSet<IrValueId>,
    looking: HashSet<(IrValueId, Path)>,
    /// How many times a part of a value, a reference's measure or the place a
    /// reference names were resolved, each input of a join counted.
    parts: usize,
    /// Each block's facts where it begins, formed for the first blocks of
    /// the reverse postorder, and the bounds each join recorded.
    cache: facts::Cache,
    /// The conditions the facts of joins are under, which copies share.
    conditions: Rc<RefCell<conditions::Conditions>>,
    /// The facts later sources added in each block, each with the index of
    /// the instruction it holds before.
    added: Vec<Vec<(usize, Arc<Fact>)>>,
    /// The measures relations read, each with the point and the measure that
    /// bounds it there, and the variant some value holds where the bound is
    /// stated [`State::first_bounded`].
    bounded: HashSet<BoundedAt>,
    /// Where the facts that flow into a point are others than those the
    /// code before it gives (`facts::Bridge`), by block, in the order they
    /// apply.
    bridges: Vec<Vec<facts::Bridge>>,
    /// The blocks whose entry facts are formed, where not every block's are.
    formed_within: Option<HashSet<usize>>,
    /// The facts later sources added on each edge.
    edge_added: HashMap<EdgeId, Vec<Arc<Fact>>>,
    /// How often what holds at a point may have changed [`State::revision`].
    revision: usize,
    /// What the derivation formed of the facts at the point last judged.
    pub(crate) judged: super::derive::Judged,
    /// The names of the two iterations of the counted loop last asked for
    /// its iterations [`State::counted_loop`], which a certificate's
    /// `Iteration` roots read.
    iteration_names: Option<[ValueId; 2]>,
    /// The arms each join leaves out because the basis finds the facts they
    /// end with contradictory [DER-3, STATE-4].
    left_out: HashMap<usize, Vec<usize>>,
    /// The joins a value that selects among their arms was formed for, which
    /// an arm left out afterwards does not change.
    selected: HashSet<usize>,
    /// Where the walk under way found the facts contradictory with no case
    /// tried [`State::note_contradictory`].
    silent: HashSet<Point>,
    /// Where a walk with every fact this state may hold found them
    /// contradictory: fewer facts are contradictory nowhere else.
    contradicted: Option<Rc<Contradicted>>,
    /// How many arms were left out after such a value was formed.
    #[cfg(test)]
    pub(crate) left_out_late: usize,
    /// What each truth value a rule asked for states.
    truths: HashMap<ValueId, Rc<Stated>>,
    /// What each const expression over const generics computes [CONST-1].
    const_expressions: HashMap<ValueId, ValueId>,
    /// Whether the fact sources publish into this state [`State::note_sources`].
    sourced: bool,
    /// The one constant each value a literal gives is,
    /// where no operation row states it [FORM-5].
    constants: HashMap<ValueId, CheckedValue>,
    /// The bounds the declarations give each read of a named constant asked
    /// for [`State::declared_bounds`].
    declared_bounds: HashMap<ValueId, Option<(i128, i128)>>,
    /// The types only the function's relations name, numbered after the
    /// ones its analysis phase does.
    types_beyond: Vec<CheckedType>,
}

/// The blocks the terminator of `block` of `form` may go to.
pub(crate) fn successors(form: &IrFunction, block: IrBlockId) -> Vec<IrBlockId> {
    form.blocks
        .get(block.index())
        .map_or_else(Vec::new, |body| {
            graph::successors(&body.terminator)
                .into_iter()
                .filter_map(|successor| u32::try_from(successor).ok().map(IrBlockId))
                .collect()
        })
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
            return Err(StateFailure(format!(
                "{} is not in the analysis phase",
                form.name
            )));
        }
        let blocks = form.blocks.len();
        let mut state = Self {
            form,
            callees,
            types,
            runs: HashSet::new(),
            held_in: form
                .blocks
                .iter()
                .flat_map(|block| block.instructions.iter().zip(&block.origins))
                .filter_map(|(instruction, origin)| match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, .. }) => {
                        Some((*root, origin.statement))
                    }
                    _ => None,
                })
                .collect(),
            graph: graph::Graph::new(form)?,
            values: values::Values::default(),
            classes: HashMap::new(),
            leaves: HashMap::new(),
            given: HashMap::new(),
            below_joins: HashMap::new(),
            names: HashMap::new(),
            most_names: HashMap::new(),
            said: HashMap::new(),
            asked: HashMap::new(),
            open_joins: HashSet::new(),
            stepped_joins: HashMap::new(),
            formed_joins: HashMap::new(),
            #[cfg(test)]
            joined_paths_formed: 0,
            places: PlaceGraph::default(),
            reference_nodes: HashMap::new(),
            ceiling: super::derive::instances::ATOMS,
            part_counts: type_parts::PartCounts::new(type_parts::PARTS),
            tallies: HashMap::new(),
            collecting: Vec::new(),
            reads: HashMap::new(),
            traces: HashMap::new(),
            distinct: HashMap::new(),
            met: HashMap::new(),
            #[cfg(test)]
            trial: reading::Trial::default(),
            loop_written: HashMap::new(),
            descriptions: None,
            key_set_descriptions: None,
            key_sets: HashMap::new(),
            #[cfg(test)]
            description_rounds: 0,
            #[cfg(test)]
            description_places: 0,
            classing: HashSet::new(),
            looking: HashSet::new(),
            parts: 0,
            cache: facts::Cache::default(),
            conditions: Rc::default(),
            added: vec![Vec::new(); blocks],
            bounded: HashSet::new(),
            bridges: vec![Vec::new(); blocks],
            formed_within: None,
            edge_added: HashMap::new(),
            revision: 0,
            judged: super::derive::Judged::default(),
            iteration_names: None,
            left_out: HashMap::new(),
            selected: HashSet::new(),
            silent: HashSet::new(),
            contradicted: None,
            #[cfg(test)]
            left_out_late: 0,
            truths: HashMap::new(),
            const_expressions: HashMap::new(),
            sourced: false,
            constants: HashMap::new(),
            declared_bounds: HashMap::new(),
            types_beyond: Vec::new(),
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
                .ok_or_else(|| {
                    StateFailure(format!("{}'s parameter {position} has no entry", form.name))
                })?;
            if let Some(root) =
                state.root_of(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))
            {
                state.runs.insert(root);
            }
        }
        Ok(state)
    }

    /// The most atoms a problem formed over this state holds [DER-2].
    pub(crate) const fn ceiling(&self) -> usize {
        self.ceiling
    }

    /// The state with another ceiling, or another way to read, before it
    /// forms any value.
    #[cfg(test)]
    pub(crate) fn tried(mut self, ceiling: usize, trial: Trial) -> Self {
        self.ceiling = ceiling;
        self.trial = trial;
        self
    }

    /// The state with another ceiling on the parts of a joined value a join
    /// bounds, before it bounds any.
    #[cfg(test)]
    pub(crate) fn bounding(mut self, parts: usize) -> Self {
        self.part_counts = type_parts::PartCounts::new(parts);
        self
    }

    /// The counts that tell which integers and measures of a joined value a
    /// join bounds [STATE-4].
    pub(crate) const fn part_counts(&mut self) -> &mut type_parts::PartCounts {
        &mut self.part_counts
    }

    /// The places this state's rules compare.
    pub(crate) const fn places(&self) -> &PlaceGraph<IrRootId, Step> {
        &self.places
    }

    pub(crate) const fn places_mut(&mut self) -> &mut PlaceGraph<IrRootId, Step> {
        &mut self.places
    }

    pub(crate) fn node(&self, value: ValueId) -> &Node {
        self.values.node(value)
    }

    /// Whether `value` is a root's content.
    pub(crate) fn is_content(&self, value: IrValueId) -> bool {
        self.graph.content_roots.contains_key(&value)
    }

    /// Whether the state interned `value`.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the state's tests ask whether a value is interned"
        )
    )]
    pub(crate) fn interned(&self, value: ValueId) -> bool {
        value.index() < self.values.nodes().len()
    }

    /// How many values the state interned.
    #[cfg(test)]
    pub(crate) fn value_count(&self) -> usize {
        self.values.nodes().len()
    }

    /// Whether `block` is reached from the function's entry.
    pub(crate) fn reachable(&self, block: IrBlockId) -> bool {
        self.graph.reachable(block.index())
    }

    /// The function's analysis phase.
    pub(crate) const fn form(&self) -> &'f IrFunction {
        self.form
    }

    /// The blocks `block`'s terminator may go to.
    pub(crate) fn successors(&self, block: IrBlockId) -> Vec<IrBlockId> {
        successors(self.form, block)
    }

    /// The reachable blocks in reverse postorder.
    pub(crate) fn order(&self) -> &[usize] {
        &self.graph.order
    }

    /// The edges into `block` that are not backedges, from reachable blocks:
    /// a join's arms, numbered by position.
    pub(crate) fn arm_edges(&self, block: IrBlockId) -> Vec<EdgeId> {
        self.graph
            .arms(block.index())
            .iter()
            .filter_map(|edge| {
                Some(EdgeId {
                    from: IrBlockId(u32::try_from(edge.from).ok()?),
                    slot: edge.slot,
                })
            })
            .collect()
    }

    /// The backedges into the loop header `block`, from reachable blocks,
    /// in the order of `block`'s incoming edges. A counted loop's shared
    /// update has one such edge for all its next-header inputs.
    pub(crate) fn back_edges(&self, block: IrBlockId) -> Vec<EdgeId> {
        self.graph
            .incoming
            .get(block.index())
            .into_iter()
            .flatten()
            .filter(|edge| edge.back && self.graph.reachable(edge.from))
            .filter_map(|edge| {
                Some(EdgeId {
                    from: IrBlockId(u32::try_from(edge.from).ok()?),
                    slot: edge.slot,
                })
            })
            .collect()
    }

    /// The program's type declarations.
    pub(crate) const fn types(&self) -> Types<'f> {
        self.types
    }

    /// The callee row of `function`.
    pub(crate) fn callee(&self, function: FunctionId) -> Option<&'f EntailmentCallee> {
        self.callees.get(function.0 as usize)
    }

    /// Whether `block` is a loop's header.
    pub(crate) fn is_header(&self, block: IrBlockId) -> bool {
        self.graph.is_header(block.index())
    }

    /// Whether `block` lies inside some loop.
    pub(crate) fn in_loop(&self, block: IrBlockId) -> bool {
        self.graph.in_loop(block.index())
    }

    /// The blocks of the innermost loop `block` is in, none where it is in
    /// no loop.
    pub(crate) fn innermost_loop(&self, block: IrBlockId) -> &[usize] {
        self.graph.innermost_loop(block.index())
    }

    /// Whether `value` is the variant number of a value of a type with two
    /// variants, as `Bool` is, so that it is one of them where it is not the
    /// other.
    pub(crate) fn tags_two(&self, value: ValueId) -> bool {
        self.values.named(value) == Some(types::Named::Tag(2))
    }

    /// The checked type a value is read at, where the table records one.
    pub(crate) fn type_of(&self, value: ValueId) -> Option<CheckedType> {
        self.values.ty(value)
    }

    /// Whether the release of a value of `ty`, a type with no copy
    /// capability, does work [TYPE-12, STOR-3].
    pub(crate) fn release_does_work(&self, ty: CheckedType) -> Result<bool, StateFailure> {
        self.types.release_does_work(ty)
    }

    /// A run has a length and subscriptable elements but no checked type
    /// of its own [MSR-1].
    pub(crate) fn is_run(&self, value: ValueId) -> bool {
        matches!(self.values.named(value), Some(types::Named::Run(_)))
    }

    /// Records the checked type a value a source formed is read at.
    pub(crate) fn note_type(
        &mut self,
        value: ValueId,
        ty: CheckedType,
    ) -> Result<(), StateFailure> {
        self.values.note_type(value, ty)
    }

    #[cfg(test)]
    pub(crate) fn wait_parameter(&mut self, ty: CheckedType) -> Result<ValueId, StateFailure> {
        let ordinal = u32::try_from(self.values.nodes().len())
            .map_err(|_| StateFailure("too many values".to_owned()))?;
        let value = self.values.intern(Node::WaitParameter(ordinal));
        self.note_type(value, ty)?;
        Ok(value)
    }

    /// The checked type `ty`, the analysis phase's or one of
    /// [`Self::ir_type`]'s own, names.
    pub(crate) fn checked(&self, ty: IrType) -> Option<CheckedType> {
        match ty {
            IrType::Checked(ty) => {
                let named = &self.form.analysis.types;
                named
                    .get(ty.index())
                    .or_else(|| self.types_beyond.get(ty.index().checked_sub(named.len())?))
                    .copied()
            }
            _ => None,
        }
    }

    /// The shared operation row an [`values::Node::Operation`] names, its
    /// operands cleared.
    pub(crate) fn operation_row(&self, row: u32) -> Option<&IrOperation> {
        self.values.row_at(row)
    }

    /// The least and greatest integer `value` may be by what it is read as:
    /// its integer type's range [TYPE-12], or the numbers of the variants its
    /// type has where it is a value's tag; none for any other value.
    pub(crate) fn range_of(&self, value: ValueId) -> Option<(i128, i128)> {
        match self.values.named(value)? {
            types::Named::Value(CheckedType::Integer(ty)) => Some(integer_range(ty)),
            // [STATE-2] a type with no variant gives no range fact.
            types::Named::Tag(0) => None,
            types::Named::Tag(count) => Some((0, i128::from(count) - 1)),
            types::Named::Value(_) | types::Named::Run(_) => None,
        }
    }

    /// The name of the variant `tag` selects of a value of `ty`, and whether
    /// it has no fields: `True` and `False` for `Bool`, an enum's declared
    /// variant; none for any other type.
    pub(crate) fn variant(&self, ty: CheckedType, tag: u32) -> Option<(String, bool)> {
        match ty {
            CheckedType::Bool => Some((
                (if tag == truth_tag(true) {
                    "True"
                } else {
                    "False"
                })
                .to_owned(),
                true,
            )),
            CheckedType::Nominal(nominal) => {
                match &self.types.nominals.get(nominal.0 as usize)?.kind {
                    CheckedNominalKind::Enum { variants } => variants
                        .iter()
                        .find(|variant| variant.tag == tag)
                        .map(|variant| (variant.name.clone(), variant.fields.is_empty())),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The value of `row` applied to `operands` [OP-17]: a row applied to
    /// equal operands gives one value [EXEC-1], so it is the value of the
    /// program's own application of the row to those operands, wherever the
    /// program applies it. A named constant's integer is that integer as an
    /// operand [REL-2, CONST-2], so a row applied to the constant's name and
    /// to its literal is one value.
    pub(crate) fn apply_row(
        &mut self,
        row: &IrOperation,
        mut operands: Vec<ValueId>,
    ) -> Result<ValueId, StateFailure> {
        for operand in &mut operands {
            if let Some(constant) = self.declared_integer(*operand)? {
                *operand = constant;
            }
        }
        if let IrOperation::Integer {
            operation: IrIntegerOperation::ShiftRightExact,
            operand_type,
            ..
        } = row
            && let [value, amount] = operands.as_slice()
            && let Some(CheckedType::Integer(ty)) = self.checked(*operand_type)
            && !ty.signed()
        {
            return self.shifted_quotient(ty, *operand_type, *value, *amount);
        }
        Ok(self.interned_row(row, operands))
    }

    /// [OP-17] the value of an unsigned `ishr` at `(value, amount)`: that of
    /// `/` at `(value, P)`, `P` the value of `ishl` at `(1, amount)`.
    fn shifted_quotient(
        &mut self,
        ty: IntegerType,
        operand_type: IrType,
        value: ValueId,
        amount: ValueId,
    ) -> Result<ValueId, StateFailure> {
        let unit = self
            .constant(ty, 1)?
            .ok_or_else(|| StateFailure(format!("the phase names no {ty:?} of a shift")))?;
        let applied = |operation| IrOperation::Integer {
            operation,
            operand_type,
            arguments: vec![IrValueId(0); 2],
        };
        let power = self.interned_row(
            &applied(IrIntegerOperation::ShiftLeftExact),
            vec![unit, amount],
        );
        self.values.note_type(power, CheckedType::Integer(ty))?;
        Ok(self.interned_row(
            &applied(IrIntegerOperation::DivideExact),
            vec![value, power],
        ))
    }

    /// The node of `row` applied to `operands`: one for both orders of the
    /// exact multiplication's operands, whose results are one value [STATE-3].
    fn interned_row(&mut self, row: &IrOperation, mut operands: Vec<ValueId>) -> ValueId {
        if let IrOperation::Integer {
            operation: IrIntegerOperation::MultiplyExact,
            ..
        } = row
        {
            operands.sort_unstable();
        }
        let mut cleared = row.clone();
        for operand in cleared.operands_mut() {
            *operand = IrValueId(0);
        }
        let row = self.values.row(cleared);
        self.values.intern(Node::Operation { row, operands })
    }

    /// The row `value` is an application of, its operands cleared.
    pub(crate) fn row(&self, value: ValueId) -> Option<&IrOperation> {
        match self.values.node(value) {
            Node::Operation { row, .. } => self.values.row_at(*row),
            _ => None,
        }
    }

    /// The operands of the application `value` is.
    pub(crate) fn operands(&self, value: ValueId) -> &[ValueId] {
        match self.values.node(value) {
            Node::Operation { operands, .. } => operands,
            _ => &[],
        }
    }

    /// The type a row of this state names the checked type `ty` by: the
    /// analysis phase's own where the phase names it, and otherwise one of
    /// this state's, since a relation may name a type the body does not.
    pub(crate) fn ir_type(&mut self, ty: CheckedType) -> Option<IrType> {
        let named = &self.form.analysis.types;
        let mut known = named.iter().chain(&self.types_beyond);
        let position = known.position(|known| *known == ty).unwrap_or_else(|| {
            self.types_beyond.push(ty);
            named.len() + self.types_beyond.len() - 1
        });
        IrCheckedType::from_index(position).map(IrType::Checked)
    }

    /// The integer constant `value` of type `ty`, the value the program's own
    /// constant of that type and value is; `None` where `value` is outside
    /// the type.
    pub(crate) fn constant(
        &mut self,
        ty: IntegerType,
        value: i128,
    ) -> Result<Option<ValueId>, StateFailure> {
        let checked = CheckedType::Integer(ty);
        let Some(ir) = self.ir_type(checked) else {
            return Ok(None);
        };
        let (least, greatest) = integer_range(ty);
        if !(least..=greatest).contains(&value) {
            return Ok(None);
        }
        let width = u32::from(ty.width());
        let mask = if width == 64 {
            u64::MAX
        } else {
            (1_u64 << width) - 1
        };
        let bits = (value as u64) & mask;
        let constant = self.interned_row(
            &IrOperation::Constant(IrConstant::Integer { ty: ir, bits }),
            Vec::new(),
        );
        self.values.note_type(constant, checked)?;
        Ok(Some(constant))
    }

    /// The float constant of type `ty` whose bits are `bits`, the value the
    /// program's own constant of that type and those bits is.
    pub(crate) fn float_constant(
        &mut self,
        ty: FloatType,
        bits: u64,
    ) -> Result<Option<ValueId>, StateFailure> {
        let checked = CheckedType::Float(ty);
        let Some(ir) = self.ir_type(checked) else {
            return Ok(None);
        };
        let constant = self.interned_row(
            &IrOperation::Constant(IrConstant::Float { ty: ir, bits }),
            Vec::new(),
        );
        self.values.note_type(constant, checked)?;
        Ok(Some(constant))
    }

    /// The value of the constant subscript `index`: the program's `u64`
    /// constant, or, where `index` is outside `u64`, as the slot before the
    /// first one is, an integer constant no value of the program is.
    pub(crate) fn subscript_constant(&mut self, index: i128) -> Result<ValueId, StateFailure> {
        match self.constant(IntegerType::U64, index)? {
            Some(constant) => Ok(constant),
            None => {
                let constant = self.values.intern(Node::Constant(index));
                self.values
                    .note_type(constant, CheckedType::Integer(IntegerType::U64))?;
                Ok(constant)
            }
        }
    }

    /// Records that `value` is the constant `constant`.
    pub(crate) fn note_constant(&mut self, value: ValueId, constant: CheckedValue) {
        self.constants.insert(value, constant);
    }

    /// The one constant `value` is by the row or the declaration that gives
    /// it.
    pub(crate) fn constant_value(&self, value: ValueId) -> Option<CheckedValue> {
        match (self.row(value), self.type_of(value)) {
            (
                Some(IrOperation::Constant(IrConstant::Integer { bits, .. })),
                Some(CheckedType::Integer(ty)),
            ) => Some(CheckedValue::Integer { ty, bits: *bits }),
            (
                Some(IrOperation::Constant(IrConstant::Float { bits, .. })),
                Some(CheckedType::Float(ty)),
            ) => Some(CheckedValue::Float { ty, bits: *bits }),
            _ => self
                .constants
                .get(&value)
                .cloned()
                .or_else(|| self.declared_float(value)),
        }
    }

    /// The symbolic constant the const generic `declaration`, of type `ty`, is
    /// at the symbolic instance: one value wherever it is read [MSR-6].
    pub(crate) fn const_generic(
        &mut self,
        declaration: DeclarationId,
        ty: IntegerType,
    ) -> Result<ValueId, StateFailure> {
        let value = self.values.intern(Node::ConstGeneric(declaration));
        self.values.note_type(value, CheckedType::Integer(ty))?;
        Ok(value)
    }

    /// The value the const expression `id` over const generics is, `ty` being
    /// the type its terms are declared with: one value wherever it is read,
    /// two of them one value exactly when their operation and ordered terms
    /// are the same [CONST-1].
    pub(crate) fn derived_const(
        &mut self,
        id: DerivedConstId,
        ty: IntegerType,
    ) -> Result<ValueId, StateFailure> {
        let value = self.values.intern(Node::DerivedConst(id));
        self.values.note_type(value, CheckedType::Integer(ty))?;
        Ok(value)
    }

    /// The value of a const argument or of a term of one, `ty` being the type
    /// the argument's terms are declared with: a written constant, or at the
    /// symbolic instance the one value its const generic or its const
    /// expression over const generics is [CONST-1, MSR-6].
    pub(crate) fn const_argument(
        &mut self,
        argument: CheckedConst,
        ty: IntegerType,
    ) -> Result<ValueId, StateFailure> {
        match argument {
            CheckedConst::Value(constant) => {
                Ok(self.values.intern(Node::Constant(i128::from(constant))))
            }
            CheckedConst::Parameter(declaration) => self.const_generic(declaration, ty),
            CheckedConst::Derived(id) => self.derived_const(id, ty),
        }
    }

    pub(crate) fn known_truth(&self, value: ValueId) -> Option<Rc<Stated>> {
        self.truths.get(&value).cloned()
    }

    pub(crate) fn keep_truth(&mut self, value: ValueId, stated: Rc<Stated>) {
        self.truths.insert(value, stated);
    }

    /// Notes that the facts at `point` are contradictory with no case tried.
    pub(crate) fn note_contradictory(&mut self, point: Point) {
        self.silent.insert(point);
    }

    /// Where the walk that went over this state found its facts contradictory.
    pub(crate) fn contradicted(&self) -> Contradicted {
        Contradicted {
            joins: self.left_out.keys().copied().collect(),
            points: self.silent.clone(),
        }
    }

    /// Asks from here on only where `known` says whether the facts are
    /// contradictory: this state holds no fact the walk that found `known`
    /// did not.
    pub(crate) fn contradictory_only_in(&mut self, known: Rc<Contradicted>) {
        self.contradicted = Some(known);
    }

    /// Whether the facts at `point` may be contradictory with no case tried.
    pub(crate) fn may_be_contradictory(&self, point: Point) -> bool {
        self.contradicted
            .as_ref()
            .is_none_or(|known| known.points.contains(&point))
    }

    /// Notes that the fact sources publish into this state, before any of
    /// its facts is asked for.
    pub(crate) const fn note_sources(&mut self) {
        self.revision += 1;
        self.sourced = true;
    }

    /// Whether a problem formed over this state reads what a computed truth
    /// value states. In a state no fact source ran on a truth value stays its
    /// own value.
    pub(crate) const fn reads_truths(&self) -> bool {
        self.sourced
    }

    /// The number of the variant named `name` of the enum `ty`.
    pub(crate) fn variant_tag(&self, ty: CheckedType, name: &str) -> Option<u32> {
        match self.types.nominal(ty)? {
            crate::semantic::model::CheckedNominalKind::Enum { variants } => variants
                .iter()
                .find(|variant| variant.name == name)
                .map(|variant| variant.tag),
            _ => None,
        }
    }

    /// Whether `value` is defined before `point`: by an earlier instruction
    /// of its block, or in another block.
    pub(crate) fn defined_before(&self, value: IrValueId, point: Point) -> bool {
        match self.graph.defs.get(value.index()).copied().flatten() {
            Some(graph::Def::Instruction { block, index }) => {
                block != point.block.index() || index < point.index
            }
            Some(graph::Def::Parameter { .. }) => true,
            None => false,
        }
    }

    /// The source node of the instruction at `point`.
    pub(crate) fn site(&self, point: Point) -> Option<crate::NodePath> {
        let node = self
            .form
            .blocks
            .get(point.block.index())?
            .origins
            .get(point.index)?
            .node;
        self.form.analysis.nodes.get(node.index()).cloned()
    }

    /// Where `value` is defined: its block and, for an instruction, its index.
    pub(crate) fn definition(&self, value: IrValueId) -> Option<(usize, Option<usize>)> {
        match self.graph.defs.get(value.index()).copied().flatten()? {
            graph::Def::Instruction { block, index } => Some((block, Some(index))),
            graph::Def::Parameter { block, .. } => Some((block, None)),
        }
    }

    /// A block's place in the function's reverse postorder: a later block
    /// has a greater one.
    pub(crate) fn rank(&self, block: IrBlockId) -> usize {
        self.graph.rank(block.index()).unwrap_or(usize::MAX)
    }

    /// Whether `point` is of the region `region` or of one inside it: its
    /// instruction is, or, where it has none, its block was built for it.
    pub(crate) fn in_region(&self, region: IrRegionId, point: Point) -> bool {
        let regions = &self.form.analysis.regions;
        let origin = self
            .form
            .blocks
            .get(point.block.index())
            .and_then(|body| body.origins.get(point.index));
        match origin {
            Some(origin) => std::iter::successors(Some(origin.statement), |inner| {
                regions.get(inner.index()).and_then(|inner| inner.parent)
            })
            .any(|around| around == region),
            None => regions
                .get(region.index())
                .is_some_and(|region| region.blocks.contains(&point.block.0)),
        }
    }

    /// Whether `dominator` dominates `block`, both reached.
    pub(crate) fn dominates(&self, dominator: IrBlockId, block: IrBlockId) -> bool {
        self.graph.dominates(dominator.index(), block.index())
    }

    /// The last block every path to `block` passes before it; `None` for the
    /// entry and for a block no path reaches.
    pub(crate) fn immediate_dominator(&self, block: IrBlockId) -> Option<IrBlockId> {
        self.graph
            .idom_of(block.index())
            .and_then(IrBlockId::from_index)
    }

    /// The source block of each arm of the join at `block`, in arm order.
    pub(crate) fn arm_sources(&self, block: IrBlockId) -> Vec<IrBlockId> {
        self.graph
            .arms(block.index())
            .iter()
            .filter_map(|edge| u32::try_from(edge.from).ok().map(IrBlockId))
            .collect()
    }

    /// The arms the join at `block` leaves out [STATE-4], as far as the facts
    /// that reach it are formed; none where no arm would remain, so that the
    /// facts of a join no arrival reaches stay contradictory.
    pub(crate) fn left_out(&self, block: IrBlockId) -> &[usize] {
        match self.left_out.get(&block.index()) {
            Some(arms) if !self.unreached(block) => arms,
            _ => &[],
        }
    }

    /// Whether the basis finds every arm of the join at `block` contradictory.
    pub(crate) fn unreached(&self, block: IrBlockId) -> bool {
        self.left_out
            .get(&block.index())
            .is_some_and(|arms| arms.len() == self.graph.arms(block.index()).len())
    }

    /// The block where the arms of the join at `block` fork: its immediate
    /// dominator.
    pub(crate) fn fork(&self, block: IrBlockId) -> Option<IrBlockId> {
        self.graph
            .idom_of(block.index())
            .and_then(|parent| u32::try_from(parent).ok().map(IrBlockId))
    }
}

/// The number of `Bool`'s variant `truth`: `True` is its first variant and
/// `False` its second [PRE-1]. The IR numbers them the other way round, and
/// a match edge's selection of a `Bool` is stated in these numbers.
pub(crate) const fn truth_tag(truth: bool) -> u32 {
    if truth { 0 } else { 1 }
}

/// The least and greatest value of an integer type [TYPE-12].
pub(crate) const fn integer_range(ty: IntegerType) -> (i128, i128) {
    let width = ty.width() as u32;
    if ty.signed() {
        (-(1_i128 << (width - 1)), (1_i128 << (width - 1)) - 1)
    } else {
        (0, (1_i128 << width) - 1)
    }
}
