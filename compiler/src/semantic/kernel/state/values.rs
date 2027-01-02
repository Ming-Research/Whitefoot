//! State values: each interned once, so two values the rules make one are
//! one [`ValueId`], with the value type or run each was read at.

use std::collections::HashMap;

use super::super::number::Num;
use super::StateFailure;
use super::types::Named;
use crate::DeclarationId;
use crate::IrOperation;
use crate::ir::{IrBlockId, IrRootId, IrValueId};
use crate::semantic::model::{
    CheckedConstantId, CheckedMeasure, CheckedType, DerivedConstId, NominalId,
};
use crate::semantic::places::WindowPart;

/// One state value of one function's state.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ValueId(pub(crate) u32);

impl ValueId {
    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// One step of a path below a root, its subscripts values.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Step {
    Field(u32),
    Payload {
        variant: u32,
        field: u32,
    },
    /// `Box` content.
    Deref,
    /// An element at an integer offset.
    Index(ValueId),
    /// The entry a shared map's key selects [TYPE-12]: a subscript that is no
    /// integer.
    Key(ValueId),
    /// The run of a shared map's entries one formation of `&m^[ks]` selects
    /// [SHARE-2], by the value of the borrow of the key set it was formed
    /// with: each formation evaluates its own, so two of them are two runs,
    /// which may share entries at any two positions [REF-1, OWN-7].
    Entries(ValueId),
    Page(ValueId),
    Range {
        start: ValueId,
        end: ValueId,
    },
    /// Every element of a `Segments` run.
    All,
    Measure(CheckedMeasure),
    /// A window part a row names [WIN-2], against the length the window had
    /// before the call, where that length is known.
    Part {
        part: WindowPart,
        length: Option<ValueId>,
    },
    /// The number of the variant a value of a type with variants holds, as
    /// a relation's variant atom reads it [REL-1].
    Tag,
    /// The unknown steps a loop-carried reference takes below the prefix its
    /// header's description knows, by their identity, a
    /// [`TargetPart::Tail`] of the header: one iteration's one place below
    /// that prefix [REF-1].
    Tail(ValueId),
}

impl Step {
    /// The values the step names.
    pub(crate) fn values(&self) -> Vec<ValueId> {
        match *self {
            Self::Index(value)
            | Self::Key(value)
            | Self::Entries(value)
            | Self::Page(value)
            | Self::Tail(value) => {
                vec![value]
            }
            Self::Range { start, end } => vec![start, end],
            Self::Part { length, .. } => length.into_iter().collect(),
            Self::Field(_)
            | Self::Payload { .. }
            | Self::Deref
            | Self::All
            | Self::Measure(_)
            | Self::Tag => Vec::new(),
        }
    }

    /// The step with each value it names replaced by what `of` gives for it.
    pub(crate) fn with(&self, of: &dyn Fn(ValueId) -> ValueId) -> Self {
        match *self {
            Self::Index(value) => Self::Index(of(value)),
            Self::Key(value) => Self::Key(of(value)),
            Self::Entries(value) => Self::Entries(of(value)),
            Self::Page(value) => Self::Page(of(value)),
            Self::Tail(value) => Self::Tail(of(value)),
            Self::Range { start, end } => Self::Range {
                start: of(start),
                end: of(end),
            },
            Self::Part { part, length } => Self::Part {
                part,
                length: length.map(of),
            },
            Self::Field(_)
            | Self::Payload { .. }
            | Self::Deref
            | Self::All
            | Self::Measure(_)
            | Self::Tag => *self,
        }
    }
}

pub(crate) type Path = Vec<Step>;

/// One condition on integer values or on the arm a join took; a
/// [`Node::Cond`] holds the conjunction of its conditions.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Condition {
    /// `left == right`.
    Equal(ValueId, ValueId),
    /// `left < right`.
    Less(ValueId, ValueId),
    /// `start <= index < end`: an index inside a range.
    Within {
        index: ValueId,
        start: ValueId,
        end: ValueId,
    },
    /// The two ranges are not disjoint.
    RangesMeet {
        left: (ValueId, ValueId),
        right: (ValueId, ValueId),
    },
    /// `index >= length`: an index that is not live [WIN-2].
    AtOrPast { index: ValueId, length: ValueId },
    /// Neither `end <= length` nor `end <= start`: a range reaching past the
    /// length [WIN-2].
    RangePast {
        start: ValueId,
        end: ValueId,
        length: ValueId,
    },
    /// The join was reached by this arm, numbered as `Graph::arms` orders the
    /// join's arms.
    Taken { join: IrBlockId, arm: usize },
}

impl Condition {
    /// The values the condition compares; the arm of a join is none.
    pub(crate) fn operands(&self) -> Vec<ValueId> {
        match *self {
            Self::Equal(left, right) | Self::Less(left, right) => vec![left, right],
            Self::Within { index, start, end } => vec![index, start, end],
            Self::RangesMeet { left, right } => vec![left.0, left.1, right.0, right.1],
            Self::AtOrPast { index, length } => vec![index, length],
            Self::RangePast { start, end, length } => vec![start, end, length],
            Self::Taken { .. } => Vec::new(),
        }
    }
}

/// One kind of step of a path, its subscripts left out: two paths of the same
/// kinds are one shape [REF-1].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum StepKind {
    Field(u32),
    Payload { variant: u32, field: u32 },
    Deref,
    Index,
    Page,
    Range,
    All,
    Measure(CheckedMeasure),
    Part(WindowPart),
    Tag,
    Tail,
}

/// What a [`Node::Target`] says of the place a loop-carried reference names.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum TargetPart {
    /// Which of the header's described places it is, by position.
    Choice,
    /// The steps below the known prefix of a description that has one.
    Tail,
    /// The `endpoint`th subscript of the last of the steps `kinds` from `root`
    /// down, where the loop may change it: one value for every described
    /// place that begins with these steps.
    Offset {
        root: IrRootId,
        kinds: Vec<StepKind>,
        endpoint: usize,
    },
    /// The same of the key sets the reference follows [SHARE-2], which have a
    /// description of their own.
    KeySet(Box<Self>),
}

/// A read of the place a reference names, where it may be one of several
/// [STATE-3]: what decides the value it gives.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Reading {
    /// The value of the reference that selects the place, a join's or a loop
    /// header's.
    pub(crate) reference: ValueId,
    /// The steps below the place the reference names.
    pub(crate) path: Path,
    /// The content read of each root the place may lie in, in root order: the
    /// newest one that may hold another value there than the one before it.
    pub(crate) contents: Vec<(IrRootId, IrValueId)>,
}

/// Which element a storage row takes from its window.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Taken {
    First,
    Last,
    At(ValueId),
}

/// A value whose definition names more values than a problem holds atoms
/// [DER-2].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Unread {
    Place(Reading),
    /// The part at `below` of the element a storage row takes from the
    /// window read.
    Element {
        window: Reading,
        taken: Taken,
        below: Path,
    },
    /// What a content holds at a path.
    Leaf {
        content: IrValueId,
        path: Path,
    },
    /// The part of a joined or conditional value at a path, or of a join
    /// that stopped: every arm of it at that path.
    Below {
        value: ValueId,
        path: Path,
    },
    /// What a join gives whose inputs are named `arms`, numbered as
    /// `Graph::arms` orders the join's arms (`unread`).
    Joined {
        join: IrBlockId,
        arms: Vec<ValueId>,
    },
}

impl Unread {
    /// The paths whose subscripts decide which value it is.
    pub(crate) fn paths(&self) -> Vec<&[Step]> {
        match self {
            Self::Place(read) => vec![&read.path],
            Self::Element { window, below, .. } => vec![&window.path, below],
            Self::Leaf { path, .. } | Self::Below { path, .. } => vec![path],
            Self::Joined { .. } => Vec::new(),
        }
    }

    /// The values it is a part of or joins, which decide it too.
    pub(crate) fn values(&self) -> &[ValueId] {
        match self {
            Self::Place(_) | Self::Element { .. } | Self::Leaf { .. } => &[],
            Self::Below { value, .. } => std::slice::from_ref(value),
            Self::Joined { arms, .. } => arms,
        }
    }
}

/// What one state value is.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Node {
    /// A value no rule relates to another: a literal, a path, a call's
    /// result, or a read through a reference whose places are not known.
    Opaque(IrValueId),
    /// One shared operation row, by its index among the function's rows, on
    /// operand values.
    Operation { row: u32, operands: Vec<ValueId> },
    Construct {
        nominal: NominalId,
        variant: Option<u32>,
        fields: Vec<ValueId>,
    },
    /// What a root held at entry, at a path.
    Entry { root: IrRootId, path: Path },
    /// The value a content holds at a path, named whole: a path above a
    /// write, whose parts below it are each computed from the table.
    Leaf { content: IrValueId, path: Path },
    /// The value a loop header's content holds at a path the loop may
    /// write: one iteration's value, which no earlier one gives.
    Header { content: IrValueId, path: Path },
    /// One iteration's part of the place the reference whose loop-header
    /// content is `content` names. A problem over two iterations reads one
    /// per iteration, and never as what the loop was entered with.
    Target {
        content: IrValueId,
        part: TargetPart,
    },
    /// A value only its type describes, at a path of a content.
    Fresh { content: IrValueId, path: Path },
    /// A path below a value that is not a place.
    Sub { value: ValueId, path: Path },
    /// `then` where every condition holds, and `otherwise` elsewhere.
    Cond {
        conditions: Vec<Condition>,
        then: ValueId,
        otherwise: ValueId,
    },
    /// The value the arm a join was reached by gives, one per arm, numbered
    /// as `Graph::arms` orders the join's arms.
    Select { join: IrBlockId, arms: Vec<ValueId> },
    /// What a read finds that the last write of the place it reads wrote
    /// through the same reference, whichever place that is: a value of its
    /// own, defined as equal to `written`. A judgment that opens no
    /// definition reads the two as different values. So does a rule that reads
    /// an interval, for a row's result fact or for the domain of `*` [OP-17,
    /// OP-18]: it sees nothing of what bounds the written value, or a read
    /// that would be one with this one if every place were read by itself,
    /// and an ordinary product may stay unproved. The value is one more atom
    /// of a problem that opens it [DER-2], beside the written value.
    ReadBack { read: Reading, written: ValueId },
    /// A value whose definition would put every problem that opens it over
    /// the atoms' ceiling [DER-2], so none is formed. Such a value is counted
    /// before equal values become one, so it may stand where a definition
    /// formed in full would have been within the ceiling, and two of them
    /// may be one value with nothing saying so.
    OverCeiling(Unread),
    /// The integer `constant + sum coefficient * value`, exact whatever its
    /// size: an element's slot in the base of a slice [REF-4], the slot a
    /// storage row's Result value cell names, or a relation's subscript.
    /// It is no value of the program, so nothing is owed for it and no type
    /// bounds it. [`super::State::sum`] alone builds one: its terms are
    /// sorted, none is a sum or an integer constant, and a sum that is one
    /// value or one constant is that value.
    Sum {
        terms: Vec<(ValueId, Num)>,
        constant: Num,
    },
    /// An integer constant a storage row's Result value cell names.
    Constant(i128),
    /// The product of two or more values, exact whatever its size and no value
    /// of the program, as a sum is none [REL-2]: one of them is a constant
    /// expression over const generics, or it is the form two values are
    /// compared by ([`super::State::exact_form`]). [`super::State::product`]
    /// alone builds one: its factors are sorted, and none is a product, an integer
    /// constant or, but for a product of two sums, a sum.
    Product(Vec<ValueId>),
    /// The symbolic constant a const generic is at the symbolic instance,
    /// one value at every read of it [MSR-6, REL-2].
    ConstGeneric(DeclarationId),
    /// The 0 or the 1 of an integer type parameter, that integer whatever type
    /// the parameter stands for, one value for one parameter [FORM-5].
    Identity { parameter: DeclarationId, one: bool },
    /// The value of a const expression over const generics, one value for one
    /// expression [CONST-1, MSR-6]; the derivation reads what it computes.
    DerivedConst(DerivedConstId),
    /// The one version a named constant's root holds at every point
    /// [CONST-2, STATE-3]; a read of it below a path is a [`Node::Sub`].
    NamedConst(CheckedConstantId),
    /// An arbitrary value of the declared waiter parameter's type.
    #[cfg(test)]
    WaitParameter(u32),
    /// A subscript of unknown value: only a loop header's comparison of the
    /// paths a loop writes reads it.
    Unspecified,
    /// The unknown steps of a loop's written place, of which only what they
    /// end at is known: a value of `ty`, or a run of its elements.
    UnspecifiedEnd { ty: CheckedType, run: bool },
    /// The binder of a counted loop in its first or second iteration, 1 or
    /// 2: the value a separation certificate's `i` or `j` names [PAR-3]. A
    /// problem over two iterations reads it as the loop's binder in that
    /// iteration.
    Iteration(u8),
    /// What `value` is in iteration `copy`, 1 or 2, of a problem over two
    /// iterations: a range clause read at another iteration's subscript.
    InIteration { copy: u8, value: ValueId },
    /// An arbitrary integer: a bound variable of the range clause a problem
    /// is formed to derive, or a subscript whose place in the path a range
    /// clause's read selects is looked for.
    Binder(u32),
}

/// The interned values of one state.
#[derive(Clone, Default)]
pub(super) struct Values {
    nodes: Vec<Node>,
    ids: HashMap<Node, ValueId>,
    types: Vec<Option<Named>>,
    /// The function's shared operation rows, each with its operands cleared:
    /// `IrOperation` has no hash.
    rows: Vec<IrOperation>,
}

impl Values {
    pub(super) fn intern(&mut self, node: Node) -> ValueId {
        if let Some(id) = self.ids.get(&node) {
            return *id;
        }
        let id = ValueId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node.clone());
        self.types.push(None);
        self.ids.insert(node, id);
        id
    }

    pub(super) fn node(&self, id: ValueId) -> &Node {
        &self.nodes[id.index()]
    }

    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the state's validation, which only tests run, walks every node"
        )
    )]
    pub(super) fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    pub(super) fn named(&self, id: ValueId) -> Option<Named> {
        self.types.get(id.index()).copied().flatten()
    }

    pub(super) fn ty(&self, id: ValueId) -> Option<CheckedType> {
        self.named(id).and_then(Named::ty)
    }

    /// Records the checked type `id` has as an IR value or as the value of a
    /// place [validator rule 2]: a value of two types is a defect of the
    /// table.
    pub(super) fn note_type(&mut self, id: ValueId, ty: CheckedType) -> Result<(), StateFailure> {
        self.note_named(id, Named::Value(ty))
    }

    /// A variant's number is an integer, so one constant, or one selection of
    /// constants, can be the tag of values of several types and an integer
    /// besides: an integer's type is kept, and of two counts the lesser.
    pub(super) fn note_named(&mut self, id: ValueId, ty: Named) -> Result<(), StateFailure> {
        let slot = &mut self.types[id.index()];
        *slot = Some(match (*slot, ty) {
            (None, ty) => ty,
            (Some(known), ty) if known == ty => ty,
            (Some(integer @ Named::Value(CheckedType::Integer(_))), Named::Tag(_))
            | (Some(Named::Tag(_)), integer @ Named::Value(CheckedType::Integer(_))) => integer,
            (Some(Named::Tag(known)), Named::Tag(count)) => Named::Tag(known.min(count)),
            (Some(known), ty) => {
                return Err(StateFailure(format!(
                    "value {} ({:?}) is read at {known:?} and at {ty:?}",
                    id.0,
                    self.nodes[id.index()]
                )));
            }
        });
        Ok(())
    }

    /// The shared operation, its operands cleared, at `index`.
    pub(super) fn row_at(&self, index: u32) -> Option<&IrOperation> {
        self.rows.get(index as usize)
    }

    /// The index of `row`, a shared operation with its operands cleared.
    pub(super) fn row(&mut self, row: IrOperation) -> u32 {
        let index = match self.rows.iter().position(|known| *known == row) {
            Some(index) => index,
            None => {
                self.rows.push(row);
                self.rows.len() - 1
            }
        };
        u32::try_from(index).unwrap_or(u32::MAX)
    }
}
