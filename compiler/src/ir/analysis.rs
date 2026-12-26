//! The analysis phase of the one IR.
//!
//! A function in this phase is built from one checked function instance by
//! `crate::semantic::analysis_form` before that instance's proof analysis.
//! It reads no proof result and no target. Its storage is roots and places,
//! never addresses: a root is a binding of the instance, the storage an
//! incoming reference names, the path a reference variable holds, or a named
//! constant, and a place is a root with the steps below it. What a root holds
//! at a point is its content, a value defined by entry, a write, a call's
//! write effect, a reference rebinding, an atomic hold or a join's block
//! parameter. A content value is an operand only of proof instructions and
//! jumps; a runtime instruction reads storage through a place, at the content
//! that reaches it.
//!
//! The analysis-only kinds sit under [`super::IrInstruction::Analysis`], the
//! checked types in the function's own table under [`super::IrType::Checked`],
//! and the function tables in [`IrAnalysisTables`]. [`super::validate`] checks
//! a function against its phase marker.

use super::{IrBlockId, IrValueId};
use crate::NodePath;
use crate::semantic::model::{
    BindingId, CheckedCallContract, CheckedEffects, CheckedLoopId,
    CheckedMeasure, CheckedMode, CheckedOwnedTakeCleanup, CheckedProjectedDrop,
    CheckedSourceProof, CheckedTargetDomainObligation, CheckedType, CheckedValue, FunctionId,
    NominalId,
};
use crate::semantic::{CheckedPlaceRoot, CheckedPlaces};

/// Which stage of the one IR a function is in [`super::IrFunction::phase`].
///
/// The rewrites take a function from each stage to the next, in place:
/// attaching erases the proof instructions, expanding replaces the
/// statement-structure lowerings with their placeholders, and representing
/// gives every root its storage and every type its target form.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum IrPhase {
    /// Built from a checked function and proved; never given to the backend.
    Analysis,
    /// The analysis phase with its proof instructions erased.
    Attached,
    /// The attached phase with the expansions that read statement structure
    /// done; regions are not read after it.
    Expanded,
    /// The shape the backend reads.
    #[default]
    Run,
}

impl IrPhase {
    /// Whether a function of this phase has roots, places, regions and
    /// checked types in place of storage and target types.
    #[must_use]
    pub const fn is_symbolic(self) -> bool {
        !matches!(self, Self::Run)
    }
}

/// The phases one [`super::IrOperation`] may appear in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrPhases {
    /// A scalar operation over values, with no physical identity in it.
    Shared,
    /// An operation naming a physical identity, an address or a runtime object.
    RunOnly,
}

impl IrPhases {
    /// Whether a function of `phase` may hold the operation.
    #[must_use]
    pub const fn admits(self, phase: IrPhase) -> bool {
        match self {
            Self::Shared => true,
            Self::RunOnly => matches!(phase, IrPhase::Run),
        }
    }
}

macro_rules! analysis_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub struct $name(pub(crate) u32);

        impl $name {
            pub(crate) fn from_index(index: usize) -> Option<Self> {
                u32::try_from(index).ok().map(Self)
            }

            pub(crate) const fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}

analysis_id!(
    /// One checked type in [`IrAnalysisTables::types`].
    IrCheckedType
);
analysis_id!(
    /// One root in [`IrAnalysisTables::roots`].
    IrRootId
);
analysis_id!(
    /// One place in [`IrAnalysisTables::places`].
    IrPlaceId
);
analysis_id!(
    /// One statement region in [`IrAnalysisTables::regions`].
    IrRegionId
);
analysis_id!(
    /// One source node in [`IrAnalysisTables::nodes`].
    IrNodeId
);

/// What a root is.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IrRootKey {
    /// Storage a resolved place can be rooted at: a binding of this instance,
    /// the entry storage an incoming reference parameter names, or a named
    /// constant [REF-1].
    Storage(CheckedPlaceRoot),
    /// The path a reference variable holds, which a rebinding replaces.
    Holder(BindingId),
}

/// One root: its identity, its checked type and, once its declaration is
/// built, the node that introduced it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrRoot {
    pub(crate) key: IrRootKey,
    pub(crate) ty: IrCheckedType,
    pub(crate) node: Option<IrNodeId>,
}

/// One step below a root. A subscript or range endpoint is a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrStep {
    /// The storage a holder root's path names; only a holder base takes it,
    /// and only first.
    Referent,
    /// A struct field, by source ordinal.
    Field(u32),
    /// One enum payload field.
    Payload {
        /// The variant that must be current.
        variant: u32,
        /// The field ordinal in that variant.
        field: u32,
    },
    /// `Box` content [TYPE-9].
    Deref,
    /// One [OP-4] element position.
    Index {
        /// The logical offset.
        offset: IrValueId,
        /// The target domain the element address owes.
        target_domain: Option<CheckedTargetDomainObligation>,
    },
    /// One page of paged storage.
    Page(IrValueId),
    /// One range formation [REF-4].
    Range {
        /// The first element.
        start: IrValueId,
        /// One past the last element.
        end: IrValueId,
    },
    /// `&s.all`: every element of a `Segments` run.
    All,
    /// One measure cell [MSR-1].
    Measure(CheckedMeasure),
}

/// One place: a base root, the written steps below it and every root the
/// access may reach. An owned or constant base reaches itself; a holder base
/// with a [`IrStep::Referent`] step reaches the roots of the holder's exact
/// path at this occurrence where the checked tree records one, and otherwise
/// the roots of every path the holder names in the function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrPlace {
    pub(crate) base: IrRootId,
    pub(crate) steps: Vec<IrStep>,
    pub(crate) possible_roots: Vec<IrRootId>,
}

impl IrPlace {
    /// The values the place's steps read.
    pub(crate) fn operands(&self) -> impl Iterator<Item = IrValueId> + '_ {
        self.steps.iter().flat_map(|step| {
            let (first, second) = match *step {
                IrStep::Index { offset, .. } | IrStep::Page(offset) => (Some(offset), None),
                IrStep::Range { start, end } => (Some(start), Some(end)),
                IrStep::Referent
                | IrStep::Field(_)
                | IrStep::Payload { .. }
                | IrStep::Deref
                | IrStep::All
                | IrStep::Measure(_) => (None, None),
            };
            first.into_iter().chain(second)
        })
    }

    pub(crate) fn operands_mut(&mut self) -> impl Iterator<Item = &mut IrValueId> + '_ {
        self.steps.iter_mut().flat_map(|step| {
            let (first, second) = match step {
                IrStep::Index { offset, .. } | IrStep::Page(offset) => (Some(offset), None),
                IrStep::Range { start, end } => (Some(start), Some(end)),
                IrStep::Referent
                | IrStep::Field(_)
                | IrStep::Payload { .. }
                | IrStep::Deref
                | IrStep::All
                | IrStep::Measure(_) => (None, None),
            };
            first.into_iter().chain(second)
        })
    }
}

/// What a statement region is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrRegionKind {
    /// The function body.
    Body,
    /// One straight-line statement.
    Statement,
    /// A `match` or `if`: its fork, arms and join.
    Branch,
    /// One arm of a branch or value initializer.
    Arm,
    /// An ordinary loop: header, body, backedges and exit.
    Loop(CheckedLoopId),
    /// A counted loop, whose endpoints are evaluated before its header.
    CountedLoop(CheckedLoopId),
    /// An atomic statement [SHARE-2].
    Atomic,
    /// A value initializer [GIVE-1] binding its delivered value.
    Initializer(BindingId),
}

/// One node of the statement tree, with the blocks it starts in and builds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrRegion {
    pub(crate) kind: IrRegionKind,
    /// The statement's source node; the body has none.
    pub(crate) node: Option<IrNodeId>,
    pub(crate) parent: Option<IrRegionId>,
    /// The block the region's first instruction stands in.
    pub(crate) entry: IrBlockId,
    /// The blocks allocated while the region was built.
    pub(crate) blocks: std::ops::Range<u32>,
}

/// Where one instruction comes from: its source node and its statement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrOrigin {
    pub(crate) node: IrNodeId,
    pub(crate) statement: IrRegionId,
}

/// What one block parameter stands for, at the join of `region`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrParameterRole {
    pub(crate) region: IrRegionId,
    pub(crate) of: IrParameterOf,
}

/// The two things a join carries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrParameterOf {
    /// The content of a root that differs between incoming edges.
    Content(IrRootId),
    /// The value a value initializer's arms deliver [GIVE-1].
    Delivered,
}

/// [STATE-5] Inputs owed by a source loop, even when no path returns
/// to its header. Each continue and the reachable body end are distinct
/// inputs before a counted loop's shared counter update.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoopInputs {
    pub(crate) id: CheckedLoopId,
    pub(crate) binder: Option<BindingId>,
    /// Source order. A body end has no continue node.
    pub(crate) next: Vec<(IrBlockId, Option<IrNodeId>)>,
}

/// The function tables of the analysis phase; in the run phase only the
/// source nodes its instructions' sources name.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct IrAnalysisTables {
    /// Checked types, interned per function; an analysis value's type is
    /// [`super::IrType::Checked`] naming one.
    pub(crate) types: Vec<CheckedType>,
    pub(crate) roots: Vec<IrRoot>,
    pub(crate) places: Vec<IrPlace>,
    pub(crate) regions: Vec<IrRegion>,
    /// Indexed by the actual header block.
    pub(crate) loops: std::collections::BTreeMap<u32, LoopInputs>,
    /// The return statement that ends each exit block.
    pub(crate) returns: std::collections::BTreeMap<u32, IrNodeId>,
    /// Source nodes, interned per function.
    pub(crate) nodes: Vec<NodePath>,
}

impl IrAnalysisTables {
    /// [STATE-5] Whether `role`, a parameter's of `block`, is the binder of
    /// the counted loop `block` heads. The binder holds a value of its own
    /// there whether or not a backedge returns to the header, so this
    /// parameter stands where any other with one incoming definition is
    /// replaced by it.
    pub(crate) fn counted_binder(&self, block: usize, role: &IrParameterRole) -> bool {
        let binder = u32::try_from(block)
            .ok()
            .and_then(|block| self.loops.get(&block))
            .and_then(|inputs| inputs.binder);
        match (binder, role.of) {
            (Some(binder), IrParameterOf::Content(root)) => self
                .roots
                .get(root.index())
                .is_some_and(|root| root.key == IrRootKey::Storage(CheckedPlaceRoot::Binding(binder))),
            _ => false,
        }
    }

    /// Whether the tables hold nothing but source nodes, as in the run
    /// phase.
    pub(crate) fn only_nodes(&self) -> bool {
        self.types.is_empty()
            && self.roots.is_empty()
            && self.places.is_empty()
            && self.regions.is_empty()
            && self.loops.is_empty()
            && self.returns.is_empty()
    }
}

/// A root's new content defined by a write, a call or a hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrNewContent {
    pub(crate) root: IrRootId,
    pub(crate) content: IrValueId,
}

/// One actual argument of a call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrAnalysisArgument {
    /// The value passed: an owned value, or the path a reference actual names.
    pub(crate) value: IrValueId,
    /// The checked use of the actual, apart from its formal's mode.
    pub(crate) source: super::IrSourceArgument,
    /// For a reference formal, every root its actual may name and whether the
    /// callee's row writes through the formal.
    pub(crate) reference: Option<IrReference>,
}

/// The roots one reference actual may name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrReference {
    pub(crate) roots: Vec<IrRootId>,
    pub(crate) written: bool,
    /// The places the callee's row writes through the actual [EFF-5], below
    /// every place its reference variable may name in the function [REF-1];
    /// empty where the row writes none.
    pub(crate) written_places: CheckedPlaces,
}

/// One call of a checked function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrAnalysisCall {
    pub(crate) callee: FunctionId,
    /// The call occurrence, which names the physical callee it selects.
    pub(crate) site: IrNodeId,
    pub(crate) arguments: Vec<IrAnalysisArgument>,
    /// One new content for each root a written reference actual may name.
    pub(crate) new_contents: Vec<IrNewContent>,
    /// A selected direct self transfer in the sole return position [FN-10].
    pub(crate) tail_transfer: bool,
    /// The function-formal row of a call through a function-kind formal.
    pub(crate) formal_effects: Option<Box<CheckedEffects>>,
    /// The instantiated formal contract of such a call [FN-4, FN-5].
    pub(crate) formal_contract: Option<Box<CheckedCallContract>>,
    /// The argument a bound borrow-mode result is rooted at [OWN-6].
    pub(crate) returned_borrow_argument: Option<usize>,
}

/// The proof instructions: points where a proof is owed or a fact holds.
/// They run nothing and are erased before the run phase.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrProof {
    /// One requirement of the function, holding at entry [FN-8].
    Requirement { ordinal: u32 },
    /// One written invariant of a loop, at its header [INV-1].
    LoopInvariant { loop_id: CheckedLoopId, ordinal: u32 },
    /// One local invariant and its `use` steps [INV-1, PRF-1].
    SourceProof(Box<CheckedSourceProof>),
    /// One postcondition relation, owed at this return [FN-9]. The value is
    /// the returned value.
    Postcondition { record: u32, value: IrValueId },
    /// One other obligation record of the checked function, owed here.
    Obligation { record: u32 },
    /// One separation judgment of the checked function, answered here: right
    /// before the call or the write whose places it compares, or, for what a
    /// call leaves of a window, where what the call ensures holds [EFF-5,
    /// REF-2, OP-11].
    Separation { judgment: u32 },
}

/// The cells of one indexed family a range split keeps private to each leaf
/// [PAR-2]: the place of the run they are in, and the place of the `Box`'s
/// block or the binding that owns the run where calls update the cells,
/// whose copy each leaf is given.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrIndexedRun {
    pub(crate) run: IrPlaceId,
    pub(crate) owner: Option<IrPlaceId>,
}

/// The analysis-only instruction kinds.
///
/// A read, a move, a write and a borrow each say whether the checked tree
/// reaches the place `in_place`: in the base root's own storage, as a
/// checked storage path or a borrow of one names it, rather than through a
/// value read out of the root, such as a range's descriptor or a `Box`
/// pointer. A root such an access reaches keeps its contents where an
/// address names them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrAnalysisInstruction {
    /// The content a root holds when the body is entered.
    EntryContent { result: IrValueId, root: IrRootId },
    /// A copy of the value at a place.
    Read {
        result: IrValueId,
        place: IrPlaceId,
        in_place: bool,
    },
    /// A move of the value at a place: a consuming binding or projection, or
    /// a move out of `Box` content or an enum payload with the releases it
    /// leaves [WIN-3].
    Take {
        result: IrValueId,
        place: IrPlaceId,
        in_place: bool,
        /// The projected owner's other parts, released by the move.
        residual_drops: Vec<CheckedProjectedDrop>,
        /// The cells and parts a move out of `Box` content or an enum
        /// payload leaves to release; empty where a payload has nothing
        /// beside it to release.
        cleanup: Vec<CheckedOwnedTakeCleanup>,
        /// The storage the move empties, which counts as written [PAR-1],
        /// named as [`Self::Write`] names a target.
        written_places: CheckedPlaces,
    },
    /// A literal checked value that is not a scalar constant.
    Literal { result: IrValueId, value: CheckedValue },
    /// A commit of `value` into a place [SET-1].
    Write {
        place: IrPlaceId,
        value: IrValueId,
        in_place: bool,
        new_contents: Vec<IrNewContent>,
        /// The statement declares the binding it writes.
        declares: bool,
        displaces_live_value: bool,
        releases_displaced_storage: bool,
        atomic_read_out: bool,
        /// The places a `set` may write: its target below every place its
        /// reference variable may name in the function [REF-1], with the
        /// values its subscripts captured; empty where the write initializes
        /// a `let`.
        written_places: CheckedPlaces,
    },
    /// A path to a place [REF-1, REF-4]; its result is a path value.
    Borrow {
        result: IrValueId,
        place: IrPlaceId,
        in_place: bool,
        mode: CheckedMode,
        /// Whether forming the path reads the place it names: a ring's
        /// `head` decides the slot of a subscript written in it [REF-1].
        reads_place: bool,
        /// Whether writes through the path are permitted, where the checked
        /// tree records it at the formation [SET-1, EFF-2].
        writable: Option<bool>,
        /// The places a write through the path may reach, where the checked
        /// tree resolves them at the formation [OWN-7]; empty elsewhere.
        write_places: CheckedPlaces,
    },
    /// A reference variable takes a new path [REF-1].
    Rebind {
        root: IrRootId,
        value: IrValueId,
        new_content: IrValueId,
        declares: bool,
    },
    /// One call of a checked function.
    Call {
        result: IrValueId,
        call: Box<IrAnalysisCall>,
    },
    /// A struct, or an enum variant, from its field values.
    Construct {
        result: IrValueId,
        nominal: NominalId,
        variant: Option<u32>,
        fields: Vec<IrValueId>,
    },
    /// Field values out of a struct or the current variant of an enum value,
    /// with the releases of the parts a final `..` covers [WIN-3].
    Destructure {
        value: IrValueId,
        nominal: NominalId,
        variant: Option<u32>,
        fields: Vec<(u32, IrValueId)>,
        covered: Vec<CheckedProjectedDrop>,
    },
    /// The content of `Box` content or a field of a value that is not a place.
    Project {
        result: IrValueId,
        value: IrValueId,
        step: IrStep,
    },
    /// One atomic target's state held for the statement [SHARE-2]. In the
    /// analysis phase `root` is that state's storage, and the borrow and the
    /// rebinding after the hold give the target's binding the path to it; from
    /// the attached phase on `root` is the binding's, whose content is the
    /// state's address.
    Hold {
        root: IrRootId,
        handle: IrValueId,
        /// The key a map entry or entry-set target selects.
        key: Option<IrValueId>,
        new_content: IrValueId,
        /// The target's ordinal in its statement.
        target: u32,
        kept_by_place: bool,
    },
    /// The wait for an atomic statement's guard [SHARE-3].
    Await { guard: IrValueId },
    /// One compiler-derived release of a place's content [STOR-3].
    Release { place: IrPlaceId },
    /// The release of parts of a value no place holds: a discarded
    /// expression result, or the payload fields an own-place match arm's
    /// final `..` covers [STOR-3, WIN-3].
    Discard {
        value: IrValueId,
        drops: Vec<CheckedProjectedDrop>,
    },
    /// The start of a context that makes the call `call` [WAIT-3], in place
    /// of the call. `start` names the start. A bound start's result is
    /// awaited by a [`Self::ContextAwait`]; an unbound one's context releases
    /// it by `drops`.
    ContextStart {
        start: IrValueId,
        call: Box<IrAnalysisCall>,
        bound: bool,
        drops: Vec<CheckedProjectedDrop>,
    },
    /// The result of the bound context `start`, awaited where the checker's
    /// plan joins the spawn statement `statement` [WAIT-3].
    ContextAwait {
        result: IrValueId,
        start: IrValueId,
        statement: IrNodeId,
    },
    /// The join of every context the activation started, before its exit
    /// `exit` [WAIT-3]. Only the expanded phase holds it.
    ContextJoin { result: IrValueId, exit: IrNodeId },
    /// One run-time step of an atomic statement [SHARE-2, SHARE-3]. Only the
    /// expanded phase holds it.
    Atomic(IrAtomicStep),
    /// The wide probe at the header of a byte-walk loop: how many of the
    /// next iterations from `index` below `limit` read a byte of the run at
    /// `run` that is none of `needles`, and so do nothing but step `index`.
    /// Only the expanded phase holds it.
    ByteProbe {
        result: IrValueId,
        run: IrPlaceId,
        index: IrValueId,
        limit: IrValueId,
        needles: Vec<IrProbeNeedle>,
    },
    /// A range split of a counted loop [PAR-2] in place of the loop, whose
    /// blocks are the synthesized chunk `chunk` of the expanded function: the
    /// chunk runs from `lower` to `upper` over the contents of `captures` and,
    /// for a reduction, the content of `accumulator`, and keeps the cells of
    /// the run each of `indexed` names private to each leaf. `result` is the
    /// reduction's value or the map's token; each root the loop carries gets
    /// a new content. Only the expanded phase holds it.
    LoopSplit {
        result: IrValueId,
        chunk: u32,
        lower: IrValueId,
        upper: IrValueId,
        captures: Vec<IrRootId>,
        accumulator: Option<IrRootId>,
        new_contents: Vec<IrNewContent>,
        indexed: Vec<IrIndexedRun>,
    },
    /// A call that a conditional statement makes only where `condition` has
    /// the tag `tag`, handed beside its group's other calls as a call of a
    /// synthesized guard function, which takes the condition and the call's
    /// arguments [PAR-1]. `result` is the guard's unit result; each root the
    /// call may write gets a new content. Only the expanded phase holds it.
    GuardedCall {
        result: IrValueId,
        condition: IrValueId,
        tag: u32,
        call: Box<IrAnalysisCall>,
    },
    /// One proof instruction.
    Proof(IrProof),
}

/// One byte a [`IrAnalysisInstruction::ByteProbe`] compares each read byte
/// with: a literal, or a value read before the probe.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrProbeNeedle {
    Byte(u8),
    Value(IrValueId),
}

/// One run-time step of an atomic statement, placed by expanding its
/// region. A target is named by its holder root, whose hold the
/// representing step turns into the object and its state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrAtomicStep {
    /// The statement's snapshot begins, or begins again on a retry.
    Begin,
    /// The statement's snapshot ends.
    End,
    /// A lazily taken group's taken word, cleared. The result stands for
    /// the word, typed by its content until the word is given its address.
    Flag { result: IrValueId },
    /// Whether the group whose taken word is `flag` is not taken.
    Untaken { result: IrValueId, flag: IrValueId },
    /// The taken word `flag` set to `taken`.
    Mark { flag: IrValueId, taken: bool },
    /// One group taken; `first` when the statement holds nothing before it.
    Take { group: IrAtomicGroup, first: bool },
    /// One group given up. After a false guard, `watched`, the statement
    /// wrote nothing.
    Release { group: IrAtomicGroup, watched: bool },
    /// The watch of one object target, with the wake test a write of its
    /// state checks: a statement's only target, which parks at once, or one
    /// of several entered in the watch `record`.
    Watch {
        target: IrAtomicUnit,
        test: Option<super::IrWakeTest>,
        site: crate::SourceDescription,
        record: Option<crate::IrRecord>,
    },
    /// The watch of a statement with several targets begins.
    WatchBegin { record: crate::IrRecord },
    /// With every group given up, the statement waits until a target its
    /// watch entered is written.
    WatchPark {
        record: crate::IrRecord,
        site: crate::SourceDescription,
    },
    /// The release of each target object the statement counted a handle of.
    Drops { targets: Vec<IrRootId> },
    /// A map target's table, read from the state its hold gave its root, and
    /// how the statement takes it.
    Table { unit: IrAtomicUnit, take: IrTableTake },
    /// The address of the entry the map target `root` names, its binding's
    /// content from here on: given before each statement of the block, and
    /// the guard, that reaches the binding.
    Entry { root: IrRootId, result: IrValueId },
}

/// How an atomic statement takes a map target [SHARE-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrTableTake {
    /// The one entry of `key`, locked directly: a statement's map entry
    /// target alone in its group. `read` when the statement only reads it,
    /// `inserts` when it may add the key, and `stable_absence` when an
    /// absent key must stay absent while the statement takes other targets.
    Entry {
        record: crate::IrRecord,
        key: IrValueId,
        read: bool,
        inserts: bool,
        stable_absence: bool,
    },
    /// A hold of the table: `whole`, the entry of `key`, or the entries of
    /// the key set `set`.
    Hold {
        record: crate::IrRecord,
        whole: bool,
        key: Option<IrValueId>,
        set: Option<IrValueId>,
        read: bool,
    },
}

/// What one lock of an atomic statement covers [SHARE-2, SHARE-3]: a
/// target's object, or, for a map target, its map; or, where a state's maps
/// have locks of their own, one of them.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IrAtomicUnit {
    /// The root whose hold gave the state.
    pub(crate) root: IrRootId,
    /// The map, by its place among the maps the state holds at paths of
    /// struct fields, in declaration order.
    pub(crate) map: Option<u32>,
}

/// The targets of one lock group, in order, each with whether the
/// statement's block or guard may write its state, and the record a group
/// of several targets is taken and given up through.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrAtomicGroup {
    pub(crate) targets: Vec<(IrAtomicUnit, bool)>,
    pub(crate) record: Option<crate::IrRecord>,
}

impl IrAtomicStep {
    fn results(&self) -> Vec<IrValueId> {
        match self {
            Self::Flag { result } | Self::Untaken { result, .. } | Self::Entry { result, .. } => {
                vec![*result]
            }
            Self::Begin
            | Self::Table { .. }
            | Self::End
            | Self::Mark { .. }
            | Self::Take { .. }
            | Self::Release { .. }
            | Self::Watch { .. }
            | Self::WatchBegin { .. }
            | Self::WatchPark { .. }
            | Self::Drops { .. } => Vec::new(),
        }
    }

    fn operand_refs(&self) -> Vec<&IrValueId> {
        match self {
            Self::Untaken { flag, .. } | Self::Mark { flag, .. } => vec![flag],
            Self::Watch { test, .. } => test.iter().flat_map(|test| &test.values).collect(),
            Self::Table {
                take: IrTableTake::Entry { key, .. },
                ..
            } => vec![key],
            Self::Table {
                take: IrTableTake::Hold { key, set, .. },
                ..
            } => key.iter().chain(set).collect(),
            Self::Begin
            | Self::End
            | Self::Flag { .. }
            | Self::Entry { .. }
            | Self::Take { .. }
            | Self::Release { .. }
            | Self::WatchBegin { .. }
            | Self::WatchPark { .. }
            | Self::Drops { .. } => Vec::new(),
        }
    }

    fn operands_mut(&mut self) -> Vec<&mut IrValueId> {
        match self {
            Self::Untaken { flag, .. } | Self::Mark { flag, .. } => vec![flag],
            Self::Watch { test, .. } => test.iter_mut().flat_map(|test| &mut test.values).collect(),
            Self::Table {
                take: IrTableTake::Entry { key, .. },
                ..
            } => vec![key],
            Self::Table {
                take: IrTableTake::Hold { key, set, .. },
                ..
            } => key.iter_mut().chain(set).collect(),
            Self::Begin
            | Self::End
            | Self::Flag { .. }
            | Self::Entry { .. }
            | Self::Take { .. }
            | Self::Release { .. }
            | Self::WatchBegin { .. }
            | Self::WatchPark { .. }
            | Self::Drops { .. } => Vec::new(),
        }
    }
}

impl IrAnalysisInstruction {
    /// The places the instruction may write, by what the checked tree
    /// resolved of a `set`'s target, a move's source and a call's written
    /// actuals; a `let`'s own storage, a rebound reference variable and what
    /// a release ends are not among them. Beside what a call writes through an
    /// actual stand the call and the actual's position.
    pub(crate) fn written_places(&self) -> impl Iterator<Item = (Option<(IrNodeId, usize)>, &CheckedPlaces)> {
        let (own, call) = match self {
            Self::Write { written_places, .. } | Self::Take { written_places, .. } => (Some(written_places), None),
            Self::Call { call, .. } | Self::ContextStart { call, .. } | Self::GuardedCall { call, .. } => {
                (None, Some(call))
            }
            _ => (None, None),
        };
        let passed = call
            .into_iter()
            .flat_map(|call| call.arguments.iter().enumerate().map(|argument| (call.site, argument)))
            .filter_map(|(site, (position, argument))| {
                Some((Some((site, position)), &argument.reference.as_ref()?.written_places))
            });
        let own = own.into_iter().map(|places| (None, places));
        own.chain(passed).filter(|(_, places)| !places.is_empty())
    }

    /// Every value the instruction defines, contents included.
    pub(crate) fn results(&self) -> Vec<IrValueId> {
        match self {
            Self::EntryContent { result, .. }
            | Self::Read { result, .. }
            | Self::Take { result, .. }
            | Self::Literal { result, .. }
            | Self::Borrow { result, .. }
            | Self::Construct { result, .. }
            | Self::Project { result, .. }
            | Self::ContextStart { start: result, .. }
            | Self::ContextAwait { result, .. }
            | Self::ContextJoin { result, .. }
            | Self::ByteProbe { result, .. } => vec![*result],
            Self::Write { new_contents, .. } => {
                new_contents.iter().map(|write| write.content).collect()
            }
            Self::Rebind { new_content, .. } | Self::Hold { new_content, .. } => {
                vec![*new_content]
            }
            Self::Call { result, call } | Self::GuardedCall { result, call, .. } => {
                std::iter::once(*result)
                    .chain(call.new_contents.iter().map(|write| write.content))
                    .collect()
            }
            Self::Destructure { fields, .. } => fields.iter().map(|(_, value)| *value).collect(),
            Self::LoopSplit {
                result,
                new_contents,
                ..
            } => std::iter::once(*result)
                .chain(new_contents.iter().map(|write| write.content))
                .collect(),
            Self::Atomic(step) => step.results(),
            Self::Await { .. } | Self::Release { .. } | Self::Discard { .. } | Self::Proof(_) => {
                Vec::new()
            }
        }
    }

    /// The roots this instruction gives a new content, with that content.
    pub(crate) fn new_contents(&self) -> Vec<IrNewContent> {
        match self {
            Self::EntryContent { result, root } => vec![IrNewContent {
                root: *root,
                content: *result,
            }],
            Self::Write { new_contents, .. } | Self::LoopSplit { new_contents, .. } => {
                new_contents.clone()
            }
            Self::Call { call, .. } | Self::GuardedCall { call, .. } => call.new_contents.clone(),
            Self::Rebind {
                root, new_content, ..
            }
            | Self::Hold {
                root, new_content, ..
            }
            | Self::Atomic(IrAtomicStep::Entry {
                root,
                result: new_content,
            }) => vec![IrNewContent {
                root: *root,
                content: *new_content,
            }],
            Self::Read { .. }
            | Self::Take { .. }
            | Self::Literal { .. }
            | Self::Borrow { .. }
            | Self::Construct { .. }
            | Self::Destructure { .. }
            | Self::Project { .. }
            | Self::Await { .. }
            | Self::Release { .. }
            | Self::Discard { .. }
            | Self::ContextStart { .. }
            | Self::ContextAwait { .. }
            | Self::ContextJoin { .. }
            | Self::Atomic(_)
            | Self::ByteProbe { .. }
            | Self::Proof(_) => Vec::new(),
        }
    }

    /// The place the instruction accesses, whose step values it also reads.
    pub(crate) const fn place(&self) -> Option<IrPlaceId> {
        match self {
            Self::Read { place, .. }
            | Self::Take { place, .. }
            | Self::Write { place, .. }
            | Self::Borrow { place, .. }
            | Self::Release { place }
            | Self::ByteProbe { run: place, .. } => Some(*place),
            Self::EntryContent { .. }
            | Self::Literal { .. }
            | Self::Rebind { .. }
            | Self::Call { .. }
            | Self::Construct { .. }
            | Self::Destructure { .. }
            | Self::Project { .. }
            | Self::Hold { .. }
            | Self::Await { .. }
            | Self::Discard { .. }
            | Self::ContextStart { .. }
            | Self::ContextAwait { .. }
            | Self::ContextJoin { .. }
            | Self::Atomic(_)
            | Self::LoopSplit { .. }
            | Self::GuardedCall { .. }
            | Self::Proof(_) => None,
        }
    }

    /// The place the instruction reaches in its base root's own storage.
    pub(crate) const fn place_in_place(&self) -> Option<IrPlaceId> {
        match self {
            Self::Read {
                place,
                in_place: true,
                ..
            }
            | Self::Take {
                place,
                in_place: true,
                ..
            }
            | Self::Write {
                place,
                in_place: true,
                ..
            }
            | Self::Borrow {
                place,
                in_place: true,
                ..
            } => Some(*place),
            _ => None,
        }
    }

    /// Whether the instruction is a proof instruction, the one kind a content
    /// value may be an operand of.
    pub(crate) const fn is_proof(&self) -> bool {
        matches!(self, Self::Proof(_))
    }

    /// Whether a function of `phase` may hold the instruction: a proof
    /// instruction only before it is attached, a placeholder of the
    /// expanding step only once expanded, the other kinds in every phase
    /// that keeps roots and places.
    pub(crate) const fn admitted_in(&self, phase: IrPhase) -> bool {
        match self {
            Self::Proof(_) => matches!(phase, IrPhase::Analysis),
            Self::ContextJoin { .. }
            | Self::Atomic(_)
            | Self::ByteProbe { .. }
            | Self::LoopSplit { .. }
            | Self::GuardedCall { .. } => matches!(phase, IrPhase::Expanded),
            _ => phase.is_symbolic(),
        }
    }

    /// Every value read directly, apart from the place's step values.
    pub(crate) fn operands(&self) -> Vec<IrValueId> {
        self.operand_refs().into_iter().copied().collect()
    }

    fn operand_refs(&self) -> Vec<&IrValueId> {
        match self {
            Self::EntryContent { .. }
            | Self::Read { .. }
            | Self::Take { .. }
            | Self::Literal { .. }
            | Self::Borrow { .. }
            | Self::Release { .. }
            | Self::ContextJoin { .. }
            | Self::Proof(
                IrProof::Requirement { .. }
                | IrProof::LoopInvariant { .. }
                | IrProof::SourceProof(_)
                | IrProof::Obligation { .. }
                | IrProof::Separation { .. },
            ) => Vec::new(),
            Self::Write { value, .. } | Self::Rebind { value, .. } => vec![value],
            Self::Call { call, .. } | Self::ContextStart { call, .. } => {
                call.arguments.iter().map(|argument| &argument.value).collect()
            }
            Self::GuardedCall { condition, call, .. } => std::iter::once(condition)
                .chain(call.arguments.iter().map(|argument| &argument.value))
                .collect(),
            Self::ContextAwait { start, .. } => vec![start],
            Self::LoopSplit { lower, upper, .. } => vec![lower, upper],
            Self::Atomic(step) => step.operand_refs(),
            Self::Construct { fields, .. } => fields.iter().collect(),
            Self::Destructure { value, .. }
            | Self::Project { value, .. }
            | Self::Discard { value, .. } => vec![value],
            Self::Hold { handle, key, .. } => std::iter::once(handle).chain(key.as_ref()).collect(),
            Self::Await { guard } => vec![guard],
            Self::ByteProbe {
                index,
                limit,
                needles,
                ..
            } => [index, limit]
                .into_iter()
                .chain(needles.iter().filter_map(|needle| match needle {
                    IrProbeNeedle::Value(value) => Some(value),
                    IrProbeNeedle::Byte(_) => None,
                }))
                .collect(),
            Self::Proof(IrProof::Postcondition { value, .. }) => vec![value],
        }
    }

    pub(crate) fn operands_mut(&mut self) -> Vec<&mut IrValueId> {
        match self {
            Self::EntryContent { .. }
            | Self::Read { .. }
            | Self::Take { .. }
            | Self::Literal { .. }
            | Self::Borrow { .. }
            | Self::Release { .. }
            | Self::ContextJoin { .. }
            | Self::Proof(
                IrProof::Requirement { .. }
                | IrProof::LoopInvariant { .. }
                | IrProof::SourceProof(_)
                | IrProof::Obligation { .. }
                | IrProof::Separation { .. },
            ) => Vec::new(),
            Self::Write { value, .. } | Self::Rebind { value, .. } => vec![value],
            Self::Call { call, .. } | Self::ContextStart { call, .. } => call
                .arguments
                .iter_mut()
                .map(|argument| &mut argument.value)
                .collect(),
            Self::GuardedCall { condition, call, .. } => std::iter::once(condition)
                .chain(call.arguments.iter_mut().map(|argument| &mut argument.value))
                .collect(),
            Self::ContextAwait { start, .. } => vec![start],
            Self::LoopSplit { lower, upper, .. } => vec![lower, upper],
            Self::Atomic(step) => step.operands_mut(),
            Self::Construct { fields, .. } => fields.iter_mut().collect(),
            Self::Destructure { value, .. }
            | Self::Project { value, .. }
            | Self::Discard { value, .. } => vec![value],
            Self::Hold { handle, key, .. } => std::iter::once(handle).chain(key.as_mut()).collect(),
            Self::Await { guard } => vec![guard],
            Self::ByteProbe {
                index,
                limit,
                needles,
                ..
            } => [index, limit]
                .into_iter()
                .chain(needles.iter_mut().filter_map(|needle| match needle {
                    IrProbeNeedle::Value(value) => Some(value),
                    IrProbeNeedle::Byte(_) => None,
                }))
                .collect(),
            Self::Proof(IrProof::Postcondition { value, .. }) => vec![value],
        }
    }
}

#[cfg(test)]
mod tests {
    /// The checked types of the analysis phase live in each function's own
    /// table, so the type form that names one leaves every IR type its size.
    #[test]
    fn the_checked_type_form_keeps_ir_types_their_size() {
        assert_eq!(std::mem::size_of::<super::super::IrType>(), 32);
    }
}
