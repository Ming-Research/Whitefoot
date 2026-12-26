//! The typed control-flow IR that lowering builds from the checked program
//! and the target layout and backend read.
//!
//! It records exact value types, nominal construction/projection, direct calls,
//! erased source proofs, and explicit control-flow edges. The value and
//! control-flow representation is target-neutral.
//!
//! Lowering, in its own module, builds and rewrites these records, so the
//! fields it writes are crate-visible; readers use the accessors.
//!
//! One definition holds two phases [`IrPhase`]. The analysis phase
//! ([`analysis`]) is built from a checked function and proved; the run phase
//! is what lowering rewrites it into and the backend reads. [`validate`]
//! checks a function against its phase marker, and [`number`] numbers a
//! lowered function's values in definition order.

pub(crate) mod analysis;
pub(crate) mod number;
pub(crate) mod validate;

pub(crate) use analysis::{
    IrAnalysisArgument, IrAnalysisCall, IrAtomicGroup, IrAtomicStep, IrAtomicUnit, IrAnalysisInstruction, IrAnalysisTables, IrCheckedType,
    IrIndexedRun, IrNewContent, IrNodeId, IrOrigin, IrParameterOf, IrParameterRole, IrPhase, IrPhases, IrPlace,
    IrPlaceId, IrProbeNeedle, IrProof, IrReference, IrRegion, IrRegionId, IrRegionKind, IrRoot, IrRootId,
    IrRootKey, IrStep, IrTableTake,
};
pub(crate) use validate::IrViolation;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct IrValueId(pub(crate) u32);

impl IrValueId {
    pub(crate) fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index).ok().map(Self)
    }

    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.0
    }

    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IrBlockId(pub(crate) u32);

impl IrBlockId {
    pub(crate) fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index).ok().map(Self)
    }

    #[must_use]
    pub const fn ordinal(self) -> u32 {
        self.0
    }

    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IrNominalId(pub(crate) u32);

impl IrNominalId {
    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IrConstantId(pub(crate) u32);

impl IrConstantId {
    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// The complete type of an array or run element, interned in its program's type table.
/// Structural nesting uses handles; only nominal edges can close a type graph.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct IrElement(pub(crate) u32);

impl IrElement {
    pub(crate) const fn index(self) -> usize {
        self.0 as usize
    }
}

/// The content of an [`IrType::Address`]. A typed place may hold inline
/// content, a descriptor, or a handle. Source borrows of descriptors and
/// handles still use their value ABI; a place containing one is distinct
/// from the storage or resource that descriptor or handle denotes.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IrAddressed {
    Unit,
    Bool,
    Integer {
        width: u8,
        signed: bool,
    },
    Float {
        width: u8,
    },
    Nominal(IrNominalId),
    Buffer {
        element: IrElement,
    },
    /// One `Segments<T>` block [TYPE-9], reached only through its cell.
    Segments {
        element: IrElement,
    },
    /// Dense inline array storage reached through a checked borrow or target.
    Array {
        element: IrElement,
        length: u64,
    },
    /// One inline window [TYPE-9]. A constant-capacity `Slots` or `Ring` is
    /// inline storage in its owner exactly as a struct is, so a reference to
    /// one is the address of that storage rather than a copy of the window.
    Window {
        shape: IrWindowShape,
        element: IrElement,
        capacity: Option<u64>,
    },
    /// One `KeySet` place [SHARE-1].
    KeySet,
    /// The entries a key set names in a map [SHARE-2], as a place below an
    /// [`IrType::EntriesReference`] starts from them. They are scattered over
    /// the map, so no storage holds them and no value is their address.
    Entries {
        element: IrElement,
    },
}

impl IrAddressed {
    pub const fn ty(self) -> IrType {
        match self {
            Self::Unit => IrType::Unit,
            Self::Bool => IrType::Bool,
            Self::Integer { width, signed } => IrType::Integer { width, signed },
            Self::Float { width } => IrType::Float { width },
            Self::Nominal(id) => IrType::Nominal(id),
            Self::Buffer { element } => IrType::Buffer { element },
            Self::Segments { element } => IrType::Segments { element },
            Self::KeySet => IrType::KeySet,
            Self::Entries { element } => IrType::Entries { element },
            Self::Array { element, length } => IrType::Array { element, length },
            Self::Window {
                shape,
                element,
                capacity,
            } => IrType::Window {
                shape,
                element,
                capacity,
            },
        }
    }

    pub(crate) const fn of(ty: IrType) -> Option<Self> {
        Some(match ty {
            IrType::Unit => Self::Unit,
            IrType::Bool => Self::Bool,
            IrType::Integer { width, signed } => Self::Integer { width, signed },
            IrType::Float { width } => Self::Float { width },
            IrType::Nominal(id) => Self::Nominal(id),
            IrType::Buffer { element } => Self::Buffer { element },
            IrType::Segments { element } => Self::Segments { element },
            IrType::KeySet => Self::KeySet,
            IrType::Entries { element } => Self::Entries { element },
            IrType::Range { .. }
            | IrType::Run { .. }
            | IrType::EntriesReference { .. }
            | IrType::RuntimeBoxPayload { .. } => return None,
            IrType::Array { element, length } => Self::Array { element, length },
            IrType::Window {
                shape,
                element,
                capacity,
            } => Self::Window {
                shape,
                element,
                capacity,
            },
            IrType::Address(_) | IrType::Checked(_) => return None,
        })
    }
}

/// [PROV-6, STOR-3] which release action a store-backed run's own reclamation
/// is, carried into the IR because the region that decided it is erased there.
///
/// The checker fixes this from the store region's declaration alone
/// [`crate::semantic::CheckedReleaseClass`]; nothing after that point
/// rediscovers it, and no lowering may infer one action from a type shape.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IrReleaseClass {
    /// [SHARE-1] release a frozen handle; the last handle releases the value.
    Frozen,
    /// A free to the general store the run was taken from.
    General,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IrType {
    Unit,
    Bool,
    Integer {
        width: u8,
        signed: bool,
    },
    Float {
        width: u8,
    },
    Nominal(IrNominalId),
    Address(IrAddressed),
    Array {
        element: IrElement,
        length: u64,
    },
    /// One runtime-capacity `Array<T>` block [TYPE-9].
    ///
    /// The block is `[len | elements]` in one allocation, exactly as a
    /// runtime-capacity `Slots` block is `[len | cap | slots]`
    /// (compiler/storage-representation): an `Array`'s `len` equals its `cap`
    /// [WIN-1], so the one runtime number is stored once. [TYPE-9] admits the
    /// shape only as `Box` content, so the block is reached only by pointer —
    /// the `Box` value is that pointer — and no value of this type is ever
    /// copied, passed, or stored.
    Buffer {
        element: IrElement,
    },
    /// One `Segments<T>` block [TYPE-9]: `[len | bounds | elements]` in one
    /// allocation, where `bounds` is `len + 1` element offsets beginning at
    /// zero and the elements begin at the first offset past the bounds that
    /// the element type's alignment admits (compiler/storage-representation).
    /// Like a runtime-capacity `Array`, it is only `Box` content and is only
    /// ever reached by pointer. Its elements are copy [OP-13], so releasing it
    /// is one free.
    Segments {
        element: IrElement,
    },
    /// One `&[T]` range reference [REF-4]: a pointer to the first element of
    /// the range and the element count, which is its one measure [MSR-1].
    /// It is a reference kind and not a type [TYPE-8], so no storage ever
    /// holds one and nothing is ever released through one.
    /// Noncontiguous range: directory pointer, logical start and length.
    Run {
        element: IrElement,
    },
    Range {
        element: IrElement,
    },
    /// One compiler-synthesized task capture of the first element address of
    /// a runtime-capacity `Array` block. The pointer may be one-past for an
    /// empty array, so it is not an [`IrType::Address`] and cannot be loaded
    /// or stored through directly. Its nominal identifies the ordinary Box
    /// owner that [`IrOperation::RuntimeBoxOwner`] may reconstruct.
    RuntimeBoxPayload {
        nominal: IrNominalId,
    },
    /// One `KeySet` [SHARE-1]: its key count, the type's one measure, then a
    /// pointer to the runtime's store of its keys and payloads, `{ i64, ptr }`.
    KeySet,
    /// `Entries<V>`, the entries a key set names in a map [SHARE-2]: the
    /// referent of an [`Self::EntriesReference`]. No value or storage has
    /// this type.
    Entries {
        element: IrElement,
    },
    /// One `&Entries<V>` reference: where the entries are held, the position
    /// of the set's first key there, the set's count when the reference was
    /// formed and the set's address, `{ ptr, i64, i64, ptr }`. Entries
    /// selected for a write, or taken by a statement's header, are at their
    /// positions in the hold the first word names. Entries selected to be
    /// read were not materialized: the first word is then the table, the
    /// position [`crate::backend::TABLE_READ_FIRST`], and each access looks
    /// its key up. The count is carried, not read from the set: a call that
    /// takes the reference and also writes the set is accepted, and would
    /// otherwise index past the entries selected.
    /// Like a range it is a reference kind, so no storage ever holds one.
    EntriesReference {
        element: IrElement,
    },
    /// One `Slots<T, N>`, `Slots<T>`, `Ring<T, N>` or `Ring<T>` [TYPE-9].
    ///
    /// The layout is header-first so that the inline and the boxed placement
    /// of one shape share one address computation
    /// (compiler/storage-representation): a `Slots` is `{ i64 len, slots }`
    /// and a `Ring` is `{ i64 len, i64 head, slots }`, with a
    /// runtime-capacity block carrying `cap` after `len` and a
    /// constant-capacity one storing no capacity at all. The two shapes are
    /// two emitted types so that neither carries a word no measure of it
    /// needs.
    Window {
        shape: IrWindowShape,
        element: IrElement,
        /// `Some` is the constant-capacity inline placement; `None` is the
        /// runtime-capacity block, which [TYPE-9] admits only as `Box`
        /// content and which is therefore only ever reached by pointer.
        capacity: Option<u64>,
    },
    /// An analysis-phase type: one checked type in the function's own table
    /// [`IrAnalysisTables::types`], which a symbolic type or const can stand
    /// in. No run-phase function holds one.
    Checked(IrCheckedType),
}

/// Which of [TYPE-9]'s two window shapes an [`IrType::Window`] is.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IrWindowShape {
    /// Address-stable paged window, runtime-capacity only.
    Paged,
    /// The window begins at slot zero and the block stores no `head`.
    Slots,
    /// The window begins at `head` and wraps modulo `cap` [WIN-1].
    Ring,
}

/// Whether a value of this type derives any release work at all [STOR-3].
///
/// This is the single reading of "does dropping this value do something": the
/// target stage asks it to decide whether a drop emits a cleanup. A `None`
/// answer is a malformed nominal
/// reference, which each caller reports in its own vocabulary; no caller may
/// read it as "no release", because unknown must never be silently inert.
pub(crate) fn type_derives_release(
    nominals: &[IrNominal],
    elements: &[IrType],
    ty: IrType,
) -> Option<bool> {
    crate::release::has_release(ty, crate::release::ReleaseQuery::Scope, |current| {
        use crate::release::ReleaseShape;
        Ok::<_, ()>(match current {
            IrType::KeySet => ReleaseShape::KeySet,
            IrType::Nominal(id) => match nominals.get(id.index()).ok_or(())?.kind() {
                IrNominalKind::Box { .. } => ReleaseShape::Box,
                IrNominalKind::Shared { .. } => ReleaseShape::Shared,
                IrNominalKind::Struct { fields } => {
                    ReleaseShape::Owned(fields.iter().map(IrField::ty).collect())
                }
                IrNominalKind::Enum { variants } => ReleaseShape::Owned(
                    variants
                        .iter()
                        .flat_map(IrVariant::fields)
                        .map(IrField::ty)
                        .collect(),
                ),
                IrNominalKind::Opaque => ReleaseShape::Empty,
            },
            IrType::Window {
                shape: IrWindowShape::Paged,
                ..
            } => ReleaseShape::Paged,
            IrType::Array { element, length } => ReleaseShape::Repeated {
                element: *elements.get(element.index()).ok_or(())?,
                statically_empty: length == 0,
                runtime_backing: false,
            },
            IrType::Window {
                element, capacity, ..
            } => ReleaseShape::Repeated {
                element: *elements.get(element.index()).ok_or(())?,
                statically_empty: capacity == Some(0),
                runtime_backing: capacity.is_none(),
            },
            IrType::Buffer { element } | IrType::Segments { element } => ReleaseShape::Repeated {
                element: *elements.get(element.index()).ok_or(())?,
                statically_empty: false,
                runtime_backing: true,
            },
            IrType::Entries { element }
            | IrType::EntriesReference { element }
            | IrType::Run { element }
            | IrType::Range { element } => {
                ReleaseShape::Borrowed(*elements.get(element.index()).ok_or(())?)
            }
            IrType::Address(_)
            | IrType::RuntimeBoxPayload { .. }
            | IrType::Unit
            | IrType::Bool
            | IrType::Integer { .. }
            | IrType::Float { .. } => ReleaseShape::Empty,
            IrType::Checked(_) => return Err(()),
        })
    })
    .ok()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrField {
    pub(crate) ty: IrType,
}

impl IrField {
    pub const fn ty(&self) -> IrType {
        self.ty
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrVariant {
    pub(crate) tag: u32,
    pub(crate) fields: Vec<IrField>,
}

impl IrVariant {
    pub const fn tag(&self) -> u32 {
        self.tag
    }

    pub fn fields(&self) -> &[IrField] {
        &self.fields
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrNominalKind {
    Struct {
        fields: Vec<IrField>,
    },
    Enum {
        variants: Vec<IrVariant>,
    },
    Box {
        referent: IrType,
        /// [PROV-6, STOR-3, SHARE-1] owned-cell or frozen-handle release.
        /// Frozen content is immutable and released only by its last handle.
        release: IrReleaseClass,
    },
    /// An ordinary opaque nominal supplied by PRE-1.
    Opaque,
    /// [SHARE-1] a handle to a shared object: one pointer to the object,
    /// whose state of type `state` the runtime keeps behind its header; or a
    /// keyed table whose values have type `state`, one pointer to the
    /// runtime's index, as `shape` says.
    Shared {
        state: IrType,
        shape: IrShared,
    },
}

/// [SHARE-1] which shared nominal a `Shared` kind is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrShared {
    /// `Shared<T>`: the state lives behind the object's header.
    Object,
    /// `ConcurrentHashMap<V>`: every entry is an `entry`, the `Option<V>` the
    /// runtime keeps a slot of in each of the table's nodes.
    Map { entry: IrType },
}

/// A record a statement keeps in its frame for the runtime
/// (compiler/waiting-contexts/state-locks): the lock of one entry, a hold of
/// a table's entries, or a guard's watch. A function numbers its records; the
/// backend reserves each once in the frame, so a statement inside a loop
/// reuses its own.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct IrRecord {
    pub(crate) index: u32,
    pub(crate) kind: IrRecordKind,
}

impl IrRecord {
    #[must_use]
    pub const fn index(self) -> u32 {
        self.index
    }

    #[must_use]
    pub const fn kind(self) -> IrRecordKind {
        self.kind
    }
}

/// What an [`IrRecord`] holds, which fixes its size.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum IrRecordKind {
    AtomicGroup { count: u32 },
    TableEntry,
    TableHold,
    Watch,
    /// The list of maps a statement clears.
    Cleared,
}

/// What an exclusive write of a map's entry tells the runtime of the
/// references into the map, so that it can remove the entries earlier writes
/// left `None` once no reference names them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrOwnAccess {
    /// A named reference takes the entry's address and may outlive the
    /// statement.
    pub(crate) keep: bool,
    /// No reference the running statement took for itself alone is still in
    /// use.
    pub(crate) passed: bool,
    /// No named reference to an entry of the map may still be used.
    pub(crate) unkept: bool,
}

impl IrOwnAccess {
    /// The runtime's word for it (`concurrent_map.h`, `WF_CMAP_OWN_*`).
    pub(crate) const fn bits(self) -> u32 {
        self.keep as u32 | (self.passed as u32) << 1 | (self.unkept as u32) << 2
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrNominal {
    pub(crate) name: String,
    /// The stable part of the type's link-visible name [MOD-8].
    pub(crate) link_name: String,
    /// The type's module-qualified spelling, when it has one.
    pub(crate) stable: Option<String>,
    pub(crate) id: IrNominalId,
    pub(crate) kind: IrNominalKind,
    /// Word count from the composition-wide dispatch layout plan.
    /// Zero until backend planning, before physical layout and emission.
    pub(crate) handler_words: u32,
}

impl IrNominal {
    /// The ordinary declaration name, which tests read.
    #[cfg(test)]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The stable part of this type's link-visible name: the digest of its
    /// module-qualified spelling, so an unchanged fragment keeps its text
    /// when another type is added or removed [MOD-8].
    pub fn link_name(&self) -> &str {
        &self.link_name
    }

    /// The type's module-qualified spelling, `std.process.Inputs` for a
    /// standard library type [MOD-10], which names it apart from any
    /// program type of the same name.
    pub fn stable_spelling(&self) -> Option<&str> {
        self.stable.as_deref()
    }

    pub const fn id(&self) -> IrNominalId {
        self.id
    }

    pub const fn kind(&self) -> &IrNominalKind {
        &self.kind
    }

    pub fn is_tag_only_enum(&self) -> bool {
        matches!(
            &self.kind,
            IrNominalKind::Enum { variants }
                if variants.iter().all(|variant| variant.fields.is_empty())
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrEnumType {
    Bool,
    Nominal(IrNominalId),
    /// An analysis-phase enum, by its checked nominal; no run-phase function
    /// holds one.
    Source(crate::semantic::model::NominalId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrIntegerOperation {
    AddWrap,
    SubtractWrap,
    MultiplyWrap,
    AddExact,
    SubtractExact,
    MultiplyExact,
    AddDefined,
    SubtractDefined,
    MultiplyDefined,
    AddChecked,
    SubtractChecked,
    MultiplyChecked,
    DivideChecked,
    RemainderChecked,
    DivideExact,
    RemainderExact,
    DivideDefined,
    RemainderDefined,
    AbsoluteWrap,
    AbsoluteExact,
    AbsoluteDefined,
    AbsoluteChecked,
    NegateWrap,
    NegateExact,
    NegateDefined,
    NegateChecked,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    ShiftLeftWrap,
    ShiftRightWrap,
    ShiftLeftExact,
    ShiftRightExact,
    ShiftLeftDefined,
    ShiftRightDefined,
    RotateLeft,
    RotateRight,
    PopulationCount,
    LeadingZeros,
    TrailingZeros,
    ByteSwap,
    MultiplyHigh,
    AddSaturating,
    SubtractSaturating,
    MultiplySaturating,
    Minimum,
    Maximum,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrBooleanOperation {
    And,
    Or,
    ExclusiveOr,
    Not,
}

/// The source-selected conversion contract, retained independently of its
/// concrete endpoints and result representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrConversionMode {
    Exact,
    Checked,
    Defined,
    Wrap,
    /// Total rounding into a float destination [OP-6]. It shares the exact
    /// conversion's instruction sequence, which rounds to nearest, ties to
    /// even, in the default floating-point environment [OP-8].
    Nearest,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrFloatOperation {
    AddStrict,
    SubtractStrict,
    MultiplyStrict,
    DivideStrict,
    Equal,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    NotEqual,
    Negate,
    Absolute,
    CopySign,
    Minimum,
    Maximum,
    Floor,
    Ceil,
    Truncate,
    RoundEven,
    Remainder,
    SquareRootStrict,
    FusedMultiplyAddStrict,
    Infinity,
    Nan,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrConstant {
    Unit,
    Bool(bool),
    Integer { ty: IrType, bits: u64 },
    Float { ty: IrType, bits: u64 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrGlobalValue {
    Scalar(IrConstant),
    Array(Vec<IrGlobalValue>),
    /// One struct-typed rodata constant [CONST-2 candidate]: complete field
    /// values in declared order.
    Struct(Vec<IrGlobalValue>),
    /// One enum-typed constant [CONST-2]: the tag of its variant and that
    /// variant's complete payload in declared order.
    Enum { tag: u32, fields: Vec<IrGlobalValue> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrGlobalConstant {
    pub(crate) id: IrConstantId,
    pub(crate) name: String,
    /// The stable part of the constant's link-visible name [MOD-8].
    pub(crate) link_name: String,
    pub(crate) ty: IrType,
    pub(crate) value: IrGlobalValue,
}

impl IrGlobalConstant {
    pub const fn id(&self) -> IrConstantId {
        self.id
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The stable part of this constant's link-visible name [MOD-8].
    pub fn link_name(&self) -> &str {
        &self.link_name
    }

    pub const fn ty(&self) -> IrType {
        self.ty
    }

    pub const fn value(&self) -> &IrGlobalValue {
        &self.value
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrTargetDomainObligation {
    RuntimeSizedAllocation,
    ElementAddress,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrRuntimeTargetObligations {
    allocation: IrTargetDomainObligation,
    element_address: IrTargetDomainObligation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrLayoutMagnitude {
    Finite(u64),
    AboveU64,
}

impl IrLayoutMagnitude {
    pub(crate) const fn permits(self, actual: u64) -> bool {
        match self {
            Self::Finite(ceiling) => actual <= ceiling,
            Self::AboveU64 => true,
        }
    }
}

/// The complete [OP-9] and [STOR-6] record one runtime-capacity allocation
/// carries: the language layout ceiling its stored type must stay under, and
/// its target-domain obligations. Its count carries no bound: the emitted
/// operation checks the size it computes [OP-9].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrAllocationObligations {
    pub layout_ceiling: IrLayoutCeiling,
    pub target_domains: IrRuntimeTargetObligations,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrLayoutCeiling {
    pub size: IrLayoutMagnitude,
    pub align: u64,
    pub stride: IrLayoutMagnitude,
}

impl IrRuntimeTargetObligations {
    pub(crate) const fn is_complete(self) -> bool {
        matches!(
            (self.allocation, self.element_address),
            (
                IrTargetDomainObligation::RuntimeSizedAllocation,
                IrTargetDomainObligation::ElementAddress
            )
        )
    }

    /// The record one runtime-capacity allocation carries [STOR-6].
    pub(crate) const fn runtime_sized() -> Self {
        Self {
            allocation: IrTargetDomainObligation::RuntimeSizedAllocation,
            element_address: IrTargetDomainObligation::ElementAddress,
        }
    }
}

/// The [MSR-1] measure one reader row loads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrMeasure {
    /// Heap bytes retained by a KeySet.
    Bytes,
    /// Number of pages holding initialized elements.
    Pages,
    Length,
    Capacity,
    Head,
}

impl IrMeasure {
    /// A declared [PRE-1, MSR-1] measure fixed by the source type.
    /// Its readonly reference may share immutable target storage [STOR-7].
    pub(crate) const fn type_constant(self, ty: IrType) -> Option<u64> {
        match (self, ty) {
            (Self::Length, IrType::Array { length, .. }) => Some(length),
            (
                Self::Capacity,
                IrType::Window {
                    capacity: Some(capacity),
                    ..
                },
            ) => Some(capacity),
            _ => None,
        }
    }

    /// The actual descriptor word of a declared [PRE-1, MSR-2] measure.
    /// Type-constant fields use immutable target storage instead, and
    /// [MSR-1] derived observations never name addressable descriptor storage.
    pub(crate) const fn descriptor_field(self, ty: IrType) -> Option<u32> {
        match (self, ty) {
            (Self::Length, IrType::Buffer { .. } | IrType::Segments { .. } | IrType::KeySet)
            | (Self::Length, IrType::Window { .. }) => Some(0),
            (Self::Capacity, IrType::Window { capacity: None, .. }) => Some(1),
            (
                Self::Head,
                IrType::Window {
                    shape: IrWindowShape::Ring,
                    capacity: Some(_),
                    ..
                },
            ) => Some(1),
            (
                Self::Head,
                IrType::Window {
                    shape: IrWindowShape::Ring,
                    capacity: None,
                    ..
                },
            ) => Some(2),
            _ => None,
        }
    }
}

/// Which of [BLK-3]'s four boundary operations one run operation is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrBoundary {
    PlaceBack,
    PlaceFront,
    TakeBack,
    TakeFront,
}

impl IrBoundary {
    /// Whether this row moves the front boundary, which is the one that can
    /// leave `head` nonzero [MSR-1].
    #[must_use]
    pub const fn front(self) -> bool {
        matches!(self, Self::PlaceFront | Self::TakeFront)
    }

    /// Whether this row places a value rather than removing one.
    #[must_use]
    pub const fn places(self) -> bool {
        matches!(self, Self::PlaceBack | Self::PlaceFront)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrPlaceStep {
    /// A field of directly stored nominal content.
    Field { nominal: IrNominalId, field: u32 },
    /// A declared readonly [PRE-1, MSR-2] field, using immutable target
    /// storage when its value is fixed by the source type.
    Measure { measure: IrMeasure },
    /// The allocation payload reached through a stored Box owner slot.
    BoxReferent { nominal: IrNominalId },
    /// One payload field of an enum in directly addressed storage.
    EnumVariant {
        nominal: IrNominalId,
        variant: u32,
        field: u32,
    },
    /// An initialized run element selected by its checked logical offset.
    RunElement {
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// An initialized legacy array element, without run descriptor words.
    ArrayElement {
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// One runtime-capacity Array element after its descriptor word.
    BufferElement {
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
}

/// A total, nonnegative estimate evaluated only for a parallel split budget.
/// Its leaves are existing scalar captures or descriptor lengths, never
/// element reads or user calls. Arithmetic saturates rather than overflowing.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum IrWorkEstimate {
    Constant(u64),
    Value(IrValueId),
    Length(IrValueId),
    /// The runtime Array length behind an original, read-only Box reference
    /// formal, or its exact capture in a synthesized chunk. The marker on
    /// `IrFunction` supplies the no-write fact; the observation must also
    /// originate in an exhibited typed Array-length read. An address or a
    /// captured Box owner alone does not authorize the observation.
    BoxArrayLength(IrValueId),
    Sum(Vec<Self>),
    Product(Box<Self>, Box<Self>),
    Difference(Box<Self>, Box<Self>),
    /// The divisor is a positive compiler constant.
    Quotient(Box<Self>, u64),
}

/// [SHARE-3] A wake test: a condition over one object target's state that
/// the statement's guard implies, which the runtime evaluates for the watch
/// after a statement writes the object (compiler/waiting-contexts/state-locks).
///
/// `values[0]` is the address of the target's state; every other value is a
/// scalar's address in that state or an operand the registration captures,
/// which atoms name by position. `program` combines the atoms in postfix
/// order. A callback instead receives the state and captured scalar values
/// in `values[1..]`, with no atom program. A guard that implies nothing
/// checkable by either representation has no test.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrWakeTest {
    pub(crate) values: Vec<IrValueId>,
    pub(crate) atoms: Vec<IrWakeAtom>,
    pub(crate) program: Vec<IrWakeCode>,
    /// An ordinary, nonwaiting Bool function whose first argument is the
    /// current state address and whose remaining arguments are captured
    /// scalars. Mutually exclusive with the atom program.
    pub(crate) callback: Option<u32>,
}

/// One comparison of a wake test: the scalar at `field`'s address against
/// `operand`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrWakeAtom {
    pub(crate) field: usize,
    pub(crate) comparison: IrWakeComparison,
    pub(crate) operand: IrWakeOperand,
}

/// The right side of a wake atom, by position in [`IrWakeTest`]'s values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrWakeOperand {
    /// A value of the scalar's type, captured when the watch registers.
    Value(usize),
    /// The address of another scalar of the same type in the same state.
    Field(usize),
}

/// A wake atom's comparison, with the scalar on the left.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrWakeComparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// One postfix code of a wake test's program.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrWakeCode {
    /// The value of the atom at this position.
    Atom(u8),
    /// Both of the two values before.
    And,
    /// Either of the two values before.
    Or,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrOperation {
    Constant(IrConstant),
    Call {
        function: u32,
        arguments: Vec<IrValueId>,
    },
    /// [WAIT-3] starts `function`, a synthesized wrapper taking exactly
    /// `arguments` by value and returning `Unit`, in a context of its own;
    /// the activation continues without waiting for it. Defines `Unit`.
    ContextStart {
        function: u32,
        arguments: Vec<IrValueId>,
    },
    /// [WAIT-3] waits until every context this activation started has
    /// finished. It stands before every exit of an activation that starts
    /// one. Defines `Unit`.
    ContextJoin {
        /// Static presentation only; never a scheduling input.
        site: crate::SourceDescription,
    },
    /// [WAIT-3] starts `function`, a synthesized wrapper taking exactly
    /// `arguments` by value and returning the spawned call's result, in a
    /// context of its own whose result the starting activation keeps. Defines
    /// `Unit`; [`Self::ContextAwait`] names this value to read the result.
    ContextStartBound {
        function: u32,
        arguments: Vec<IrValueId>,
    },
    /// Waits for the context identified by `start` to finish and defines
    /// its result. The source join plan [WAIT-3] places this operation at
    /// the entry to an executable statement or at block end.
    ContextAwait {
        start: IrValueId,
        /// Static presentation only; never a scheduling input.
        site: crate::SourceDescription,
    },
    Integer {
        operation: IrIntegerOperation,
        operand_type: IrType,
        arguments: Vec<IrValueId>,
    },
    Float {
        operation: IrFloatOperation,
        operand_type: IrType,
        arguments: Vec<IrValueId>,
    },
    NumericConversion {
        mode: IrConversionMode,
        source_type: IrType,
        destination_type: IrType,
        value: IrValueId,
    },
    Reinterpret {
        source_type: IrType,
        destination_type: IrType,
        value: IrValueId,
    },
    Boolean {
        operation: IrBooleanOperation,
        arguments: Vec<IrValueId>,
    },
    ValueEquality {
        equal: bool,
        operand_type: IrType,
        arguments: [IrValueId; 2],
    },
    ArrayFill {
        value: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// BLK-3's consuming conversion between a full fixed run and its dense
    /// array. Source and result have identical element type and extent.
    FullArrayConversion {
        value: IrValueId,
    },
    /// One discharged source subscript read [OP-4] of the inline array
    /// `root`: the checker has already derived the bounds obligation, so no
    /// runtime branch is emitted in any build mode; the offset is consumed
    /// directly.
    ArrayIndex {
        root: IrValueId,
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// [OP-13] `box_array_filled<T>(count, value)`: one runtime-capacity
    /// `Array<T>` block and the cell that owns it.
    ///
    /// The block is `[len | elements]` in one allocation, so the defined
    /// value is the cell's own `Box` pointer and the block pointer at once
    /// (compiler/storage-representation). One `malloc` builds it, one `free`
    /// reclaims it, and every element address is one `inbounds`
    /// `getelementptr` into it.
    BufferFill {
        nominal: IrNominalId,
        length: IrValueId,
        value: IrValueId,
        layout_ceiling: IrLayoutCeiling,
        target_domains: IrRuntimeTargetObligations,
    },
    /// [OP-13] `box_segments_filled`: one `Segments<T>` block whose bounds
    /// are the running sums of `lengths` and whose every element holds
    /// `value`, and the cell that owns it, which is the same pointer. The
    /// element total and the block's size are computed with checked
    /// arithmetic, and a size the target cannot allocate is heap exhaustion
    /// [OP-9]; target qualification holds the element's layout to its
    /// language ceiling.
    SegmentsFill {
        nominal: IrNominalId,
        lengths: IrValueId,
        value: IrValueId,
        layout_ceiling: IrLayoutCeiling,
    },
    /// [MSR-1] a `Segments` block's one measure, its segment count.
    PagedPageLen {
        element: IrElement,
    },
    PagedPage {
        paged: IrValueId,
        index: IrValueId,
    },
    SegmentsMeasure {
        segments: IrValueId,
    },
    /// [REF-4] the range reference over segment `index`, whose bound
    /// `index < len` was discharged before this operation exists [OP-4].
    SegmentSlice {
        segments: IrValueId,
        index: IrValueId,
    },
    /// [REF-4] the range reference over every element in segment order.
    SegmentsAll {
        segments: IrValueId,
    },
    /// [BLK-2] `fixed_vector`: one frame-resident run of the defined type's own
    /// capacity, whose window is empty. Every slot is raw and the two
    /// descriptor words are zero.
    /// [OP-13] `slots_new` and `ring_new`: the empty window over `N` raw
    /// slots. The value is the zero aggregate, so `len` and, on a `Ring`,
    /// `head` both start at zero, which is exactly what the two records'
    /// `ensures` publish.
    Window,
    /// [MSR-1] one measure of a window, read as its [OP-15] member reader
    /// loads it. A cell the measure table fixes as a constant never reaches
    /// here.
    ContainerMeasure {
        measure: IrMeasure,
        container: IrValueId,
    },
    /// One discharged source subscript read of a run [OP-4, WIN-1]: the
    /// offset is a logical one and the storage read is slot
    /// `(head + i) mod cap`. See [`Self::ArrayIndex`] for the discharge.
    RunIndex {
        run: IrValueId,
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// [OP-10] place one element at a window boundary and move that boundary.
    RunBoundary {
        row: IrBoundary,
        run: IrValueId,
        /// The placed element. Takes use the complete `RunTaken` operation.
        value: Option<IrValueId>,
    },
    /// [OP-10] take one element and move the window boundary. The physical
    /// element address is captured before changing the descriptor; no source
    /// observation occurs between that change and reading the captured slot.
    RunTaken {
        row: IrBoundary,
        run: IrValueId,
    },
    /// [OP-10] the one shift `insert_at` and `remove_at` each perform over
    /// `window.filled`, followed by the boundary move that shift makes room
    /// for or closes.
    ///
    /// `open` shifts every element at `index ..` up by one slot and raises
    /// `len`; its complement shifts every element above `index` down by one
    /// and lowers `len`. On a `Slots` the window is contiguous and the shift
    /// is one memmove; on a `Ring` the window may wrap and the shift walks
    /// the logical indices in the order that never overwrites an unread
    /// slot [WIN-1].
    RunShift {
        run: IrValueId,
        index: IrValueId,
        open: bool,
    },
    /// [OP-10] `insert_at`'s placement into the slot [`Self::RunShift`] just
    /// opened. The boundary has already moved, so the slot is inside the
    /// window and the store is an ordinary element write.
    RunInsert {
        run: IrValueId,
        index: IrValueId,
        value: IrValueId,
    },
    /// [OP-10] the run of elements `append` and `split_off` each move between
    /// two windows: `source[index ..]` moves to `destination.free`,
    /// `source.len` becomes `index`, and `destination.len` grows by the
    /// moved count. `append` is this row at index zero.
    RunTransfer {
        destination: IrValueId,
        source: IrValueId,
        index: IrValueId,
    },
    /// [OP-10] `clear`: every element of the window's old `len` takes its
    /// compiler-derived release in ascending logical order [PROV-6], then
    /// `len` becomes zero. The storage, `cap`, a Ring's `head` and a Paged's
    /// pages are kept, and nothing is allocated. An element type whose release
    /// action is empty visits no element, so the operation is the boundary
    /// store alone; an already empty window, the shared empty header among
    /// them [STOR-1], is not written at all.
    RunClear {
        run: IrValueId,
    },
    /// [OP-13] one runtime-capacity window block and the cell that owns it:
    /// `[len | cap | head? | slots]` with an empty window
    /// (compiler/storage-representation). The value is the cell pointer.
    WindowBlockNew {
        nominal: IrNominalId,
        capacity: IrValueId,
        obligations: IrAllocationObligations,
    },
    /// [OP-10] `grow`: the cell's content is remade whole at the new
    /// capacity. One allocation, one copy of the header and the filled
    /// slots, one free, and the cell's pointer slot takes the new block
    /// (compiler/storage-representation).
    WindowGrow {
        nominal: IrNominalId,
        cell: IrValueId,
        capacity: IrValueId,
        obligations: IrAllocationObligations,
    },
    /// Release only one cell's own storage. [OP-14] uses this after proving a
    /// boxed window empty; an owned-path take uses it after the checked cleanup
    /// plan has accounted for the cell's split content [WIN-3, STOR-3].
    CellFree {
        nominal: IrNominalId,
        value: IrValueId,
    },
    /// One semantics-preserving wide-probe step over a `u8` buffer.
    ///
    /// Computes how many upcoming iterations of a recognized byte-walk loop
    /// are provably no-ops: the count of leading bytes at `index ..` that
    /// match no needle, but only when `index + 16 <= min(limit, length)`
    /// bounds both the walk's exit guard and every skipped read; otherwise 0.
    /// Every byte at which anything observable can happen — a needle hit or
    /// the exit bound — therefore reaches the unchanged scalar body. The probe
    /// itself reads only bytes its internal guard proves in bounds.
    BufferProbeSkip {
        buffer: IrValueId,
        index: IrValueId,
        limit: IrValueId,
        needles: Vec<IrValueId>,
    },
    SliceFromBuffer {
        buffer: IrValueId,
    },
    /// [REF-4] one range reference over typed owner storage: a run's
    /// initialized window [WIN-1] or a complete array with its type's length
    /// and zero head.
    ///
    /// The window is `len` slots beginning at `head`, and the row's own
    /// requirement `vector.head <= vector.cap` was discharged before
    /// this operation exists, so the window is one contiguous range and the
    /// descriptor is the slot at `head` together with `len`.
    /// A Paged window instead produces a Run's directory, zero origin and
    /// initialized length; slicing changes its origin and count without
    /// assuming that its elements occupy one contiguous allocation.
    ///
    /// `measured` says whether the descriptor states the window's length. A
    /// subrange takes its length from its own endpoints, so the descriptor it
    /// is cut from is formed without reading the window's, and states zero.
    SliceFromRun {
        run: IrValueId,
        measured: bool,
    },
    /// A statically proved relative subrange of an existing descriptor.
    SliceRange {
        slice: IrValueId,
        start: IrValueId,
        end: IrValueId,
    },
    /// Address a checked indexed family cell. Private storage is dense;
    /// source storage uses the projection's element stride and field offset.
    IndexedAddress {
        slice: IrValueId,
        offset: IrValueId,
        private: IrValueId,
        projection: IrIndexedProjection,
        private_type: IrType,
        target_domain: IrTargetDomainObligation,
    },
    /// Split a private slab using its dense value stride, irrespective of the
    /// source element type recorded on the descriptor.
    IndexedRange {
        slice: IrValueId,
        start: IrValueId,
        end: IrValueId,
        private_type: IrType,
    },
    /// A singleton block-pointer directory borrowing the source allocation.
    /// Split sites replace it with one separately allocated block per leaf.
    IndexedBlocks {
        address: IrValueId,
    },
    /// Borrow the first block of a leaf's directory (also the sequential root).
    IndexedBlock {
        blocks: IrValueId,
    },
    /// Rebuild the borrowed argument's fixed ancestor slots around private
    /// blocks. No ownership or cleanup authority passes to the callee.
    IndexedReference {
        original: IrValueId,
        roots: Vec<IrIndexedRootReference>,
    },
    SliceMeasure {
        slice: IrValueId,
    },
    /// One discharged source subscript read [OP-4]; see [`Self::ArrayIndex`].
    SliceIndex {
        slice: IrValueId,
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    /// The address of one discharged range element, retained for a source
    /// reference instead of loaded as an owned value.
    SliceAddress {
        slice: IrValueId,
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    },
    BoxNew {
        nominal: IrNominalId,
        value: IrValueId,
    },
    BoxDeref {
        nominal: IrNominalId,
        value: IrValueId,
    },
    /// [SHARE-1] a new shared object of `nominal`, holding one handle and a
    /// state not yet stored. Defines the handle.
    SharedNew {
        nominal: IrNominalId,
    },
    /// [PRE-1] an Open one-shot decision cell with one shared handle.
    DecisionCellNew {
        nominal: IrNominalId,
    },
    /// [SHARE-3] an independent cell observation or single-attempt claim.
    /// `winner` is None for a read, 1 for Written and 2 for Killed.
    DecisionCell {
        object: IrValueId,
        winner: Option<u32>,
    },
    /// The address of the state of the shared object `object` names. Defines
    /// an address of the nominal's state type.
    SharedState {
        nominal: IrNominalId,
        object: IrValueId,
    },
    /// [SHARE-1] one further handle to the object `object` names: `object`
    /// itself, whose handle count rose by one. Defines the handle.
    SharedRetain {
        nominal: IrNominalId,
        object: IrValueId,
    },
    /// [SHARE-1] counts the handle `object` out of its object, for
    /// `shared_close`. Defines a `Bool`, true when it was the last handle,
    /// whose state then belongs to the caller.
    SharedCountOut {
        object: IrValueId,
    },
    /// [SHARE-1] returns the object `object` names, whose last handle was
    /// counted out and whose state was moved out, to the runtime. Defines
    /// `Unit`.
    SharedFree {
        object: IrValueId,
    },
    /// Native snapshot signal preparation before any atomic acquisition.
    /// Erased when the composition uses no snapshot export.
    SnapshotAtomicBegin,
    /// Activates prepared captures after all atomic targets are released.
    SnapshotAtomicEnd,
    /// [SHARE-2, SHARE-3] waits until this context holds the object alone.
    /// Defines `Unit`.
    SharedAcquire {
        object: IrValueId,
    },
    /// [SHARE-2, SHARE-3] for a statement already holding a map's entries or
    /// an earlier object: waits until this context holds the object alone,
    /// keeping what the statement holds and its place among those that wait.
    /// Defines `Unit`.
    SharedTake {
        object: IrValueId,
    },
    /// [SHARE-3] a guard read false: gives up the hold and waits until a
    /// statement that writes the object ends, leaving `test`, when there is
    /// one, possibly true. Defines `Unit`.
    SharedWatch {
        object: IrValueId,
        test: Option<IrWakeTest>,
        /// Static description of the atomic statement whose guard waits.
        site: crate::SourceDescription,
    },
    /// [SHARE-3] gives up this context's hold, after a statement that may
    /// have written the object when `wrote`, and otherwise after one whose
    /// block writes nothing through it. Defines `Unit`.
    SharedUnlock {
        object: IrValueId,
        wrote: bool,
    },
    /// [SHARE-1] a new shared map object of `nominal`, whose entries are
    /// `Option<V>`, sized for `capacity` keys and holding none. Defines its
    /// owned `Shared<ConcurrentHashMap<V>>` handle.
    ConcurrentHashMapNew {
        nominal: IrNominalId,
        capacity: IrValueId,
    },
    /// Fills target `index` of a type group's record: its object, its
    /// table hold when it is a map, and whether the statement's block or
    /// guard may write that object or map, so that the group's release gives
    /// it up as written, waking its guards, only then [SHARE-3]. Defines
    /// `Unit`.
    AtomicGroupTarget {
        record: IrRecord,
        index: u32,
        object: IrValueId,
        hold: Option<IrRecord>,
        wrote: bool,
    },
    /// [SHARE-2, SHARE-3] takes every target of a type group, as
    /// `SharedTake` does, for a statement already holding an earlier group.
    /// Defines `Unit`.
    AtomicGroupTake {
        record: IrRecord,
    },
    /// [SHARE-2, SHARE-3] takes every target of the statement's first type
    /// group: waits, as `SharedAcquire` does, until this context holds the
    /// group's first object, suspending with nothing held, and then takes
    /// the others, as `AtomicGroupTake` does. Defines `Unit`.
    AtomicGroupAcquire {
        record: IrRecord,
    },
    AtomicGroupRelease {
        record: IrRecord,
        nominal: Option<IrNominalId>,
    },
    TableHoldRead {
        record: IrRecord,
    },
    /// [SHARE-1] how many entries of the table `table` holds hold `Some`,
    /// exact while the statement holds the table whole or no other context
    /// reaches it. Defines `u64`.
    ConcurrentHashMapCount {
        table: IrValueId,
    },
    /// Exchanges the entries of the tables `first` and `second`, each keeping
    /// its identity, which statements on a state's other units read without
    /// a lock (compiler/waiting-contexts/state-locks): the assignment of a
    /// table over a live one. Defines `Unit`.
    ConcurrentHashMapSwap {
        first: IrValueId,
        second: IrValueId,
    },
    /// [SHARE-1] one step of a scan of the table `table` from the position
    /// `cursor`, sized by `count`, inserting the step's keys into the key set
    /// `set` addresses. Defines `u64`, the next cursor.
    ConcurrentHashMapScan {
        table: IrValueId,
        cursor: IrValueId,
        count: IrValueId,
        set: IrValueId,
    },
    /// [SHARE-1] a scan whose peak heap growth is at most `limit`.
    /// Defines the prelude `ScanStep` enum, Next(cursor) or Needs(bytes).
    ConcurrentHashMapScanWithin {
        table: IrValueId,
        cursor: IrValueId,
        count: IrValueId,
        limit: IrValueId,
        set: IrValueId,
    },
    /// [SHARE-1] makes every entry of the table `table` `None`; the values
    /// they held are released once the statement holding the table gives
    /// its hold up. Defines `Unit`.
    ConcurrentHashMapClear {
        table: IrValueId,
    },
    /// [SHARE-3] locks the entry under the bytes the range `key` names in the
    /// table `table`, creating it holding `None` when absent only if `inserts`, and keeps the
    /// lock in `record`; with `read`, beside the other statements that only
    /// read it. Waits as [`Self::SharedTake`] does; `first` says that the
    /// statement holds nothing yet. Defines `Unit`;
    /// [`Self::TableEntrySlot`] reads the entry's address.
    TableLockEntry {
        record: IrRecord,
        table: IrValueId,
        key: IrValueId,
        read: bool,
        inserts: bool,
        stable_absence: bool,
        first: bool,
    },
    /// The address of the entry the lock in `record` holds, an `Option<V>` of
    /// the table nominal `nominal`. Defines that address.
    TableEntrySlot {
        nominal: IrNominalId,
        record: IrRecord,
    },
    /// [SHARE-3] ends the lock in `record`: the entry is kept when it holds
    /// `Some` and removed when it holds `None`, or left as it was after a
    /// read. It wakes the guards on the map only when `wrote`: the statement
    /// may have written the entry. Defines `Unit`.
    TableUnlockEntry {
        nominal: IrNominalId,
        record: IrRecord,
        read: bool,
        wrote: bool,
    },
    /// [SHARE-1] a new map of the map nominal `nominal` as an ordinary value,
    /// whose entries are `Option<V>`, sized for `capacity` keys and holding
    /// none. Defines the map.
    MapNew {
        nominal: IrNominalId,
        capacity: IrValueId,
    },
    /// The address of the entry under `key` in the map `table`, which no
    /// other context reaches while the statement runs, created holding `None`
    /// when absent; nothing is recorded for a later release.
    MapOwnEntry {
        nominal: IrNominalId,
        table: IrValueId,
        key: IrValueId,
        access: IrOwnAccess,
    },
    /// The entries the key set `set` addresses names in the map `table`,
    /// each created as [`Self::MapOwnEntry`] creates one. Defines an
    /// [`IrType::EntriesReference`].
    MapOwnEntries {
        table: IrValueId,
        set: IrValueId,
        element: IrElement,
        access: IrOwnAccess,
    },
    /// Removes the entries exclusive writes left `None` in the map `table`,
    /// before statements may lock its entries. Defines `Unit`.
    MapSettle {
        table: IrValueId,
    },
    /// Moves the entries of the map `table` into a new map, which it
    /// defines; `table` keeps its identity and holds none.
    MapTakeContents {
        table: IrValueId,
    },
    /// [SHARE-1] makes every entry of the map `table` `None`; the values are
    /// released at once, or, inside a statement between its
    /// [`Self::StatementBegin`] and [`Self::StatementEnd`], when it ends.
    /// Defines `Unit`.
    MapClear {
        table: IrValueId,
    },
    /// The list of maps a statement clears, kept in `record`, is empty: the
    /// statement holds nothing yet. Defines `Unit`.
    StatementOpen {
        record: IrRecord,
    },
    /// The statement holds a unit of its object: its clears are listed in
    /// `record` from here on. Defines `Unit`.
    StatementBegin {
        record: IrRecord,
    },
    /// The statement holds nothing: the values its clears took are released.
    /// Defines `Unit`.
    StatementEnd {
        record: IrRecord,
    },
    /// Select an entry under a whole hold, materializing only for a write.
    TableHeldEntry {
        nominal: IrNominalId,
        table: IrValueId,
        key: IrValueId,
        write: bool,
    },
    /// The entries the key set `set` addresses names in a map its statement
    /// holds whole [SHARE-2]: to write, which materializes each of them at a
    /// position of the map's hold, or only to read. Defines an
    /// [`IrType::EntriesReference`].
    TableHeldEntries {
        table: IrValueId,
        set: IrValueId,
        write: bool,
        element: IrElement,
    },
    /// The entries a statement's header takes under the key set `set`
    /// addresses, whose keys are the only ones its hold `hold` is given: its
    /// first key is at position 0. Defines an [`IrType::EntriesReference`].
    EntriesOfHold {
        hold: IrRecord,
        set: IrValueId,
        element: IrElement,
    },
    /// [OP-4] the address of entry `offset`, below their count, of
    /// `entries`.
    EntriesSlot {
        entries: IrValueId,
        offset: IrValueId,
    },
    /// [MSR-1] the count of `entries`, a `u64`.
    EntriesCount {
        entries: IrValueId,
    },
    /// The address of the key set that names `entries`, whose length a
    /// borrow of theirs names [SHARE-2].
    EntriesSet {
        entries: IrValueId,
    },
    /// Begins the hold `record` of entries of the table `table`. Defines `Unit`.
    TableHoldBegin {
        record: IrRecord,
        table: IrValueId,
    },
    /// Adds the key the range `key` names to a hold. Defines its position in
    /// the hold, a `u64`.
    TableHoldKey {
        record: IrRecord,
        key: IrValueId,
    },
    /// Adds every key of the key set `set` addresses to a hold, in the set's
    /// order. Defines the position of the set's first key, a `u64`; key i is
    /// at that position plus i.
    TableHoldKeys {
        record: IrRecord,
        set: IrValueId,
    },
    /// Makes a hold's take hold the table whole. Defines `Unit`.
    TableHoldWhole {
        record: IrRecord,
    },
    /// [SHARE-3] takes a hold: the entries of its keys, locked in the order
    /// of their bytes without repeats, or the table whole. Waits as
    /// [`Self::SharedTake`] does; `first` says that the statement holds
    /// nothing yet. Defines `Unit`.
    TableHoldTake {
        record: IrRecord,
        first: bool,
    },
    /// The address of the entry added at `position` to the taken hold
    /// `record`, an `Option<V>` of the table nominal `nominal`.
    TableHoldSlot {
        nominal: IrNominalId,
        record: IrRecord,
        position: IrValueId,
    },
    /// [SHARE-3] gives up a hold, each entry kept when it holds `Some` and
    /// removed when it holds `None`. It wakes the guards on the map exactly
    /// when `wrote`: the statement may have written the map, below an entry
    /// included, of which the runtime learns nothing. Defines `Unit`.
    TableHoldRelease {
        nominal: IrNominalId,
        record: IrRecord,
        wrote: bool,
    },
    /// [SHARE-1] an empty key set with room for `capacity` keys. Defines the
    /// set.
    KeySetNew {
        capacity: IrValueId,
    },
    /// [SHARE-1] inserts the key the range `key` names into the set `set`
    /// addresses, appending it when the set lacks it. Defines `u64`, the
    /// index of the key's first insertion.
    KeySetInsert {
        set: IrValueId,
        key: IrValueId,
    },
    /// [SHARE-1] reads the heap bytes held by the set's storage, including
    /// unused allocated capacity. Defines `u64`, an execution input [WAIT-2].
    KeySetBytes {
        set: IrValueId,
    },
    /// [SHARE-1] copies the first bytes of the key at `index` of the set
    /// `set` addresses into the range `out`, as many as both lengths allow.
    /// Defines `u64`, the key's length.
    KeySetReadKey {
        set: IrValueId,
        index: IrValueId,
        out: IrValueId,
    },
    /// [SHARE-3] a guard read false: begins the watch `record`, before the
    /// statement gives up anything it holds. Defines `Unit`.
    WatchBegin {
        record: IrRecord,
    },
    /// Watches the object `object` names for a statement that writes its
    /// state outside its tables and leaves `test`, when there is one,
    /// possibly true. Defines `Unit`.
    WatchObject {
        record: IrRecord,
        object: IrValueId,
        test: Option<IrWakeTest>,
    },
    /// Watches the table `table` for a statement that writes an entry of it
    /// or holds it whole. Defines `Unit`.
    WatchTable {
        record: IrRecord,
        table: IrValueId,
    },
    /// With everything the statement held given up: waits until a watched
    /// unit has been written since the watch began, which may suspend the
    /// frame. Defines `Unit`.
    WatchPark {
        record: IrRecord,
        /// Static description of the atomic statement whose guard waits.
        site: crate::SourceDescription,
    },
    /// The first-element pointer used only by a synthesized split capture of
    /// a `Box<Array<T>>`. The source Box value remains the allocation-base
    /// pointer and retains sole cleanup authority.
    RuntimeBoxPayload {
        nominal: IrNominalId,
        owner: IrValueId,
    },
    /// Recovers the ordinary allocation-base Box pointer from a synthesized
    /// payload capture before rebuilding borrowed local owner storage in a
    /// chunk. The inverse uses the same target-layout field offset as the
    /// forward projection.
    RuntimeBoxOwner {
        nominal: IrNominalId,
        payload: IrValueId,
    },
    ConstructStruct {
        nominal: IrNominalId,
        fields: Vec<IrValueId>,
    },
    ConstructEnum {
        nominal: IrNominalId,
        variant: u32,
        fields: Vec<IrValueId>,
    },
    ProjectStruct {
        aggregate: IrValueId,
        nominal: IrNominalId,
        field: u32,
        consume_root: bool,
    },
    InsertStruct {
        aggregate: IrValueId,
        nominal: IrNominalId,
        field: u32,
        value: IrValueId,
    },
    ProjectVariant {
        aggregate: IrValueId,
        nominal: IrNominalId,
        variant: u32,
        field: u32,
    },
    AddressOf {
        value: IrValueId,
        referent: IrAddressed,
    },
    /// A reference nothing reads or writes through: an address, a range, a run
    /// or an entries reference that names no storage, formed without reading
    /// any. A call passes it for a parameter its callee's declared effects do
    /// not name, and a loop split for a capture its chunk does not use. Its
    /// pointer is nonnull, as a reference parameter's is.
    UnusedReference,
    /// Address of immutable program-lifetime storage. It never owns a frame
    /// slot or participates in local destination reuse.
    ConstantAddress {
        constant: IrConstantId,
    },
    /// A typed child place of an already stable owner or borrow. This keeps
    /// the same backing and lifetime; it does not read or copy its content.
    ProjectAddress {
        address: IrValueId,
        projection: IrPlaceStep,
    },
    Load {
        address: IrValueId,
        referent: IrAddressed,
    },
    /// One permitted counted loop [PAR-2 candidate], actualized as a recursive
    /// split of its index range.
    ///
    /// The whole loop is one instruction here because it has exactly two
    /// renderings and the choice between them is the world, not the source. The
    /// overlapped world asks the runtime what a split of this span may afford
    /// and calls `splitter`; the sequential world calls `chunk`, which *is* the
    /// loop, so that world runs the code the loop always had. A reduction uses
    /// the first argument and result for its accumulator. An independent map
    /// uses `Unit` in both positions as a synchronization token; its observable
    /// result is the disjoint stores completed before the call returns. The
    /// site additionally owns any indexed private ranges through the join and
    /// combines their cells in leaf order independently of the scalar result.
    ///
    /// `splitter` and `chunk` are ordinary synthesized [`IrFunction`]s: the
    /// splitter's two recursive calls are one ordinary overlap group, so the
    /// hand-out, the thunk, the deque, and the join are the ones every other
    /// permitted pair uses.
    LoopSplit {
        splitter: u32,
        chunk: u32,
        /// A reduction's accumulator on entry, or the `Unit` synchronization
        /// token of an independent map. A reduction seed folds into the
        /// leftmost chunk, which keeps its leaf order the source's own.
        seed: IrValueId,
        lower: IrValueId,
        upper: IrValueId,
        /// The values the body reads from the enclosing scope, in the order the
        /// two synthesized functions declare them.
        captures: Vec<IrValueId>,
        /// The static cost estimate of one iteration, which the runtime
        /// allowance multiplies by the span. A cost over the emitted IR, never
        /// a name, a signature, or a source shape.
        weight: u64,
        /// An available runtime extent estimate; absence keeps `weight`.
        work: Option<IrWorkEstimate>,
        indexed: Vec<IrIndexedReduction>,
    },
}

impl IrOperation {
    /// The phases this operation may appear in. A scalar operation over values
    /// is shared; one naming a run-phase identity (a function index, nominal,
    /// element or addressed type), an address or a runtime object belongs to
    /// the run phase alone. The analysis phase writes a shared operation's
    /// types as [`IrType::Checked`].
    pub(crate) const fn phases(&self) -> IrPhases {
        match self {
            Self::Constant(_)
            | Self::Integer { .. }
            | Self::Float { .. }
            | Self::NumericConversion { .. }
            | Self::Reinterpret { .. }
            | Self::Boolean { .. }
            | Self::ValueEquality { .. } => IrPhases::Shared,
            Self::Call { .. }
            | Self::ContextStart { .. }
            | Self::ContextJoin { .. }
            | Self::ContextStartBound { .. }
            | Self::ContextAwait { .. }
            | Self::ArrayFill { .. }
            | Self::FullArrayConversion { .. }
            | Self::ArrayIndex { .. }
            | Self::BufferFill { .. }
            | Self::SegmentsFill { .. }
            | Self::PagedPageLen { .. }
            | Self::PagedPage { .. }
            | Self::SegmentsMeasure { .. }
            | Self::SegmentSlice { .. }
            | Self::SegmentsAll { .. }
            | Self::Window
            | Self::ContainerMeasure { .. }
            | Self::RunIndex { .. }
            | Self::RunBoundary { .. }
            | Self::RunTaken { .. }
            | Self::RunShift { .. }
            | Self::RunInsert { .. }
            | Self::RunTransfer { .. }
            | Self::RunClear { .. }
            | Self::WindowBlockNew { .. }
            | Self::WindowGrow { .. }
            | Self::CellFree { .. }
            | Self::BufferProbeSkip { .. }
            | Self::SliceFromBuffer { .. }
            | Self::SliceFromRun { .. }
            | Self::SliceRange { .. }
            | Self::IndexedAddress { .. }
            | Self::IndexedRange { .. }
            | Self::IndexedBlocks { .. }
            | Self::IndexedBlock { .. }
            | Self::IndexedReference { .. }
            | Self::SliceMeasure { .. }
            | Self::SliceIndex { .. }
            | Self::SliceAddress { .. }
            | Self::BoxNew { .. }
            | Self::BoxDeref { .. }
            | Self::SharedNew { .. }
            | Self::DecisionCellNew { .. }
            | Self::DecisionCell { .. }
            | Self::SharedState { .. }
            | Self::SharedRetain { .. }
            | Self::SharedCountOut { .. }
            | Self::SharedFree { .. }
            | Self::SnapshotAtomicBegin
            | Self::SnapshotAtomicEnd
            | Self::SharedAcquire { .. }
            | Self::SharedTake { .. }
            | Self::SharedWatch { .. }
            | Self::SharedUnlock { .. }
            | Self::ConcurrentHashMapNew { .. }
            | Self::AtomicGroupTarget { .. }
            | Self::AtomicGroupTake { .. }
            | Self::AtomicGroupAcquire { .. }
            | Self::AtomicGroupRelease { .. }
            | Self::TableHoldRead { .. }
            | Self::ConcurrentHashMapCount { .. }
            | Self::ConcurrentHashMapSwap { .. }
            | Self::ConcurrentHashMapScan { .. }
            | Self::ConcurrentHashMapScanWithin { .. }
            | Self::ConcurrentHashMapClear { .. }
            | Self::TableLockEntry { .. }
            | Self::TableEntrySlot { .. }
            | Self::TableUnlockEntry { .. }
            | Self::MapNew { .. }
            | Self::MapOwnEntry { .. }
            | Self::MapOwnEntries { .. }
            | Self::MapSettle { .. }
            | Self::MapTakeContents { .. }
            | Self::MapClear { .. }
            | Self::StatementOpen { .. }
            | Self::StatementBegin { .. }
            | Self::StatementEnd { .. }
            | Self::TableHeldEntry { .. }
            | Self::TableHeldEntries { .. }
            | Self::EntriesOfHold { .. }
            | Self::EntriesSlot { .. }
            | Self::EntriesCount { .. }
            | Self::EntriesSet { .. }
            | Self::TableHoldBegin { .. }
            | Self::TableHoldKey { .. }
            | Self::TableHoldKeys { .. }
            | Self::TableHoldWhole { .. }
            | Self::TableHoldTake { .. }
            | Self::TableHoldSlot { .. }
            | Self::TableHoldRelease { .. }
            | Self::KeySetNew { .. }
            | Self::KeySetInsert { .. }
            | Self::KeySetBytes { .. }
            | Self::KeySetReadKey { .. }
            | Self::WatchBegin { .. }
            | Self::WatchObject { .. }
            | Self::WatchTable { .. }
            | Self::WatchPark { .. }
            | Self::RuntimeBoxPayload { .. }
            | Self::RuntimeBoxOwner { .. }
            | Self::ConstructStruct { .. }
            | Self::ConstructEnum { .. }
            | Self::ProjectStruct { .. }
            | Self::InsertStruct { .. }
            | Self::ProjectVariant { .. }
            | Self::AddressOf { .. }
            | Self::UnusedReference
            | Self::ConstantAddress { .. }
            | Self::ProjectAddress { .. }
            | Self::Load { .. }
            | Self::LoopSplit { .. } => IrPhases::RunOnly,
        }
    }

    /// The types a shared operation names, which the analysis phase writes
    /// as checked types.
    pub(crate) fn shared_types(&self) -> Vec<IrType> {
        match self {
            Self::Constant(IrConstant::Integer { ty, .. } | IrConstant::Float { ty, .. }) => {
                vec![*ty]
            }
            Self::Integer { operand_type, .. }
            | Self::Float { operand_type, .. }
            | Self::ValueEquality { operand_type, .. } => vec![*operand_type],
            Self::NumericConversion {
                source_type,
                destination_type,
                ..
            }
            | Self::Reinterpret {
                source_type,
                destination_type,
                ..
            } => vec![*source_type, *destination_type],
            _ => Vec::new(),
        }
    }

    /// The types [`Self::shared_types`] names, to be given their run-phase
    /// form.
    pub(crate) fn shared_types_mut(&mut self) -> Vec<&mut IrType> {
        match self {
            Self::Constant(IrConstant::Integer { ty, .. } | IrConstant::Float { ty, .. }) => {
                vec![ty]
            }
            Self::Integer { operand_type, .. }
            | Self::Float { operand_type, .. }
            | Self::ValueEquality { operand_type, .. } => vec![operand_type],
            Self::NumericConversion {
                source_type,
                destination_type,
                ..
            }
            | Self::Reinterpret {
                source_type,
                destination_type,
                ..
            } => vec![source_type, destination_type],
            _ => Vec::new(),
        }
    }
}

/// One family in a LoopSplit. Its range descriptor carries a pointer and
/// count; `private` distinguishes dense slab storage from projected source
/// elements. Only indexed operations may address this descriptor. The root
/// element type and field ordinals determine its target byte stride/offset.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrIndexedReduction {
    pub capture: usize,
    pub private: usize,
    pub count: usize,
    pub projection: IrIndexedProjection,
    pub kind: IrIndexedFamilyKind,
    /// None denotes the established dense family slab. Root-shaped families
    /// share `capture` and `private` with every family in the same owner.
    pub root: Option<IrIndexedRoot>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrIndexedRoot {
    pub block_type: IrType,
    /// Fixed fields from the owning block to this Array or Slots root.
    pub fields: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrIndexedRootReference {
    pub block: IrValueId,
    /// Typed path from the actual reference to the block's owning place.
    pub path: Vec<IrPlaceStep>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrIndexedProjection {
    pub root_element: IrType,
    pub fields: Vec<u32>,
    pub value_type: IrType,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrIndexedFamilyKind {
    Reduce {
        op: Result<IrIntegerOperation, IrBooleanOperation>,
        identity: IrConstant,
    },
    Mark {
        constant: IrConstant,
    },
}

impl IrIndexedReduction {
    pub(crate) fn private_type(&self) -> IrType {
        if self.root.is_some() {
            return self.projection.value_type;
        }
        match self.kind {
            IrIndexedFamilyKind::Reduce { .. } => self.projection.value_type,
            IrIndexedFamilyKind::Mark { .. } => IrType::Bool,
        }
    }

    pub(crate) fn private_identity(&self) -> IrConstant {
        match self.kind {
            IrIndexedFamilyKind::Reduce { identity, .. } => identity,
            IrIndexedFamilyKind::Mark { constant } if self.root.is_some() => match constant {
                IrConstant::Bool(value) => IrConstant::Bool(!value),
                IrConstant::Integer { ty, bits } => IrConstant::Integer { ty, bits: bits ^ 1 },
                _ => unreachable!("checked indexed marks are integer or Bool"),
            },
            IrIndexedFamilyKind::Mark { .. } => IrConstant::Bool(false),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrInstruction {
    /// Set a private Bool mask or the source constant according to the
    /// storage mode captured by the outlined family. No source test is added.
    IndexedMark {
        address: IrValueId,
        private: IrValueId,
        constant: IrConstant,
        value_type: IrType,
    },
    Define {
        result: IrValueId,
        ty: IrType,
        operation: IrOperation,
    },
    /// One element-position store through an exclusive view [SET-1,
    /// VIEW-1]. The descriptor is unchanged; the storage written is the
    /// origin's, reached through the view's own data pointer.
    StoreSlice {
        slice: IrValueId,
        index: IrValueId,
        value: IrValueId,
    },
    Store {
        address: IrValueId,
        value: IrValueId,
        referent: IrAddressed,
    },
    /// Capture every cleanup subject before running this checked release
    /// sequence. A release must not change a later subject's saved value.
    Drops(Vec<IrDrop>),
    /// One analysis-phase instruction; no run-phase function holds one.
    Analysis(IrAnalysisInstruction),
}

/// A release consumes either an already captured value or the initialized
/// content at an existing typed place. Naming a cleanup place does not read
/// its entire content into another owned aggregate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrDropSubject {
    Value(IrValueId),
    Place(IrValueId),
}

/// One compiler-derived release, explicit on the normal control-flow edge
/// that carries it [STOR-3].
///
/// Every drop and every release is represented before lowering. The IR places
/// these records on `Jump` and `Return` terminators and as `Drops` instructions
/// in straight-line position. Their order inside one edge is the checked
/// program's reverse declaration order. Their position relative to calls
/// preserves the ordinary scope-exit release sequence [STOR-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrDrop {
    pub(crate) subject: IrDropSubject,
    pub(crate) ty: IrType,
}

impl IrDrop {
    pub const fn subject(self) -> IrDropSubject {
        self.subject
    }

    pub const fn operand(self) -> IrValueId {
        match self.subject {
            IrDropSubject::Value(value) | IrDropSubject::Place(value) => value,
        }
    }

    pub const fn ty(self) -> IrType {
        self.ty
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrMatchTarget {
    pub(crate) tag: u32,
    pub(crate) block: IrBlockId,
}

impl IrMatchTarget {
    pub const fn tag(self) -> u32 {
        self.tag
    }

    pub const fn block(self) -> IrBlockId {
        self.block
    }
}

/// One exact integer constant selection, retaining the scrutinee's integer
/// representation rather than projecting an enum tag.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IrIntegerMatchTarget {
    pub(crate) value: i128,
    pub(crate) block: IrBlockId,
}

impl IrIntegerMatchTarget {
    pub const fn value(self) -> i128 {
        self.value
    }
    pub const fn block(self) -> IrBlockId {
        self.block
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IrTerminator {
    /// A checker-proved uninhabited function body. The function keeps its
    /// ordinary ABI but has no source-derived executable path.
    Unreachable,
    Jump {
        target: IrBlockId,
        arguments: Vec<IrValueId>,
        drops: Vec<IrDrop>,
    },
    Match {
        scrutinee: IrValueId,
        enum_type: IrEnumType,
        targets: Vec<IrMatchTarget>,
    },
    IntegerMatch {
        scrutinee: IrValueId,
        targets: Vec<IrIntegerMatchTarget>,
        /// The checked else arm; None means complete type-domain coverage.
        default: Option<IrBlockId>,
    },
    Return {
        value: IrValueId,
        drops: Vec<IrDrop>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrBlock {
    pub(crate) parameters: Vec<(IrValueId, IrType)>,
    pub(crate) instructions: Vec<IrInstruction>,
    pub(crate) terminator: IrTerminator,
    /// In the analysis phase, each instruction's origin, index-aligned with
    /// `instructions`; empty in the run phase.
    pub(crate) origins: Vec<IrOrigin>,
    /// In the run phase, the source node of each instruction, index-aligned
    /// with `instructions` in the function's node table. Each instruction
    /// inherits the node of the instruction it rewrites, with a call's own
    /// site for a call. Synthesized code without a source has `None`.
    /// Empty in the earlier phases and in wholly synthetic blocks.
    pub(crate) sources: Vec<Option<IrNodeId>>,
    /// In the analysis phase, what each parameter stands for, index-aligned
    /// with `parameters`; empty in the run phase.
    pub(crate) parameter_roles: Vec<IrParameterRole>,
}

impl IrBlock {
    pub fn parameters(&self) -> &[(IrValueId, IrType)] {
        &self.parameters
    }

    pub fn instructions(&self) -> &[IrInstruction] {
        &self.instructions
    }

    pub const fn terminator(&self) -> &IrTerminator {
        &self.terminator
    }
}

/// Where one call into an ordinary cyclic call-graph component starts
/// counting the levels that may still hand work out.
///
/// Every member of such a component gets one synthesized variant carrying this
/// count as a hidden trailing parameter; inside the family a call spends one
/// level, and a call made with nothing left enters the component's existing
/// same-ABI sequential clone, the world with no scheduler test in it. The
/// count therefore selects how much of an admitted program is actualized in
/// parallel. It is read by the emitter and by no acceptance path: it is not a
/// timeout, a fuel bound, a proof-work budget or an early failure, it cannot
/// reject a program, and compiling the same source with any of these three
/// forms accepts exactly the same programs and computes exactly the same
/// values.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RecursionBudget {
    /// Emit no budget family: every node of every recursive component offers.
    ///
    /// The control, and what every `--par` build did before the family
    /// existed. On the compute scoreboard's quadrature kernel this is 35 to 40
    /// percent behind the default at every measured width.
    Off,
    /// Ask the runtime once, at the component's ordinary entry. The answer
    /// follows the pool width, which a compile-time constant cannot — and the
    /// measured best fixed value is not the same value at two lanes and at
    /// four, which is why the default is a query rather than a number.
    #[default]
    RuntimeDerived,
    /// Start from this compile-time value instead of asking. The control the
    /// measured depth sweep uses.
    Pinned(std::num::NonZeroU8),
}

/// One group of pure sibling calls whose evaluations may be overlapped
/// [PAR-1 candidate].
///
/// The members are the values those calls define, in source order, all in one
/// block of one function. The compute scheduler may hand out every member but
/// the last, runs that source-last member on the calling lane, and joins the
/// handed-out calls before any value use or block exit.
/// Independent non-call statements between members keep their instruction
/// positions on the calling lane, inside that window. They neither add a
/// member nor move the join beyond the last call.
///
/// The group is a permission the target stage may take, never an obligation:
/// a target that hands nothing out emits exactly the sequential code, because
/// the handed-out call and the default inline fallback call the same
/// monomorphized function on the same arguments. Optional refusal/frontier
/// controls may choose a same-ABI sequential clone that declines descendant
/// offers; the original operations, arguments and join boundary remain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrOverlap {
    pub(crate) members: Vec<IrValueId>,
}

impl IrOverlap {
    /// The value whose definition is the group's join site: the last member,
    /// which runs on the calling thread.
    pub fn join_site(&self) -> Option<IrValueId> {
        self.members.last().copied()
    }

    /// The members that may be handed to a worker lane, in source order.
    pub fn handed_out(&self) -> &[IrValueId] {
        self.members
            .split_last()
            .map_or(&[][..], |(_, earlier)| earlier)
    }
}

/// Why a function exists, for the one consumer that has to tell the two worlds
/// apart: a source function is emitted into both, while the two halves of a
/// [`IrOperation::LoopSplit`] each belong to exactly one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrSynthesis {
    /// The recursive range splitter. It exists only in the overlapped world —
    /// the sequential world calls the chunk directly — so cloning it would emit
    /// a second, unreachable caller of the chunk's clone and cost that clone
    /// the single-call-site inlining the sequential world depends on.
    Splitter,
    /// The loop over a subrange, seeded by its first parameter. Both worlds
    /// reach it, so it is cloned like a source function and each world's copy
    /// has exactly one caller.
    Chunk,
}

/// A checked source signature's kind [GRAM-3, REF-1, REF-4], independent of
/// its lowered value type.
///
/// A reference is a local name for a path, with no permission marker and no
/// region [REF-1], so this record names only which of the three kinds the
/// signature wrote. It carries no origin and no validity interval, and cannot
/// by itself authorize aliasing an input and a result destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrSourceMode {
    /// The source signature passes an owned value.
    Own,
    /// `&T`: the signature names one path the caller already holds [REF-1].
    Reference,
    /// `&[T]`: the signature names a range of elements [REF-4].
    Range,
}

/// Checked source roles retained independently of representation and erased regions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrSourceSignature {
    pub(crate) parameters: Vec<IrSourceMode>,
    pub(crate) result: IrSourceMode,
}

impl IrSourceSignature {
    pub(crate) fn parameters(&self) -> &[IrSourceMode] {
        &self.parameters
    }

    pub(crate) const fn result(&self) -> IrSourceMode {
        self.result
    }
}

/// One source argument's checked use, distinct from its formal passing mode.
///
/// Consuming a unique holder transfers that holder, not ownership of its
/// referent. Combine this record with the callee's source signature; neither
/// the representation type nor a consume flag alone supplies that distinction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrSourceArgument {
    /// A direct binding occurrence; the flag is the owning checker's verdict.
    Binding {
        /// Whether this occurrence consumes the source binding.
        consume_root: bool,
    },
    /// A checked field projection, including its enclosing-root consumption.
    Projection {
        /// Whether this projection consumes its enclosing source binding.
        consume_root: bool,
    },
    /// A borrow or reborrow formed over existing storage.
    Borrow,
    /// Content selected through a place or dereference. This does not claim
    /// that the enclosing owner is consumed or that affine content is copyable.
    PlaceRead,
    /// A literal or another computed value, with no binding-transfer claim.
    Value,
}

/// Source-call use and direct borrow-result relations tied to one IR call.
///
/// The actual arguments and their typed address/projection operations remain
/// on the call. A result's origin is the complete candidate argument; it need
/// not be the exact subplace selected inside the callee. No source offset is
/// reevaluated to produce this metadata, and it adds no executable read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrSourceCall {
    pub(crate) result: IrValueId,
    pub(crate) arguments: Vec<IrSourceArgument>,
    /// A direct borrow result's checked candidate. Absence says nothing about
    /// loans carried inside owned view results or other aggregates.
    pub(crate) returned_borrow_argument: Option<usize>,
}

impl IrSourceCall {
    pub(crate) const fn result(&self) -> IrValueId {
        self.result
    }

    pub(crate) fn arguments(&self) -> &[IrSourceArgument] {
        &self.arguments
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IrCountedRange {
    /// Blocks built for this counted loop, including its structural exits.
    pub(crate) blocks: std::ops::Range<usize>,
    /// The continuation is allocated with the loop but executes after it.
    pub(crate) continuation: IrBlockId,
    /// The endpoint values captured before the first header.
    pub(crate) lower: IrValueId,
    pub(crate) upper: IrValueId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IrFunction {
    pub(crate) name: String,
    /// Which phase of the one IR this function is in.
    pub(crate) phase: IrPhase,
    /// The analysis phase's roots, places, regions, checked types and source
    /// nodes; in the run phase only the source nodes its blocks' sources
    /// name.
    pub(crate) analysis: IrAnalysisTables,
    pub(crate) parameters: Vec<(IrValueId, IrType)>,
    /// Original reference formals whose roots have no declared write, copied
    /// from checked effects. Only their exact direct chunk captures inherit
    /// the fact: changed reference values and reconstructed owned captures do
    /// not. This marker alone is not a lifetime certificate: a BoxArrayLength
    /// observation must originate in a checked typed read. EFF-2 retains that
    /// read even in a zero-trip body, and EFF-5 separates it from reference
    /// writes and by-value consumption throughout the call. Scheduling uses
    /// those checked facts without inferring new lifetimes.
    pub(crate) readonly_reference_parameters: Vec<IrValueId>,
    /// Ordinary reference formals with a bare-root declared `reads` entry.
    /// EFF-1 covers their complete supplied state, including every descendant
    /// header word; absence of writes is a separate fact above. Narrow rows
    /// need not cover every implicit descriptor access.
    pub(crate) whole_read_reference_parameters: Vec<IrValueId>,
    /// Ordinary reference formals with a bare-root declared `writes` entry.
    /// Together with another formal's complete read coverage, EFF-5 separates
    /// each actual header store from every read carrying that formal's scope.
    /// Compiler-synthesized functions receive neither complete-state fact.
    pub(crate) whole_write_reference_parameters: Vec<IrValueId>,
    /// Original reference formals whose every declared write lies below the
    /// referent's `Box` content (a path starting with `.inner`), copied from
    /// checked effects, so a call cannot replace the box the formal reaches.
    /// A formal with no declared write qualifies too.
    pub(crate) box_keeping_reference_parameters: Vec<IrValueId>,
    /// Original reference formals, ranges and runs included, that no entry of
    /// the declared effects names, copied from checked effects. The body
    /// reads and writes nothing through one [EFF-2], so a caller may pass
    /// [`IrOperation::UnusedReference`] for it.
    pub(crate) unnamed_reference_parameters: Vec<IrValueId>,
    /// Checked source modes, or `None` for a compiler-synthesized function.
    /// Internal transfer contracts must not be invented from representation.
    pub(crate) source_signature: Option<IrSourceSignature>,
    /// Only calls lowered from checked source; synthesized calls do not
    /// acquire invented source use or provenance records.
    pub(crate) source_calls: Vec<IrSourceCall>,
    /// Developer-only atomic acquisition lines, recorded during lowering.
    pub(crate) lock_ledger: Vec<crate::SourceDescription>,
    pub(crate) result: IrType,
    pub(crate) values: Vec<IrType>,
    pub(crate) blocks: Vec<IrBlock>,
    /// Counted extents retained only for the scheduler's work estimate.
    pub(crate) counted_ranges: Vec<IrCountedRange>,
    pub(crate) overlaps: Vec<IrOverlap>,
    pub(crate) synthesis: Option<IrSynthesis>,
    /// [WAIT-1] whether the function waits: its declaration writes `waits`,
    /// or it is the wrapper a context start runs. The backend lowers such a
    /// function to a resumable frame and every call of it to a transfer.
    pub(crate) waits: bool,
}

impl IrFunction {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Which phase of the one IR this function is in.
    pub const fn phase(&self) -> IrPhase {
        self.phase
    }

    /// Whether the function waits [WAIT-1].
    pub const fn waits(&self) -> bool {
        self.waits
    }

    /// Why this function exists, or `None` for a source function.
    pub const fn synthesis(&self) -> Option<IrSynthesis> {
        self.synthesis
    }

    pub const fn result(&self) -> IrType {
        self.result
    }

    pub fn parameters(&self) -> &[(IrValueId, IrType)] {
        &self.parameters
    }

    pub fn blocks(&self) -> &[IrBlock] {
        &self.blocks
    }

    pub(crate) const fn source_signature(&self) -> Option<&IrSourceSignature> {
        self.source_signature.as_ref()
    }

    pub(crate) fn source_calls(&self) -> &[IrSourceCall] {
        &self.source_calls
    }

    /// Each call instruction of the run phase with a source: its block, its
    /// result and the path of its source node, which is the call's.
    pub(crate) fn sourced_calls(&self) -> Vec<(IrBlockId, IrValueId, &crate::NodePath)> {
        let mut calls = Vec::new();
        for (index, block) in self.blocks.iter().enumerate() {
            for (instruction, source) in block.instructions.iter().zip(&block.sources) {
                if let (
                    IrInstruction::Define {
                        result,
                        operation: IrOperation::Call { .. },
                        ..
                    },
                    Some(node),
                ) = (instruction, source)
                    && let (Some(block), Some(path)) =
                        (IrBlockId::from_index(index), self.analysis.nodes.get(node.index()))
                {
                    calls.push((block, *result, path));
                }
            }
        }
        calls
    }

    /// The path of the source node of the call instruction that defines
    /// `result`, if it has one.
    pub(crate) fn call_source(&self, result: IrValueId) -> Option<&crate::NodePath> {
        self.sourced_calls()
            .into_iter()
            .find_map(|(_, call, path)| (call == result).then_some(path))
    }

    /// The permission-derived overlap groups of this function's body, in
    /// source order and pairwise disjoint in their members.
    pub fn overlaps(&self) -> &[IrOverlap] {
        &self.overlaps
    }

    pub(crate) fn contains_buffer(&self) -> bool {
        self.values
            .iter()
            .any(|ty| matches!(ty, IrType::Buffer { .. }))
    }

    /// Every defined value's type, for whole-program type enumeration.
    pub(crate) fn value_types(&self) -> &[IrType] {
        &self.values
    }

    pub(crate) fn value_type(&self, value: IrValueId) -> Option<IrType> {
        self.values.get(value.index()).copied()
    }
}

#[derive(Clone, Debug)]
pub struct IrProgram {
    /// OP-9 ceilings before target representation choices, indexed by nominal.
    pub(crate) nominal_ceilings: Vec<IrLayoutCeiling>,
    pub(crate) nominals: Vec<IrNominal>,
    pub(crate) elements: Vec<IrType>,
    pub(crate) constants: Vec<IrGlobalConstant>,
    pub(crate) functions: Vec<IrFunction>,
    pub(crate) actualization: Vec<String>,
    pub(crate) sequential_compute_refusal: bool,
    pub(crate) recursion_budget: Option<RecursionBudget>,
    /// Whether maps are ordinary values, as under the draft's rules.
    pub(crate) map_values: bool,
    /// Construction work is not recoverable from final IR after a refusal.
    #[cfg(test)]
    pub(crate) loop_candidate_constructions: usize,
}

impl IrProgram {
    /// How a compute-actualizing lowering fixes the recursion budget, or
    /// `None` where this lowering actualizes no compute at all. Selects
    /// emitted machine code; never an acceptance bound.
    pub(crate) const fn recursion_budget(&self) -> Option<RecursionBudget> {
        self.recursion_budget
    }

    /// Whether maps are ordinary values, as under the draft's rules.
    pub(crate) const fn map_values(&self) -> bool {
        self.map_values
    }

    /// Opt-in machine-code selection after a refused compute acquisition.
    pub(crate) const fn sequential_compute_refusal(&self) -> bool {
        self.sequential_compute_refusal
    }

    pub fn nominals(&self) -> &[IrNominal] {
        &self.nominals
    }

    pub fn elements(&self) -> &[IrType] {
        &self.elements
    }

    pub fn element(&self, element: IrElement) -> Option<IrType> {
        self.elements.get(element.index()).copied()
    }

    pub fn nominal(&self, id: IrNominalId) -> Option<&IrNominal> {
        self.nominals.get(id.index())
    }

    pub fn constants(&self) -> &[IrGlobalConstant] {
        &self.constants
    }

    pub fn constant(&self, id: IrConstantId) -> Option<&IrGlobalConstant> {
        self.constants.get(id.index())
    }

    pub fn functions(&self) -> &[IrFunction] {
        &self.functions
    }

    /// The non-normative ledger lines this lowering added: one per permitted
    /// counted loop it either actualized or declined to.
    ///
    /// The judgment's own ledger states what [PAR-2] permits and is the same
    /// with or without `--par`. These state what *this* lowering did with a
    /// permission, which is a different fact and exists only where actualization
    /// was asked for. Both are developer output on the caller's channel; neither
    /// participates in acceptance or in any mandatory [DIAG-2] record.
    pub fn actualization_ledger(&self) -> &[String] {
        &self.actualization
    }
}
