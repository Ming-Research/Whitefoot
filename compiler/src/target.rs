//! The selected target's layout of IR values and runtime objects, shared by
//! lowering's optional loop actualization and by the backend's qualification
//! and emission.

use std::collections::{HashMap, HashSet};

use crate::{
    IrElement, IrFunction, IrInstruction, IrLayoutCeiling, IrNominal, IrNominalId, IrNominalKind,
    IrOperation, IrProgram, IrShared, IrTargetDomainObligation, IrType, IrWindowShape,
};

/// How large a lane frame a handed-out call is granted, in bytes.
///
/// This restates `WF_SCHED_FRAME_BYTES` in `backend/sched/core.h`, because the
/// decision to emit a [`IrOperation::LoopSplit`] at all has to be made long
/// before a runtime exists — and a split whose frame is over the bound would be
/// refused every lane at run time and sequentialize with no report. The two
/// numbers live in two languages and are pinned to each other by
/// `ordinary_lane_frame_limits_match_the_runtime_slot`.
pub(crate) const LANE_FRAME_BYTES: u64 = 256;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TargetObject {
    Representation,
    RuntimeSizedAllocation,
    Static,
    FunctionAbi,
    StackFrame,
    ParallelLaneFrame,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TargetLayoutFailure {
    UnsupportedHost,
    InvalidIr,
    Unrepresentable(TargetObject),
    /// A runtime allocation failure retains its concrete payload and owning
    /// IR function so the driver can recover the source call that requires it.
    Allocation {
        function: usize,
        result: crate::IrValueId,
        ty: IrType,
        size: Option<u64>,
        alignment: Option<u64>,
        limit: AllocationLimit,
    },
}

/// The domain whose existing qualification rejected an allocation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AllocationLimit {
    Alignment { maximum: u64 },
    AllocationSize { maximum: u64 },
    AddressDomain { maximum: u64 },
    LayoutCeiling(IrLayoutCeiling),
}

/// Physical discriminant width for dense semantic tags `0..variant_count`.
/// Payload tags use whole bytes; equivalent two-state scalar enums keep i1.
/// Counts above the semantic u32 tag domain cannot describe valid enum IR.
pub(crate) fn enum_tag_width(
    variant_count: u64,
    tag_only: bool,
) -> Result<u8, TargetLayoutFailure> {
    match variant_count {
        0..=2 if tag_only => Ok(1),
        0..=256 => Ok(8),
        257..=65536 => Ok(16),
        65537..=4294967296 => Ok(32),
        _ => Err(TargetLayoutFailure::InvalidIr),
    }
}

/// The one Windows target whitefootc emits and links for: x86-64 MinGW with
/// the Universal C Runtime, linked by LLD (compiler/toolchain-resolution).
/// This is clang's own spelling of the target, so the module's `target
/// triple` and the `--target` every clang command passes are the same bytes.
pub(crate) const WINDOWS_X86_64_TRIPLE: &str = "x86_64-w64-windows-gnu";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TargetLayout {
    triple: &'static str,
    data_layout: &'static str,
    address_index_max: u64,
    allocator_parameter_max: u64,
    allocator_alignment: u64,
    stack_probe: &'static str,
}

impl TargetLayout {
    /// The closed set of target ABI records the backend can describe.
    ///
    /// Keeping selection explicit lets tests inspect a target which is not the
    /// machine running them. A spelling not listed here is unsupported rather
    /// than being approximated by a nearby ABI: in particular, the one Windows
    /// record is the MinGW target, named only by the exact spelling clang
    /// prints for it, [`WINDOWS_X86_64_TRIPLE`]; the MSVC ABI has no record
    /// because its stack-probe helper and C runtime contract differ.
    pub(crate) fn for_triple(triple: &str) -> Result<Self, TargetLayoutFailure> {
        match triple {
            "aarch64-apple-darwin" => Ok(Self {
                triple: "aarch64-apple-darwin",
                stack_probe: "__chkstk_darwin",
                data_layout: "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32",
                address_index_max: i64::MAX as u64,
                allocator_parameter_max: u64::MAX,
                allocator_alignment: 16,
            }),
            "x86_64-apple-darwin" => Ok(Self {
                triple: "x86_64-apple-darwin",
                stack_probe: "__chkstk_darwin",
                data_layout: "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
                address_index_max: i64::MAX as u64,
                allocator_parameter_max: u64::MAX,
                allocator_alignment: 16,
            }),
            "aarch64-unknown-linux-gnu" => Ok(Self {
                triple: "aarch64-unknown-linux-gnu",
                stack_probe: "inline-asm",
                data_layout: "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128",
                address_index_max: i64::MAX as u64,
                allocator_parameter_max: u64::MAX,
                allocator_alignment: 16,
            }),
            "x86_64-unknown-linux-gnu" => Ok(Self {
                triple: "x86_64-unknown-linux-gnu",
                stack_probe: "inline-asm",
                data_layout: "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
                address_index_max: i64::MAX as u64,
                allocator_parameter_max: u64::MAX,
                allocator_alignment: 16,
            }),
            WINDOWS_X86_64_TRIPLE => Ok(Self {
                triple: WINDOWS_X86_64_TRIPLE,
                // The x86-64 MinGW target probes a large downward-growing
                // frame through ___chkstk_ms before adjusting RSP, which
                // compiler-rt's builtins (or libgcc) supply to every MinGW
                // link. LLVM selects the helper by target on Windows; the
                // record names it so the frame contract is stated, not
                // inferred.
                stack_probe: "___chkstk_ms",
                data_layout: "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
                address_index_max: i64::MAX as u64,
                allocator_parameter_max: u64::MAX,
                allocator_alignment: 16,
            }),
            _ => Err(TargetLayoutFailure::UnsupportedHost),
        }
    }

    pub(crate) fn host() -> Result<Self, TargetLayoutFailure> {
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            return Self::for_triple("aarch64-apple-darwin");
        }
        #[cfg(all(target_arch = "x86_64", target_os = "macos"))]
        {
            return Self::for_triple("x86_64-apple-darwin");
        }
        #[cfg(all(target_arch = "aarch64", target_os = "linux", target_env = "gnu"))]
        {
            return Self::for_triple("aarch64-unknown-linux-gnu");
        }
        #[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
        {
            return Self::for_triple("x86_64-unknown-linux-gnu");
        }
        // The emitted program's ABI is the native toolchain's, not the one
        // whitefootc itself was built for: every clang command names this
        // triple ([`crate::Toolchain::command`]), so an MSVC-hosted or a
        // GNU-hosted compiler emits and links the same MinGW (UCRT) program.
        #[cfg(all(target_arch = "x86_64", target_os = "windows"))]
        {
            return Self::for_triple(WINDOWS_X86_64_TRIPLE);
        }
        #[allow(unreachable_code)]
        Err(TargetLayoutFailure::UnsupportedHost)
    }

    pub(super) const fn triple(self) -> &'static str {
        self.triple
    }

    pub(super) const fn data_layout(self) -> &'static str {
        self.data_layout
    }

    /// The target's preferred `probe-stack` value. Darwin emission also
    /// requires the selected native consumer's helper capability; an unknown
    /// or unsupported helper uses inline page probing instead.
    ///
    /// A frame larger than the guard region must touch each page on its way
    /// down. Without that, the frame's first store can land past the guard in
    /// whatever is mapped below — on a pool build, another lane's live stack —
    /// and the write succeeds silently. The backend emits the walk only for a
    /// frame past the page threshold, so an ordinary frame pays nothing.
    pub(super) const fn stack_probe(self) -> &'static str {
        self.stack_probe
    }

    /// The stack-probe attributes of every generated definition
    /// (`emit_module` adds `inlinehint` and `uwtable` to them). The Darwin
    /// fallback states the 4 KiB stride explicitly; other targets retain their
    /// existing attributes independently of the Darwin capability.
    pub(crate) fn stack_probe_attributes(self, darwin_helper: bool) -> &'static str {
        match self.stack_probe() {
            "__chkstk_darwin" if darwin_helper => "\"probe-stack\"=\"__chkstk_darwin\"",
            "__chkstk_darwin" => "\"probe-stack\"=\"inline-asm\" \"stack-probe-size\"=\"4096\"",
            "___chkstk_ms" => "\"probe-stack\"=\"___chkstk_ms\"",
            "inline-asm" => "\"probe-stack\"=\"inline-asm\"",
            _ => unreachable!("the closed target records select a known stack probe"),
        }
    }

    /// The clang arguments that give the runtime's own C definitions the
    /// probing method [`Self::stack_probe_attributes`] gives generated ones,
    /// because clang adds none by default for upstream targets.
    ///
    /// Linux names the driver option. Where the Darwin helper is available
    /// Apple's own `-fstack-check` is named rather than left to Apple's
    /// default, so a changed default cannot silently remove the probes.
    /// Upstream clang's driver forwards `-fstack-clash-protection` only for
    /// Linux, FreeBSD and Fuchsia targets, so the Darwin inline method asks
    /// the front end for it with `-Xclang`. The MinGW target probes a large
    /// frame through `___chkstk_ms` by its ABI and needs no argument.
    pub(crate) fn runtime_stack_probe_arguments(
        self,
        darwin_helper: bool,
    ) -> &'static [&'static str] {
        match self.stack_probe() {
            "inline-asm" => &["-fstack-clash-protection"],
            "__chkstk_darwin" if darwin_helper => &["-fstack-check"],
            "__chkstk_darwin" => &["-Xclang", "-fstack-clash-protection"],
            "___chkstk_ms" => &[],
            _ => unreachable!("the closed target records select a known stack probe"),
        }
    }

    /// How many integer-class argument words the selected target's C calling
    /// convention passes in registers: six on x86-64 System V, four on
    /// x86-64 Windows and eight on AArch64; a call that passes more puts the
    /// rest on the stack. Only a lowering's profitability choice reads it
    /// (compiler/recursive-environment); no calling interface depends on it.
    pub(super) fn integer_argument_registers(self) -> u64 {
        if self.triple.starts_with("aarch64") {
            8
        } else if self.triple.contains("windows") {
            4
        } else {
            6
        }
    }

    pub(super) const fn address_index_max(self) -> u64 {
        self.address_index_max
    }

    pub(super) const fn runtime_allocation_max(self) -> u64 {
        if self.address_index_max < self.allocator_parameter_max {
            self.address_index_max
        } else {
            self.allocator_parameter_max
        }
    }

    /// Minimum alignment guaranteed by the selected target's heap allocator:
    /// 16 bytes on every record, which is the largest alignment any language
    /// type has ([OP-9]) and which the supported hosts' allocators return. The
    /// runtime's `heap.c` asserts it through `max_align_t` where C's
    /// fundamental alignment is 16; on Apple, whose `max_align_t` is smaller,
    /// the heap alignment tests observe the pointers the allocator returns.
    /// Keeping this explicit checks wider element representations against the
    /// allocator promise rather than assuming the address ABI guarantees it.
    pub(super) const fn runtime_allocation_alignment(self) -> u64 {
        self.allocator_alignment
    }

    /// Retains the selected target ABI while replacing only the heap-domain
    /// limits used by exact boundary tests.
    #[cfg(test)]
    pub(super) const fn with_runtime_allocation_limits_for_test(
        mut self,
        byte_maximum: u64,
        alignment: u64,
    ) -> Self {
        self.allocator_parameter_max = byte_maximum;
        self.allocator_alignment = alignment;
        self
    }

    /// Retains the selected target ABI while replacing only the address-index
    /// domain used by exact aggregate-layout boundary tests.
    #[cfg(test)]
    pub(crate) const fn with_address_index_max_for_test(mut self, maximum: u64) -> Self {
        self.address_index_max = maximum;
        self
    }
}

#[derive(Clone, Copy)]
struct Layout {
    size: u64,
    align: u64,
}

const POINTER_LAYOUT: Layout = Layout { size: 8, align: 8 };

/// compiler/storage-representation: the bytes of a `Paged` cell's header,
/// its `len`, `cap` and directory-capacity words, which the page-pointer
/// directory follows in the same allocation. The emitter's cell type
/// `{ i64, i64, i64, [0 x ptr] }` spells the same three words.
pub(crate) const PAGED_HEADER_BYTES: u64 = 24;

/// One concrete type owned by target lowering rather than by Whitefoot's
/// source type system.
///
/// The emitter consumes this same tree when it renders an LLVM type. Keeping
/// source types and compiler-owned arrays/records in one closed vocabulary is
/// what lets layout and emission share one materialization plan instead of
/// maintaining parallel lists of strings and sizes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum TargetStorageType {
    Source(IrType),
    Integer(u16),
    Array {
        element: Box<TargetStorageType>,
        length: u64,
    },
}

impl TargetStorageType {
    pub(super) const fn source(ty: IrType) -> Self {
        Self::Source(ty)
    }

    pub(super) const fn integer(width: u16) -> Self {
        Self::Integer(width)
    }

    pub(super) fn array(element: Self, length: u64) -> Self {
        Self::Array {
            element: Box::new(element),
            length,
        }
    }

    pub(super) fn bytes(length: u64) -> Self {
        Self::array(Self::integer(8), length)
    }
}

/// One logical slot in a generated frame.
///
/// `alignment` is the alignment the emitter will state for the slot's
/// address. It may be stronger than the type's natural alignment for target
/// ABI byte records such as `stat`. The frame constructor inserts explicit
/// byte padding so the stated alignment is true rather than an LLVM hint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct TargetFrameSlot {
    ty: TargetStorageType,
    alignment: Option<u64>,
}

impl TargetFrameSlot {
    pub(super) const fn natural(ty: TargetStorageType) -> Self {
        Self {
            ty,
            alignment: None,
        }
    }

    pub(super) const fn aligned(ty: TargetStorageType, alignment: u64) -> Self {
        Self {
            ty,
            alignment: Some(alignment),
        }
    }

    pub(super) const fn ty(&self) -> &TargetStorageType {
        &self.ty
    }
}

/// A logical slot's field and offset in the fallback struct layout.
/// When slots are emitted independently, each pointer is allocation-relative
/// zero; the struct offset is not an independent allocation's address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TargetFrameField {
    physical_index: u32,
    offset: u64,
    layout: TargetAggregateLayout,
}

impl TargetFrameField {
    pub(super) const fn physical_index(self) -> u32 {
        self.physical_index
    }

    pub(super) const fn alignment(self) -> u64 {
        self.layout.align
    }

    pub(super) const fn offset(self) -> u64 {
        self.offset
    }
}

/// A complete generated frame, qualified before choosing how to expose its
/// independent allocation roots to LLVM.
///
/// `physical_fields` includes explicit inter-slot and tail padding. Therefore
/// the LLVM struct rendered from it has exactly `struct_layout`, even for a
/// logical byte array whose requested address alignment is stronger than its
/// natural type alignment. `logical_fields` maps each source/emitter slot, in the
/// caller's order, to the physical field that owns it. Positive-sized roots
/// with natural requested alignments may instead be separate allocations,
/// after `independent_extent` checks an extent bound for any root ordering.
/// Zero-sized or over-aligned roots keep the struct allocation. Split dispatch
/// frames always use the struct, whose pointer their parts exchange.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct TargetFramePlan {
    physical_fields: Vec<TargetStorageType>,
    logical_fields: Vec<TargetFrameField>,
    struct_layout: TargetAggregateLayout,
    independent_slots: bool,
}

impl TargetFramePlan {
    pub(super) fn physical_fields(&self) -> &[TargetStorageType] {
        &self.physical_fields
    }

    pub(super) fn logical_field(&self, index: usize) -> Option<TargetFrameField> {
        self.logical_fields.get(index).copied()
    }

    pub(super) const fn struct_layout(&self) -> TargetAggregateLayout {
        self.struct_layout
    }

    /// Qualify independent roots using their emitted alignments. Each root
    /// can need at most alignment - 1 bytes before it, and the complete extent
    /// at most maximum alignment - 1 bytes after it. This is a bound, not the
    /// struct size or the machine stack size (which also includes spills).
    /// Call only when emitting independent roots: split dispatch keeps the
    /// already-qualified struct and its exact offsets instead.
    pub(super) fn independent_extent(
        &self,
        target: TargetLayout,
    ) -> Result<Option<u64>, TargetLayoutFailure> {
        if !self.independent_slots || self.is_empty() {
            return Ok(None);
        }
        let mut extent = 0;
        for field in &self.logical_fields {
            let padded = checked_add(
                field.layout.size,
                field.alignment() - 1,
                target,
                TargetObject::StackFrame,
            )?;
            extent = checked_add(extent, padded, target, TargetObject::StackFrame)?;
        }
        extent = checked_add(
            extent,
            self.struct_layout.align - 1,
            target,
            TargetObject::StackFrame,
        )?;
        Ok(Some(extent))
    }

    pub(super) const fn is_empty(&self) -> bool {
        self.logical_fields.is_empty()
    }
}

/// Constructs and validates one complete compiler-generated frame before its
/// struct allocation is rendered. An ordinary emitter additionally calls
/// `independent_extent` before emitting separate roots.
///
/// This consumes the emitter's actual slot descriptions. It does not inspect
/// generated LLVM and it is not an acceptance replay: the resulting physical
/// field list is the sole input from which the emitter may form that frame.
pub(super) fn plan_target_frame(
    target: TargetLayout,
    program: &IrProgram,
    slots: &[TargetFrameSlot],
) -> Result<TargetFramePlan, TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    let mut physical_fields = Vec::new();
    let mut logical_fields = Vec::with_capacity(slots.len());
    let mut size = 0_u64;
    let mut frame_alignment = 1_u64;
    let mut independent_slots = true;

    for slot in slots {
        let layout = layouts
            .storage_layout(slot.ty())
            .map_err(|failure| as_object(failure, TargetObject::StackFrame))?;
        let requested = slot.alignment.unwrap_or(layout.align);
        if !requested.is_power_of_two() || requested < layout.align {
            return Err(TargetLayoutFailure::InvalidIr);
        }
        let start = align_up(target, size, requested, TargetObject::StackFrame)?;
        independent_slots &= requested == layout.align && layout.size > 0;
        if start != size {
            physical_fields.push(TargetStorageType::bytes(start - size));
        }
        let physical_index = u32::try_from(physical_fields.len())
            .map_err(|_| TargetLayoutFailure::Unrepresentable(TargetObject::StackFrame))?;
        physical_fields.push(slot.ty().clone());
        logical_fields.push(TargetFrameField {
            physical_index,
            offset: start,
            layout: TargetAggregateLayout {
                size: layout.size,
                align: requested,
            },
        });
        size = checked_add(start, layout.size, target, TargetObject::StackFrame)?;
        frame_alignment = frame_alignment.max(requested);
    }

    let complete = align_up(target, size, frame_alignment, TargetObject::StackFrame)?;
    if complete != size {
        physical_fields.push(TargetStorageType::bytes(complete - size));
    }

    Ok(TargetFramePlan {
        physical_fields,
        logical_fields,
        struct_layout: TargetAggregateLayout {
            size: complete,
            align: frame_alignment,
        },
        independent_slots,
    })
}

/// Whether element-address scaling vanishes on the selected target. This is
/// the same checked layout calculation used during program qualification,
/// not a source-type or optional optimizer-fact approximation.
pub(super) fn element_has_zero_stride(
    target: TargetLayout,
    program: &IrProgram,
    element: IrType,
) -> Result<bool, TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    Ok(layouts.layout(element)?.size == 0)
}

/// Compile-time page geometry: B from the element type's [OP-9] stride
/// ceiling [OP-13], and the actual stride that addresses elements. A zero
/// actual stride keeps zero displacement whatever B is, while logical indices
/// are retained.
pub(super) fn paged_geometry(
    target: TargetLayout,
    program: &IrProgram,
    element: IrType,
) -> Result<(u64, u64), TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    let layout = layouts.layout(element)?;
    let stride = align_up(
        target,
        layout.size,
        layout.align,
        TargetObject::Representation,
    )?;
    // [OP-13] B depends on the element type's [OP-9] language stride ceiling,
    // not on this target's stride, so a program observes the same page
    // length on every qualified target. The actual stride, which target
    // qualification keeps at or below that ceiling, still addresses the page.
    let ceiling = crate::lowering::layout_ceiling(program.nominals(), program.elements(), element)
        .map(|ceiling| ceiling.stride);
    let limit = match ceiling {
        Some(crate::IrLayoutMagnitude::Finite(ceiling)) if ceiling <= 4096 => 4096 / ceiling.max(1),
        _ => 1,
    };
    Ok((1_u64 << (63 - limit.leading_zeros()), stride))
}

/// The selected-target layout of one union-laid-out enum
/// (compiler/payload-enum-layout): the value's size and alignment, and each
/// variant's view, the count-sized tag followed by that variant's fields.
struct UnionLayout {
    value: Layout,
    views: Vec<(u32, Layout)>,
    handler_offset: Option<u64>,
    tag_prefix_bytes: u64,
}

/// What the emitter prints for one union-laid-out enum: the value's size,
/// and the tag of a payload variant whose view has the value's alignment,
/// which the value type's trailing zero-length array names so
/// that LLVM gives the value the target's alignment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct UnionEnumLayout {
    size: u64,
    align: u64,
    aligning_variant: u32,
    handler_offset: Option<u64>,
    tag_prefix_bytes: u64,
}

impl UnionEnumLayout {
    pub(crate) const fn size(self) -> u64 {
        self.size
    }

    pub(crate) const fn aligning_variant(self) -> u32 {
        self.aligning_variant
    }

    pub(crate) const fn handler_offset(self) -> Option<u64> {
        self.handler_offset
    }

    /// A natural integer prefix containing the physical tag and only padding
    /// common to every variant, bounded before any payload or handler word.
    /// The variant views and their count-sized tags keep their own types.
    pub(crate) const fn tag_prefix_bytes(self) -> u64 {
        self.tag_prefix_bytes
    }

    pub(crate) fn handler_alignment(self) -> Option<u64> {
        self.handler_offset
            .map(|_| self.align.min(POINTER_LAYOUT.align))
    }
}

/// The union layout of `id`, which must be a union-laid-out enum
/// ([`is_union_enum`]). This is the one source of the sizes the emitted
/// types state.
pub(crate) fn union_enum_layout(
    target: TargetLayout,
    program: &IrProgram,
    id: IrNominalId,
) -> Result<UnionEnumLayout, TargetLayoutFailure> {
    if !is_union_enum(program.nominals(), program.elements(), id)? {
        return Err(TargetLayoutFailure::InvalidIr);
    }
    let IrNominalKind::Enum { variants } = program
        .nominal(id)
        .ok_or(TargetLayoutFailure::InvalidIr)?
        .kind()
    else {
        return Err(TargetLayoutFailure::InvalidIr);
    };
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    let words = program
        .nominal(id)
        .ok_or(TargetLayoutFailure::InvalidIr)?
        .handler_words;
    let union = layouts.union_layout(variants, words)?;
    let view_align = union.views.iter().map(|(_, view)| view.align).max();
    let aligning_variant = variants
        .iter()
        .zip(&union.views)
        .find(|(variant, (_, view))| !variant.fields().is_empty() && Some(view.align) == view_align)
        .map(|(variant, _)| variant.tag())
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    Ok(UnionEnumLayout {
        size: union.value.size,
        align: union.value.align,
        aligning_variant,
        handler_offset: union.handler_offset,
        tag_prefix_bytes: union.tag_prefix_bytes,
    })
}

/// Experimental expansion limits: cover Halo's 80-byte Frame (11 leaves)
/// without scalarizing long records or collection storage.
pub(crate) const TRANSFER_MAX_BYTES: u64 = 128;
const TRANSFER_MAX_GRANULES: usize = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TransferAccess {
    Scalar(IrType),
    Pointer,
    Integer(u16),
    /// Representation bytes which cannot safely travel through an integer
    /// (a split/overlaid pointer, non-byte-sized leaf or nested byte interval).
    Bytes,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TransferGranule {
    pub(crate) offset: u64,
    pub(crate) size: u64,
    pub(crate) access: TransferAccess,
}

/// Selected-layout copy leaves. None retains the whole-value memory intrinsic;
/// arrays/windows (including nested ones) never expose unoccupied slots as
/// initialized scalar values. This changes emission, not layout or admission.
pub(crate) fn bounded_transfer(
    target: TargetLayout,
    program: &IrProgram,
    ty: IrType,
) -> Result<Option<Vec<TransferGranule>>, TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    if layouts.layout(ty)?.size > TRANSFER_MAX_BYTES {
        return Ok(None);
    }
    layouts.transfer_leaves(ty)
}

/// All family words must fit OP-9's retained language ceiling. A product of
/// selected child layouts is not that ceiling: nested unions may already be
/// smaller, and their unused allowance is available to the containing enum.
pub(crate) fn threaded_enum_fits(
    target: TargetLayout,
    program: &IrProgram,
    id: IrNominalId,
) -> Result<bool, TargetLayoutFailure> {
    let nominal = program.nominal(id).ok_or(TargetLayoutFailure::InvalidIr)?;
    let IrNominalKind::Enum { variants } = nominal.kind() else {
        return Err(TargetLayoutFailure::InvalidIr);
    };
    if nominal.is_tag_only_enum() {
        return Ok(false);
    }
    let ceiling = program
        .nominal_ceilings
        .get(id.index())
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    let threaded = layouts.union_layout(variants, nominal.handler_words)?.value;
    Ok(ceiling.size.permits(threaded.size)
        && threaded.align <= ceiling.align
        && ceiling.stride.permits(threaded.size))
}

/// Whether `id` is laid out as a union of variant views
/// (compiler/payload-enum-layout): an enum with at least two
/// payload-carrying variants whose product representation, the tag followed
/// by every variant's fields, would not return in registers under
/// compiler/result-registers. Every other enum keeps its representation: a
/// tag-only enum compiler/tag-only-lowering's, one with a single payload
/// variant the product, which already is that variant's view, and one whose
/// product returns in registers that product and its register return.
///
/// A dispatch layout plan may also select a union plus handler words for
/// a previously register-returned product when all words fit its ceiling.
/// Target layout, the emitter and the call ABI all ask this one predicate;
/// the ordinary rule reads only the nominal and shared register budget.
pub(crate) fn is_union_enum(
    nominals: &[IrNominal],
    elements: &[IrType],
    id: IrNominalId,
) -> Result<bool, TargetLayoutFailure> {
    let nominal = nominals
        .get(id.index())
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    let IrNominalKind::Enum { variants } = nominal.kind() else {
        return Ok(false);
    };
    if nominal.handler_words != 0 {
        return Ok(true);
    }
    if variants
        .iter()
        .filter(|variant| !variant.fields().is_empty())
        .count()
        < 2
    {
        return Ok(false);
    }
    let mut leaves = ReturnLeaves::new(nominals, elements);
    leaves.product_enum(variants, 1)?;
    Ok(!leaves.fit())
}

/// Whether a value of `ty` holds a union-laid-out enum inline: the enum
/// itself, or a struct, enum payload, inline array or inline window that
/// contains one (compiler/payload-enum-layout). LLVM has no union type to
/// carry such a value, so the backend holds it as memory-only; which other
/// values it holds so is decided in `backend/emitter/memory_only.rs`. A `Box`
/// and a runtime-capacity block hold their content behind a pointer, and a
/// zero-length array or zero-capacity window holds no element at all, so none
/// of them holds one inline.
pub(crate) fn holds_union_inline(
    nominals: &[IrNominal],
    elements: &[IrType],
    ty: IrType,
) -> Result<bool, TargetLayoutFailure> {
    let mut visiting = HashSet::new();
    holds_union_enum(nominals, elements, ty, &mut visiting)
}

fn holds_union_enum(
    nominals: &[IrNominal],
    elements: &[IrType],
    ty: IrType,
    visiting: &mut HashSet<IrNominalId>,
) -> Result<bool, TargetLayoutFailure> {
    match ty {
        // Neither holds an element: target layout gives a zero-length array
        // no storage and a zero-capacity window only its header. A nominal
        // may name itself inline through a zero-length array, as
        // `struct Node { children: Array<Node, 0>; }` does.
        IrType::Array { length: 0, .. }
        | IrType::Window {
            capacity: Some(0), ..
        } => Ok(false),
        IrType::Array { element, .. }
        | IrType::Window {
            element,
            capacity: Some(_),
            ..
        } => {
            let element = *elements
                .get(element.index())
                .ok_or(TargetLayoutFailure::InvalidIr)?;
            holds_union_enum(nominals, elements, element, visiting)
        }
        IrType::Nominal(id) => {
            if is_union_enum(nominals, elements, id)? {
                return Ok(true);
            }
            if !visiting.insert(id) {
                // An inline cycle has no layout; target qualification
                // reports it.
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let nominal = nominals
                .get(id.index())
                .ok_or(TargetLayoutFailure::InvalidIr)?;
            let mut holds = false;
            let fields: Vec<IrType> = match nominal.kind() {
                IrNominalKind::Struct { fields } => fields.iter().map(|field| field.ty()).collect(),
                IrNominalKind::Enum { variants } => variants
                    .iter()
                    .flat_map(|variant| variant.fields())
                    .map(|field| field.ty())
                    .collect(),
                IrNominalKind::Box { .. }
                | IrNominalKind::Shared { .. }
                | IrNominalKind::Opaque => Vec::new(),
            };
            for field in fields {
                if holds_union_enum(nominals, elements, field, visiting)? {
                    holds = true;
                    break;
                }
            }
            visiting.remove(&id);
            Ok(holds)
        }
        IrType::Unit
        | IrType::Bool
        | IrType::Integer { .. }
        | IrType::Float { .. }
        | IrType::Buffer { .. }
        | IrType::Segments { .. }
        | IrType::Window { capacity: None, .. }
        | IrType::Run { .. }
        | IrType::Range { .. }
        | IrType::RuntimeBoxPayload { .. }
        | IrType::KeySet
        | IrType::Entries { .. }
        | IrType::EntriesReference { .. }
        | IrType::Address(_) => Ok(false),
        IrType::Checked(_) => Err(TargetLayoutFailure::InvalidIr),
    }
}

/// The integer-class words one returned first-class value can occupy on
/// every admitted target: LLVM's x86-64 return convention assigns RAX, RDX
/// and RCX, one per scalar leaf, and AArch64 assigns X0 to X7.
const RETURN_INTEGER_WORDS: u64 = 3;

/// The floating leaves one returned value can occupy on every admitted
/// target: XMM0 and XMM1 on x86-64, and D0 to D7 on AArch64. A third
/// floating leaf on x86-64 returns in the x87 register ST0, through a stack
/// store and load on each side of the call.
const RETURN_FLOATING_LEAVES: u64 = 2;

/// Whether every scalar leaf of `ty`'s LLVM representation gets its own
/// return register on every admitted target (compiler/result-registers).
/// The backend's call ABI reads this through
/// `backend::abi::fits_return_registers`, and the union-layout rule reads
/// the same count for an enum's product representation.
pub(crate) fn fits_return_registers(
    nominals: &[IrNominal],
    elements: &[IrType],
    ty: IrType,
) -> Result<bool, TargetLayoutFailure> {
    let mut leaves = ReturnLeaves::new(nominals, elements);
    leaves.add(ty, 1)?;
    Ok(leaves.fit())
}

/// The scalar leaves of one LLVM representation, counted in the return
/// registers they occupy. Counts saturate, so a long array only ever
/// exceeds the budget.
struct ReturnLeaves<'types> {
    nominals: &'types [IrNominal],
    elements: &'types [IrType],
    visiting: HashSet<IrNominalId>,
    integer_words: u64,
    floating: u64,
}

impl<'types> ReturnLeaves<'types> {
    fn new(nominals: &'types [IrNominal], elements: &'types [IrType]) -> Self {
        Self {
            nominals,
            elements,
            visiting: HashSet::new(),
            integer_words: 0,
            floating: 0,
        }
    }

    const fn fit(&self) -> bool {
        self.integer_words <= RETURN_INTEGER_WORDS && self.floating <= RETURN_FLOATING_LEAVES
    }

    fn element(&self, element: IrElement) -> Result<IrType, TargetLayoutFailure> {
        self.elements
            .get(element.index())
            .copied()
            .ok_or(TargetLayoutFailure::InvalidIr)
    }

    /// Adds `copies` repetitions of `ty`'s leaves, mirroring the
    /// representation the emitter's `llvm_type` gives it.
    fn add(&mut self, ty: IrType, copies: u64) -> Result<(), TargetLayoutFailure> {
        match ty {
            // `i8`, `i1`, the integer widths, a pointer, and a Box owner's
            // pointer each occupy one integer-class register.
            IrType::Unit
            | IrType::Bool
            | IrType::Integer {
                width: 8 | 16 | 32 | 64,
                ..
            }
            | IrType::Address(_)
            | IrType::RuntimeBoxPayload { .. } => self.integer(copies, 1),
            IrType::Integer { .. } | IrType::Checked(_) => {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            IrType::Float { width: 32 | 64 } => {
                self.floating = self.floating.saturating_add(copies);
            }
            IrType::Float { .. } => return Err(TargetLayoutFailure::InvalidIr),
            // `[0 x i8]` has no leaf; a longer array repeats its element.
            IrType::Array { length: 0, .. } => {}
            IrType::Array { element, length } => {
                self.add(self.element(element)?, copies.saturating_mul(length))?;
            }
            // `{ ptr, i64 }`, and the runtime-capacity blocks' headers, whose
            // zero-length element tails have no leaf.
            IrType::Range { .. } => self.integer(copies, 2),
            IrType::Run { .. } => self.integer(copies, 3),
            IrType::Buffer { .. } | IrType::Segments { .. } => self.integer(copies, 1),
            // `{ i64, ptr }`, and the four words of an entries reference; the
            // entries themselves are no value.
            IrType::KeySet => self.integer(copies, 2),
            IrType::EntriesReference { .. } => self.integer(copies, 4),
            IrType::Entries { .. } => return Err(TargetLayoutFailure::InvalidIr),
            IrType::Window {
                shape,
                element,
                capacity,
            } => {
                let header = match (shape, capacity) {
                    (IrWindowShape::Slots, Some(_)) => 1,
                    (IrWindowShape::Slots, None) | (IrWindowShape::Ring, Some(_)) => 2,
                    (IrWindowShape::Ring, None) | (IrWindowShape::Paged, _) => 3,
                };
                self.integer(copies, header);
                if let Some(length @ 1..) = capacity {
                    self.add(self.element(element)?, copies.saturating_mul(length))?;
                }
            }
            IrType::Nominal(id) => {
                let nominals = self.nominals;
                let nominal = nominals
                    .get(id.index())
                    .ok_or(TargetLayoutFailure::InvalidIr)?;
                match nominal.kind() {
                    // A pointer owner or a shared object's handle.
                    IrNominalKind::Box { .. } | IrNominalKind::Shared { .. } => {
                        self.integer(copies, 1)
                    }
                    // `{ i128, i128 }`: each `i128` takes two words.
                    IrNominalKind::Opaque => self.integer(copies, 4),
                    // A count-sized scalar tag occupies one register.
                    IrNominalKind::Enum { .. } if nominal.is_tag_only_enum() => {
                        self.integer(copies, 1);
                    }
                    // A union-laid-out enum is memory-only and is never a
                    // first-class value, so nothing holding it returns in
                    // registers.
                    IrNominalKind::Enum { .. }
                        if is_union_enum(self.nominals, self.elements, id)? =>
                    {
                        self.integer_words = u64::MAX;
                    }
                    IrNominalKind::Enum { variants } => {
                        self.nominal_fields(id, |leaves| leaves.product_enum(variants, copies))?;
                    }
                    IrNominalKind::Struct { fields } => {
                        self.nominal_fields(id, |leaves| {
                            for field in fields {
                                leaves.add(field.ty(), copies)?;
                            }
                            Ok(())
                        })?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The count-sized tag, then every variant's fields in order.
    fn product_enum(
        &mut self,
        variants: &[crate::IrVariant],
        copies: u64,
    ) -> Result<(), TargetLayoutFailure> {
        self.integer(copies, 1);
        for field in variants.iter().flat_map(|variant| variant.fields()) {
            self.add(field.ty(), copies)?;
        }
        Ok(())
    }

    /// Counts one nominal's fields, refusing an inline cycle, which has no
    /// representation.
    fn nominal_fields(
        &mut self,
        id: IrNominalId,
        count: impl FnOnce(&mut Self) -> Result<(), TargetLayoutFailure>,
    ) -> Result<(), TargetLayoutFailure> {
        if !self.visiting.insert(id) {
            return Err(TargetLayoutFailure::InvalidIr);
        }
        count(self)?;
        self.visiting.remove(&id);
        Ok(())
    }

    fn integer(&mut self, copies: u64, words: u64) {
        self.integer_words = self
            .integer_words
            .saturating_add(copies.saturating_mul(words));
    }
}

pub(super) fn validate_static_storage(
    target: TargetLayout,
    program: &IrProgram,
    ty: &TargetStorageType,
) -> Result<TargetAggregateLayout, TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());
    let layout = layouts
        .storage_layout(ty)
        .map_err(|failure| as_object(failure, TargetObject::Static))?;
    if layout.size > target.address_index_max() {
        return Err(TargetLayoutFailure::Unrepresentable(TargetObject::Static));
    }
    Ok(TargetAggregateLayout {
        size: layout.size,
        align: layout.align,
    })
}

/// The selected-target layout of one fully assembled backend aggregate.
///
/// A consumer retains the part of the result its emitted form needs: an
/// ordinary parallel hand-out passes the validated byte size to the lane
/// runtime. Tests inspect both values at exact target and runtime boundaries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TargetAggregateLayout {
    size: u64,
    align: u64,
}

impl TargetAggregateLayout {
    pub(super) const fn size(self) -> u64 {
        self.size
    }

    pub(super) const fn align(self) -> u64 {
        self.align
    }
}

/// Native value extent used by immutable supplied-definition metadata.
pub(crate) fn representation_layout(
    target: TargetLayout,
    program: &IrProgram,
    ty: IrType,
) -> Result<TargetAggregateLayout, TargetLayoutFailure> {
    let layout = LayoutComputer::new(target, program.nominals(), program.elements()).layout(ty)?;
    Ok(TargetAggregateLayout {
        size: layout.size,
        align: layout.align,
    })
}

/// Declared field offsets, using the same layout walk as value emission.
pub(crate) fn representation_fields(
    target: TargetLayout,
    program: &IrProgram,
    fields: &[IrType],
) -> Result<Vec<(IrType, u64)>, TargetLayoutFailure> {
    LayoutComputer::new(target, program.nominals(), program.elements()).field_offsets(fields)
}

/// Payload offsets for either enum representation. Tags always begin at zero.
pub(crate) fn representation_variant(
    target: TargetLayout,
    program: &IrProgram,
    nominal: IrNominalId,
    tag: u32,
) -> Result<Vec<(IrType, u64)>, TargetLayoutFailure> {
    let data = program
        .nominal(nominal)
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    let IrNominalKind::Enum { variants } = data.kind() else {
        return Err(TargetLayoutFailure::InvalidIr);
    };
    let selected = variants
        .iter()
        .position(|v| v.tag() == tag)
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    let mut fields = vec![IrType::Integer {
        width: enum_tag_width(
            u64::try_from(variants.len()).map_err(|_| TargetLayoutFailure::InvalidIr)?,
            data.is_tag_only_enum(),
        )?
        .max(8),
        signed: false,
    }];
    let union = is_union_enum(program.nominals(), program.elements(), nominal)?;
    let start = if union {
        1
    } else {
        for variant in &variants[..selected] {
            fields.extend(variant.fields().iter().map(|f| f.ty()));
        }
        fields.len()
    };
    fields.extend(variants[selected].fields().iter().map(|f| f.ty()));
    Ok(representation_fields(target, program, &fields)?
        .into_iter()
        .skip(start)
        .collect())
}

/// Alignment the compiler-owned parallel runtime guarantees for the byte
/// storage at the start of every worker slot.
///
/// This is a backend ABI constant, not a source-language limit. The matching
/// C declaration is pinned by a backend test beside the size contract.
pub(super) const PARALLEL_LANE_FRAME_ALIGNMENT: u64 = 16;

/// Computes the selected-target layout of the exact aggregate an ordinary
/// handed-out call would place in a runtime lane: every declared argument in
/// ABI order, followed by the result.
///
/// `Some` means both address formation and the runtime slot contract can hold
/// the aggregate. `None` is an ordinary optimization decline for a layout
/// which is representable on the selected target but wider or more aligned
/// than the lane slot. An address-domain failure remains a target-layout
/// failure, and malformed IR remains a compiler failure.
/// The lane frame one handed-out call needs: `{ arguments..., result }`, and
/// one `u64` more where the published callback enters a budget-carrying
/// variant and must carry that budget across the hand-out.
/// Only the lowered type tables and signature are needed, so the loop builder
/// can ask the same question before it reserves or files synthesized functions.
pub(crate) fn parallel_lane_frame_layout(
    target: TargetLayout,
    nominals: &[IrNominal],
    elements: &[IrType],
    parameters: impl IntoIterator<Item = IrType>,
    result: IrType,
    carries_budget: bool,
) -> Result<Option<TargetAggregateLayout>, TargetLayoutFailure> {
    let layout = parallel_lane_frame_extent(
        target,
        nominals,
        elements,
        parameters,
        result,
        carries_budget,
    )?;
    Ok(fits_parallel_lane_slot(layout).then_some(layout))
}

/// Whether a lane frame fits the runtime's worker slot in size and alignment.
pub(crate) fn fits_parallel_lane_slot(layout: TargetAggregateLayout) -> bool {
    layout.size <= LANE_FRAME_BYTES && layout.align <= PARALLEL_LANE_FRAME_ALIGNMENT
}

/// The size and alignment of the lane frame [`parallel_lane_frame_layout`]
/// describes, whether or not it fits the slot, so a declined offer can be
/// reported with the frame it would have needed.
pub(crate) fn parallel_lane_frame_extent(
    target: TargetLayout,
    nominals: &[IrNominal],
    elements: &[IrType],
    parameters: impl IntoIterator<Item = IrType>,
    result: IrType,
    carries_budget: bool,
) -> Result<TargetAggregateLayout, TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, nominals, elements);
    let mut fields = Vec::new();
    for ty in parameters {
        fields.push(
            layouts
                .layout(ty)
                .map_err(|failure| as_object(failure, TargetObject::ParallelLaneFrame))?,
        );
    }
    fields.push(
        layouts
            .layout(result)
            .map_err(|failure| as_object(failure, TargetObject::ParallelLaneFrame))?,
    );
    if carries_budget {
        fields.push(
            layouts
                .layout(IrType::Integer {
                    width: 64,
                    signed: false,
                })
                .map_err(|failure| as_object(failure, TargetObject::ParallelLaneFrame))?,
        );
    }
    let layout = layouts.aggregate_layout(fields, TargetObject::ParallelLaneFrame)?;
    Ok(TargetAggregateLayout {
        size: layout.size,
        align: layout.align,
    })
}

pub(super) fn validate_program(
    target: TargetLayout,
    program: &IrProgram,
) -> Result<(), TargetLayoutFailure> {
    let mut layouts = LayoutComputer::new(target, program.nominals(), program.elements());

    // Allocation obligations run first so an unrepresentable payload retains
    // the operation that requires it, rather than failing in the global type
    // inventory without an origin. The complete materialization checks below
    // remain mandatory, including representations not used by an allocation.
    for (index, function) in program.functions().iter().enumerate() {
        for block in function.blocks() {
            for instruction in block.instructions() {
                if let IrInstruction::Define {
                    result,
                    ty,
                    operation,
                } = instruction
                    && allocation_payload(program, operation).is_some()
                {
                    validate_located_allocation(
                        &mut layouts,
                        program,
                        function,
                        index,
                        *result,
                        *ty,
                        operation,
                    )?;
                }
            }
        }
    }
    for nominal in program.nominals() {
        layouts.layout(IrType::Nominal(nominal.id()))?;
    }
    for nominal in program.nominals() {
        if let IrNominalKind::Box { referent, .. } = nominal.kind() {
            layouts.layout(*referent)?;
        }
    }
    // A run descriptor's representation does not contain its elements.
    // Validate their complete layouts independently, so an ownership cycle
    // through a Vector does not become a false inline-layout cycle.
    for element in program.elements() {
        layouts.layout(*element)?;
    }
    for constant in program.constants() {
        layouts
            .layout(constant.ty())
            .map_err(|failure| as_object(failure, TargetObject::Static))?;
    }
    for function in program.functions() {
        validate_function(&mut layouts, program, function)?;
    }
    Ok(())
}

fn validate_function(
    layouts: &mut LayoutComputer<'_>,
    program: &IrProgram,
    function: &IrFunction,
) -> Result<(), TargetLayoutFailure> {
    layouts
        .layout(function.result())
        .map_err(|failure| as_object(failure, TargetObject::FunctionAbi))?;
    for (_, ty) in function.parameters() {
        layouts
            .layout(*ty)
            .map_err(|failure| as_object(failure, TargetObject::FunctionAbi))?;
    }
    for block in function.blocks() {
        for (_, ty) in block.parameters() {
            layouts.layout(*ty)?;
        }
        for instruction in block.instructions() {
            let IrInstruction::Define {
                result: _,
                ty,
                operation,
            } = instruction
            else {
                continue;
            };
            layouts.layout(*ty)?;
            if allocation_payload(program, operation).is_none() {
                validate_target_obligation(layouts, program, function, *ty, operation)?;
            }
        }
    }
    Ok(())
}

fn validate_located_allocation(
    layouts: &mut LayoutComputer<'_>,
    program: &IrProgram,
    function: &IrFunction,
    function_index: usize,
    result: crate::IrValueId,
    ty: IrType,
    operation: &IrOperation,
) -> Result<(), TargetLayoutFailure> {
    validate_target_obligation(layouts, program, function, ty, operation).map_err(|failure| {
        let TargetLayoutFailure::Unrepresentable(object) = failure else {
            return failure;
        };
        let Some(payload) = allocation_payload(program, operation) else {
            return failure;
        };
        // A failed aggregate walk can leave recursion marks in its scratch
        // computer. Use a fresh computer for the diagnostic, and widen only
        // its arithmetic domain to recover an exact oversized layout when it
        // still fits u64. These numbers never authorize target emission.
        let actual = LayoutComputer::new(layouts.target, program.nominals(), program.elements())
            .layout(payload)
            .ok();
        let maximum_alignment = match operation {
            IrOperation::SharedNew { .. } | IrOperation::DecisionCellNew { .. } => {
                crate::backend::SHARED_STATE_OFFSET
            }
            IrOperation::MapNew { .. } => 16,
            _ => layouts.target.runtime_allocation_alignment(),
        };
        let ceiling = match operation {
            IrOperation::SegmentsFill { layout_ceiling, .. }
            | IrOperation::BufferFill { layout_ceiling, .. } => Some(*layout_ceiling),
            IrOperation::WindowBlockNew { obligations, .. }
            | IrOperation::WindowGrow { obligations, .. } => Some(obligations.layout_ceiling),
            _ => None,
        };
        let limit = if actual.is_none() {
            AllocationLimit::AddressDomain {
                maximum: layouts.target.address_index_max(),
            }
        } else if object == TargetObject::Representation {
            if let Some(ceiling) = ceiling {
                AllocationLimit::LayoutCeiling(ceiling)
            } else {
                AllocationLimit::AddressDomain {
                    maximum: layouts.target.address_index_max(),
                }
            }
        } else if actual.is_some_and(|actual| {
            let alignment = match operation {
                IrOperation::SegmentsFill { .. }
                | IrOperation::BufferFill { .. }
                | IrOperation::WindowBlockNew { .. }
                | IrOperation::WindowGrow { .. } => actual.align.max(8),
                _ => actual.align,
            };
            alignment > maximum_alignment
        }) {
            AllocationLimit::Alignment {
                maximum: maximum_alignment,
            }
        } else {
            AllocationLimit::AllocationSize {
                maximum: layouts.target.runtime_allocation_max(),
            }
        };
        let actual = actual.or_else(|| {
            let target = TargetLayout {
                address_index_max: u64::MAX,
                ..layouts.target
            };
            LayoutComputer::new(target, program.nominals(), program.elements())
                .layout(payload)
                .ok()
        });
        TargetLayoutFailure::Allocation {
            function: function_index,
            result,
            ty: payload,
            size: actual.map(|layout| layout.size),
            alignment: actual.map(|layout| layout.align),
            limit,
        }
    })
}

/// The `Option<V>` a map nominal's entries hold.
fn map_entry(program: &IrProgram, nominal: crate::IrNominalId) -> Option<IrType> {
    match program.nominal(nominal)?.kind() {
        IrNominalKind::Shared {
            shape: IrShared::Map { entry },
            ..
        } => Some(*entry),
        _ => None,
    }
}

fn allocation_payload(program: &IrProgram, operation: &IrOperation) -> Option<IrType> {
    if let IrOperation::MapNew { nominal, .. } = operation {
        return map_entry(program, *nominal);
    }
    let nominal = match operation {
        IrOperation::BoxNew { nominal, .. }
        | IrOperation::SegmentsFill { nominal, .. }
        | IrOperation::BufferFill { nominal, .. }
        | IrOperation::WindowBlockNew { nominal, .. }
        | IrOperation::WindowGrow { nominal, .. }
        | IrOperation::SharedNew { nominal }
        | IrOperation::DecisionCellNew { nominal } => *nominal,
        _ => return None,
    };
    let payload = match program.nominal(nominal)?.kind() {
        IrNominalKind::Box { referent, .. } => *referent,
        IrNominalKind::Shared { state, .. } => *state,
        _ => return None,
    };
    match payload {
        IrType::Buffer { element }
        | IrType::Segments { element }
        | IrType::Window {
            element,
            capacity: None,
            ..
        } => program.element(element),
        IrType::Nominal(id) => match program.nominal(id)?.kind() {
            IrNominalKind::Shared {
                shape: IrShared::Map { entry },
                ..
            } => Some(*entry),
            _ => Some(payload),
        },
        _ => Some(payload),
    }
}

/// Qualifies the terms the emitter uses for `header + count * stride`: the
/// element against [OP-9]'s language ceilings and the header against the
/// runtime-allocation byte maximum; the emitted operation checks the sum
/// itself [STOR-6]. The zero-length tail array can require padding after the
/// fixed words, so the header is its selected-target field offset rather
/// than merely its word count.
fn runtime_capacity_allocation_layout(
    layouts: &mut LayoutComputer<'_>,
    content: IrType,
    ceiling: IrLayoutCeiling,
) -> Result<(), TargetLayoutFailure> {
    let (actual, stride) = runtime_capacity_layout(layouts, content)?;
    if !ceiling.size.permits(actual.size)
        || actual.align > ceiling.align
        || !ceiling.stride.permits(stride)
    {
        return Err(TargetLayoutFailure::Unrepresentable(
            TargetObject::Representation,
        ));
    }
    Ok(())
}

/// The element's actual layout and stride in one runtime-capacity block.
fn runtime_capacity_layout(
    layouts: &mut LayoutComputer<'_>,
    content: IrType,
) -> Result<(Layout, u64), TargetLayoutFailure> {
    let (element, header_words) = match content {
        IrType::Buffer { element } => (
            layouts
                .elements
                .get(element.index())
                .copied()
                .ok_or(TargetLayoutFailure::InvalidIr)?,
            1_u64,
        ),
        // The `len` word and the first bound; the other bounds follow at a
        // runtime count, which the run-time size check accounts for.
        IrType::Segments { element } => (
            layouts
                .elements
                .get(element.index())
                .copied()
                .ok_or(TargetLayoutFailure::InvalidIr)?,
            2,
        ),
        IrType::Window {
            shape,
            element,
            capacity: None,
        } => (
            layouts
                .elements
                .get(element.index())
                .copied()
                .ok_or(TargetLayoutFailure::InvalidIr)?,
            match shape {
                IrWindowShape::Slots => 2,
                IrWindowShape::Ring => 3,
                // The header words and the minimum one directory entry.
                // The entry count beyond that is checked at run time.
                IrWindowShape::Paged => PAGED_HEADER_BYTES / 8 + 1,
            },
        ),
        _ => return Err(TargetLayoutFailure::InvalidIr),
    };
    let actual = layouts.layout(element)?;
    let stride = align_up(
        layouts.target,
        actual.size,
        actual.align,
        TargetObject::Representation,
    )?;
    if actual.align.max(8) > layouts.target.runtime_allocation_alignment() {
        return Err(TargetLayoutFailure::Unrepresentable(
            TargetObject::RuntimeSizedAllocation,
        ));
    }
    let fixed = header_words
        .checked_mul(8)
        .ok_or(TargetLayoutFailure::Unrepresentable(
            TargetObject::RuntimeSizedAllocation,
        ))?;
    // Paged elements occupy separate allocations, so their alignment does not
    // pad the cell's pointer tail. Page alignment is still checked above.
    let header_align = if matches!(
        content,
        IrType::Window {
            shape: IrWindowShape::Paged,
            ..
        }
    ) {
        8
    } else {
        actual.align
    };
    let header = align_up(
        layouts.target,
        fixed,
        header_align,
        TargetObject::RuntimeSizedAllocation,
    )?;
    if header > layouts.target.runtime_allocation_max() {
        return Err(TargetLayoutFailure::Unrepresentable(
            TargetObject::RuntimeSizedAllocation,
        ));
    }
    Ok((actual, stride))
}

fn validate_target_obligation(
    layouts: &mut LayoutComputer<'_>,
    program: &IrProgram,
    function: &IrFunction,
    result_type: IrType,
    operation: &IrOperation,
) -> Result<(), TargetLayoutFailure> {
    match operation {
        IrOperation::BoxNew { nominal, value } => {
            if result_type != IrType::Nominal(*nominal) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let (referent, release) = match program
                .nominal(*nominal)
                .ok_or(TargetLayoutFailure::InvalidIr)?
                .kind()
            {
                IrNominalKind::Box { referent, release } => (*referent, *release),
                _ => return Err(TargetLayoutFailure::InvalidIr),
            };
            if function.value_type(*value) != Some(referent) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let allocation = layouts
                .layout(referent)
                .map_err(|failure| as_object(failure, TargetObject::RuntimeSizedAllocation))?;
            let complete_size = if release == crate::IrReleaseClass::Frozen {
                allocation
                    .size
                    .checked_add(crate::backend::FROZEN_HEADER_BYTES)
            } else {
                Some(allocation.size)
            };
            if complete_size.is_none_or(|size| size > layouts.target.runtime_allocation_max())
                || allocation.align > layouts.target.runtime_allocation_alignment()
            {
                return Err(TargetLayoutFailure::Unrepresentable(
                    TargetObject::RuntimeSizedAllocation,
                ));
            }
        }
        // [SHARE-1] an object is the runtime's header and then its state, in
        // one block the runtime takes from its pool.
        IrOperation::SharedNew { nominal } | IrOperation::DecisionCellNew { nominal } => {
            if result_type != IrType::Nominal(*nominal) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let IrNominalKind::Shared {
                state,
                shape: IrShared::Object,
            } = program
                .nominal(*nominal)
                .ok_or(TargetLayoutFailure::InvalidIr)?
                .kind()
            else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            let allocation = layouts
                .layout(*state)
                .map_err(|failure| as_object(failure, TargetObject::RuntimeSizedAllocation))?;
            if allocation
                .size
                .checked_add(crate::backend::SHARED_STATE_OFFSET)
                .is_none_or(|size| size > layouts.target.runtime_allocation_max())
                || allocation.align > crate::backend::SHARED_STATE_OFFSET
            {
                return Err(TargetLayoutFailure::Unrepresentable(
                    TargetObject::RuntimeSizedAllocation,
                ));
            }
        }
        // [SHARE-1] a table keeps each entry's `Option<V>` in a slot of a
        // node the runtime carves, aligned to at most 16 bytes.
        IrOperation::MapNew { nominal, .. } => {
            if result_type != IrType::Nominal(*nominal) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let map = match (
                operation,
                program.nominal(*nominal).map(crate::IrNominal::kind),
            ) {
                (IrOperation::MapNew { .. }, _) => *nominal,
                (
                    _,
                    Some(IrNominalKind::Shared {
                        state: IrType::Nominal(map),
                        shape: IrShared::Object,
                    }),
                ) => *map,
                _ => return Err(TargetLayoutFailure::InvalidIr),
            };
            let entry = map_entry(program, map).ok_or(TargetLayoutFailure::InvalidIr)?;
            let slot = layouts
                .layout(entry)
                .map_err(|failure| as_object(failure, TargetObject::RuntimeSizedAllocation))?;
            if slot.size > layouts.target.runtime_allocation_max() || slot.align > 16 {
                return Err(TargetLayoutFailure::Unrepresentable(
                    TargetObject::RuntimeSizedAllocation,
                ));
            }
        }
        // [STOR-6] `box_segments_filled`: the element's actual layout must
        // lie within [OP-9]'s language ceilings and the shape's fixed
        // descriptor must be allocatable; its size is checked when it runs.
        IrOperation::SegmentsFill {
            nominal,
            layout_ceiling,
            ..
        } => {
            if result_type != IrType::Nominal(*nominal) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let IrNominalKind::Box { referent, .. } = program
                .nominal(*nominal)
                .ok_or(TargetLayoutFailure::InvalidIr)?
                .kind()
            else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            if !matches!(referent, IrType::Segments { .. }) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            runtime_capacity_allocation_layout(layouts, *referent, *layout_ceiling)?;
        }
        IrOperation::ArrayFill { target_domain, .. }
            if *target_domain == IrTargetDomainObligation::ElementAddress => {}
        IrOperation::BufferFill {
            nominal,
            length,
            target_domains,
            layout_ceiling,
            ..
        } if target_domains.is_complete() => {
            if result_type != IrType::Nominal(*nominal) {
                return Err(TargetLayoutFailure::InvalidIr);
            }
            let IrNominalKind::Box { referent, .. } = program
                .nominal(*nominal)
                .ok_or(TargetLayoutFailure::InvalidIr)?
                .kind()
            else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            runtime_capacity_allocation_layout(layouts, *referent, *layout_ceiling)?;
            if function.value_type(*length)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
            {
                return Err(TargetLayoutFailure::InvalidIr);
            }
        }
        // [OP-13, OP-10] the runtime-capacity window block and `grow`, on the
        // same terms as the fill above: the element's actual layout against
        // [OP-9]'s language ceilings and its alignment against what the one
        // heap can promise [STOR-8]. The count is checked where the emitted
        // operation computes its size [OP-9].
        IrOperation::WindowBlockNew {
            nominal,
            capacity: length,
            obligations,
        }
        | IrOperation::WindowGrow {
            nominal,
            capacity: length,
            obligations,
            ..
        } if obligations.target_domains.is_complete() => {
            let IrNominalKind::Box { referent, .. } = program
                .nominal(*nominal)
                .ok_or(TargetLayoutFailure::InvalidIr)?
                .kind()
            else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            runtime_capacity_allocation_layout(layouts, *referent, obligations.layout_ceiling)?;
            if function.value_type(*length)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
            {
                return Err(TargetLayoutFailure::InvalidIr);
            }
        }
        IrOperation::ArrayIndex {
            root,
            target_domain,
            ..
        } if *target_domain == IrTargetDomainObligation::ElementAddress => {
            let root_type = function
                .value_type(*root)
                .ok_or(TargetLayoutFailure::InvalidIr)?;
            layouts.layout(root_type)?;
        }
        IrOperation::SliceIndex { target_domain, .. }
        | IrOperation::SliceAddress { target_domain, .. }
        | IrOperation::IndexedAddress { target_domain, .. }
            if *target_domain == IrTargetDomainObligation::ElementAddress => {}
        IrOperation::ArrayFill { .. }
        | IrOperation::BufferFill { .. }
        | IrOperation::ArrayIndex { .. }
        | IrOperation::SliceIndex { .. }
        | IrOperation::SliceAddress { .. }
        | IrOperation::IndexedAddress { .. } => {
            return Err(TargetLayoutFailure::InvalidIr);
        }
        _ => {}
    }
    Ok(())
}

struct LayoutComputer<'types> {
    target: TargetLayout,
    nominals: &'types [IrNominal],
    elements: &'types [IrType],
    nominal: HashMap<IrNominalId, Layout>,
    visiting: HashSet<IrNominalId>,
    visiting_elements: HashSet<IrElement>,
}

impl<'types> LayoutComputer<'types> {
    fn new(
        target: TargetLayout,
        nominals: &'types [IrNominal],
        elements: &'types [IrType],
    ) -> Self {
        Self {
            target,
            nominals,
            elements,
            nominal: HashMap::new(),
            visiting: HashSet::new(),
            visiting_elements: HashSet::new(),
        }
    }

    fn storage_layout(&mut self, ty: &TargetStorageType) -> Result<Layout, TargetLayoutFailure> {
        match ty {
            TargetStorageType::Source(ty) => self.layout(*ty),
            TargetStorageType::Integer(1) | TargetStorageType::Integer(8) => {
                Ok(Layout { size: 1, align: 1 })
            }
            TargetStorageType::Integer(width) if matches!(width, 16 | 32 | 64) => {
                let bytes = u64::from(width / 8);
                Ok(Layout {
                    size: bytes,
                    align: bytes,
                })
            }
            TargetStorageType::Integer(_) => Err(TargetLayoutFailure::InvalidIr),
            TargetStorageType::Array { element, length } => {
                let element = self.storage_layout(element)?;
                let stride = align_up(
                    self.target,
                    element.size,
                    element.align,
                    TargetObject::StackFrame,
                )?;
                Ok(Layout {
                    size: checked_mul(stride, *length, self.target, TargetObject::StackFrame)?,
                    align: element.align,
                })
            }
        }
    }

    fn layout(&mut self, ty: IrType) -> Result<Layout, TargetLayoutFailure> {
        match ty {
            IrType::Unit | IrType::Bool => Ok(Layout { size: 1, align: 1 }),
            IrType::Integer { width, .. } if matches!(width, 8 | 16 | 32 | 64) => {
                let bytes = u64::from(width / 8);
                Ok(Layout {
                    size: bytes,
                    align: bytes,
                })
            }
            IrType::Integer { .. } => Err(TargetLayoutFailure::InvalidIr),
            IrType::Float { width } if matches!(width, 32 | 64) => {
                let bytes = u64::from(width / 8);
                Ok(Layout {
                    size: bytes,
                    align: bytes,
                })
            }
            IrType::Float { .. } => Err(TargetLayoutFailure::InvalidIr),
            IrType::Nominal(id) => self.nominal_layout(id),
            IrType::Address(_) | IrType::RuntimeBoxPayload { .. } => Ok(POINTER_LAYOUT),
            IrType::Checked(_) => Err(TargetLayoutFailure::InvalidIr),
            IrType::Array { length: 0, .. } => Ok(Layout { size: 0, align: 1 }),
            IrType::Array { element, length } => {
                let element = self.element(element)?;
                let stride = align_up(
                    self.target,
                    element.size,
                    element.align,
                    TargetObject::Representation,
                )?;
                let size = checked_mul(stride, length, self.target, TargetObject::Representation)?;
                Ok(Layout {
                    size,
                    align: element.align,
                })
            }
            // [TYPE-9] a runtime-capacity `Array<T>` block is reached only
            // through the `Box` that owns it, so it never occupies inline
            // storage; its own layout is the `len` word that heads it
            // (compiler/storage-representation).
            IrType::Buffer { element } => {
                let element = self.element(element)?;
                Ok(Layout {
                    size: 8,
                    align: element.align.max(8),
                })
            }
            // [TYPE-9] a `Segments` block is reached only through its `Box`;
            // its own layout is the `len` word and the zero-length bounds
            // tail that head it. Its elements follow the bounds at an offset
            // the emitter rounds to the element's alignment.
            IrType::Segments { element } => {
                self.element(element)?;
                Ok(Layout { size: 8, align: 8 })
            }
            IrType::Run { element } => {
                self.element(element)?;
                Ok(Layout { size: 24, align: 8 })
            }
            IrType::Window {
                shape: IrWindowShape::Paged,
                element,
                capacity: None,
            } => {
                self.element(element)?;
                // The directory's runtime pointer tail follows this header.
                Ok(Layout {
                    size: PAGED_HEADER_BYTES,
                    align: 8,
                })
            }
            IrType::Window {
                shape: IrWindowShape::Paged,
                capacity: Some(_),
                ..
            } => Err(TargetLayoutFailure::InvalidIr),
            IrType::Range { element } => {
                self.element(element)?;
                Ok(Layout { size: 16, align: 8 })
            }
            // [SHARE-1] a key set is its count and its store's pointer.
            IrType::KeySet => Ok(Layout { size: 16, align: 8 }),
            // [SHARE-2] where the entries are held, the set's first position
            // there, its count and its address.
            IrType::EntriesReference { element } => {
                self.element(element)?;
                Ok(Layout { size: 32, align: 8 })
            }
            // The entries themselves lie in their map; this is OP-9's cell
            // for the type, which no storage has.
            IrType::Entries { element } => {
                self.element(element)?;
                Ok(Layout { size: 24, align: 8 })
            }
            // [TYPE-9] a runtime-capacity block is reached only through the
            // `Box` that owns it, so it never occupies inline storage.
            IrType::Window { capacity: None, .. } => Ok(Layout { size: 8, align: 8 }),
            // compiler/storage-representation: header first, `len` always,
            // `head` only for a `Ring`, and no capacity word where the type
            // constant already fixes it.
            IrType::Window {
                shape,
                element,
                capacity: Some(0),
            } => {
                self.element(element)?;
                let header = if shape == IrWindowShape::Ring { 16 } else { 8 };
                Ok(Layout {
                    size: header,
                    align: 8,
                })
            }
            IrType::Window {
                shape,
                element,
                capacity: Some(length),
            } => {
                let element = self.element(element)?;
                let stride = align_up(
                    self.target,
                    element.size,
                    element.align,
                    TargetObject::Representation,
                )?;
                let slots = checked_mul(stride, length, self.target, TargetObject::Representation)?;
                let align = element.align.max(8);
                let header = if shape == IrWindowShape::Ring { 16 } else { 8 };
                let body = align_up(
                    self.target,
                    header,
                    element.align,
                    TargetObject::Representation,
                )?;
                let size = align_up(
                    self.target,
                    body.checked_add(slots)
                        .ok_or(TargetLayoutFailure::Unrepresentable(
                            TargetObject::Representation,
                        ))?,
                    align,
                    TargetObject::Representation,
                )?;
                Ok(Layout { size, align })
            }
        }
    }

    /// One run slot's layout [WIN-1, OP-9]. A slot holding a run holds that
    /// run's complete representation -- a `FixedVector`'s slots and two
    /// descriptor words inline, a `Vector`'s four-word descriptor -- so the
    /// slot layout is that type's own.
    fn element(&mut self, element: IrElement) -> Result<Layout, TargetLayoutFailure> {
        if !self.visiting_elements.insert(element) {
            return Err(TargetLayoutFailure::InvalidIr);
        }
        let ty = self
            .elements
            .get(element.index())
            .copied()
            .ok_or(TargetLayoutFailure::InvalidIr)?;
        let layout = self.layout(ty);
        self.visiting_elements.remove(&element);
        layout
    }

    fn nominal_layout(&mut self, id: IrNominalId) -> Result<Layout, TargetLayoutFailure> {
        if let Some(layout) = self.nominal.get(&id) {
            return Ok(*layout);
        }
        if !self.visiting.insert(id) {
            return Err(TargetLayoutFailure::InvalidIr);
        }
        let nominal = self
            .nominals
            .get(id.index())
            .ok_or(TargetLayoutFailure::InvalidIr)?;
        if matches!(nominal.kind(), IrNominalKind::Opaque) {
            let layout = Layout {
                size: 32,
                align: 16,
            };
            self.visiting.remove(&id);
            self.nominal.insert(id, layout);
            return Ok(layout);
        }
        let layout = if matches!(
            nominal.kind(),
            IrNominalKind::Box { .. } | IrNominalKind::Shared { .. }
        ) {
            POINTER_LAYOUT
        } else if nominal.is_tag_only_enum() {
            let IrNominalKind::Enum { variants } = nominal.kind() else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            let width = enum_tag_width(
                u64::try_from(variants.len()).map_err(|_| TargetLayoutFailure::InvalidIr)?,
                true,
            )?;
            let bytes = u64::from(width.div_ceil(8));
            Layout {
                size: bytes,
                align: bytes,
            }
        } else if is_union_enum(self.nominals, self.elements, id)? {
            let IrNominalKind::Enum { variants } = nominal.kind() else {
                return Err(TargetLayoutFailure::InvalidIr);
            };
            self.union_layout(variants, nominal.handler_words)?.value
        } else {
            let mut fields = Vec::new();
            match nominal.kind() {
                IrNominalKind::Struct {
                    fields: declarations,
                } => fields.extend(declarations.iter().map(|field| field.ty())),
                IrNominalKind::Enum { variants } => {
                    fields.push(IrType::Integer {
                        width: enum_tag_width(
                            u64::try_from(variants.len())
                                .map_err(|_| TargetLayoutFailure::InvalidIr)?,
                            false,
                        )?,
                        signed: false,
                    });
                    fields.extend(
                        variants
                            .iter()
                            .flat_map(|variant| variant.fields())
                            .map(|field| field.ty()),
                    );
                }
                // A box has its own pointer layout above, and an opaque
                // nominal returned with its uniform representation
                // before this match; none reaches the field walk.
                IrNominalKind::Box { .. }
                | IrNominalKind::Opaque
                | IrNominalKind::Shared { .. } => {
                    return Err(TargetLayoutFailure::InvalidIr);
                }
            }
            self.struct_layout(fields)?
        };
        self.visiting.remove(&id);
        self.nominal.insert(id, layout);
        Ok(layout)
    }

    /// compiler/payload-enum-layout: every variant on its own as the
    /// sequence of the count-sized tag and its fields, the value sized and
    /// aligned for the largest and most aligned of them. A fieldless variant's view
    /// is the tag alone. A nested enum field takes its own selected layout.
    fn union_layout(
        &mut self,
        variants: &[crate::IrVariant],
        words: u32,
    ) -> Result<UnionLayout, TargetLayoutFailure> {
        let tag_width = enum_tag_width(
            u64::try_from(variants.len()).map_err(|_| TargetLayoutFailure::InvalidIr)?,
            false,
        )?;
        let mut views = Vec::with_capacity(variants.len());
        let mut size = 0_u64;
        let mut align = 1_u64;
        let mut tag_prefix_limit = 4_u64;
        for variant in variants {
            let mut fields = vec![IrType::Integer {
                width: tag_width,
                signed: false,
            }];
            fields.extend(variant.fields().iter().map(|field| field.ty()));
            let field_layouts = fields
                .iter()
                .map(|&ty| self.layout(ty))
                .collect::<Result<Vec<_>, _>>()?;
            let (view, offsets) = self
                .aggregate_offsets(field_layouts.iter().copied(), TargetObject::Representation)?;
            // A zero-size field has no representation bytes to overwrite.
            // Every occupied field bounds the common padding prefix, even
            // when another variant is fieldless or starts its payload later.
            for (field, offset) in field_layouts.iter().zip(offsets).skip(1) {
                if field.size != 0 {
                    tag_prefix_limit = tag_prefix_limit.min(offset);
                }
            }
            size = size.max(view.size);
            align = align.max(view.align);
            views.push((variant.tag(), view));
        }
        let handler_offset = if words != 0 {
            // The maximum view alignment equals the product alignment: both
            // take the maximum over the tag and the same selected field
            // layouts. Cap the word alignment there, including when it is
            // below pointer alignment, so the word cannot raise the ceiling.
            let word_align = POINTER_LAYOUT.align.min(align);
            let offset = align_up(self.target, size, word_align, TargetObject::Representation)?;
            size = checked_add(
                offset,
                u64::from(words) * POINTER_LAYOUT.size,
                self.target,
                TargetObject::Representation,
            )?;
            align = align.max(word_align);
            Some(offset)
        } else {
            None
        };
        let size = align_up(self.target, size, align, TargetObject::Representation)?;
        tag_prefix_limit = tag_prefix_limit.min(size);
        if let Some(offset) = handler_offset {
            tag_prefix_limit = tag_prefix_limit.min(offset);
        }
        let tag_prefix_bytes = if tag_prefix_limit >= 4 {
            4
        } else if tag_prefix_limit >= 2 {
            2
        } else {
            1
        };
        Ok(UnionLayout {
            value: Layout { size, align },
            views,
            handler_offset,
            tag_prefix_bytes,
        })
    }

    fn transfer_leaves(
        &mut self,
        ty: IrType,
    ) -> Result<Option<Vec<TransferGranule>>, TargetLayoutFailure> {
        let layout = self.layout(ty)?;
        if layout.size > TRANSFER_MAX_BYTES {
            return Ok(None);
        }
        let access = match ty {
            IrType::Unit | IrType::Bool | IrType::Integer { .. } | IrType::Float { .. } => {
                Some(TransferAccess::Scalar(ty))
            }
            IrType::Address(_) | IrType::RuntimeBoxPayload { .. } => Some(TransferAccess::Pointer),
            IrType::Checked(_) => return Err(TargetLayoutFailure::InvalidIr),
            IrType::Nominal(id) => {
                let nominal = self
                    .nominals
                    .get(id.index())
                    .ok_or(TargetLayoutFailure::InvalidIr)?;
                match nominal.kind() {
                    IrNominalKind::Box { .. } | IrNominalKind::Shared { .. } => {
                        Some(TransferAccess::Pointer)
                    }
                    _ if nominal.is_tag_only_enum() => Some(TransferAccess::Scalar(ty)),
                    IrNominalKind::Struct { fields } => {
                        return self
                            .transfer_fields(fields.iter().map(|field| field.ty()).collect());
                    }
                    IrNominalKind::Enum { variants } => {
                        if is_union_enum(self.nominals, self.elements, id)? {
                            return self.union_transfer(variants, nominal.handler_words);
                        }
                        let mut fields = vec![IrType::Integer {
                            width: enum_tag_width(
                                u64::try_from(variants.len())
                                    .map_err(|_| TargetLayoutFailure::InvalidIr)?,
                                false,
                            )?,
                            signed: false,
                        }];
                        fields.extend(
                            variants
                                .iter()
                                .flat_map(|variant| variant.fields())
                                .map(|field| field.ty()),
                        );
                        return self.transfer_fields(fields);
                    }
                    IrNominalKind::Opaque => None,
                }
            }
            // Collections and reference descriptors retain their existing copy.
            _ => None,
        };
        Ok(access.map(|access| {
            vec![TransferGranule {
                offset: 0,
                size: layout.size,
                access,
            }]
        }))
    }

    fn transfer_fields(
        &mut self,
        fields: Vec<IrType>,
    ) -> Result<Option<Vec<TransferGranule>>, TargetLayoutFailure> {
        let mut result = Vec::new();
        for (ty, offset) in self.field_offsets(&fields)? {
            let Some(leaves) = self.transfer_leaves(ty)? else {
                return Ok(None);
            };
            for mut leaf in leaves {
                leaf.offset += offset;
                result.push(leaf);
                if result.len() > TRANSFER_MAX_GRANULES {
                    return Ok(None);
                }
            }
        }
        Ok(Some(result))
    }

    fn union_transfer(
        &mut self,
        variants: &[crate::IrVariant],
        words: u32,
    ) -> Result<Option<Vec<TransferGranule>>, TargetLayoutFailure> {
        let layout = self.union_layout(variants, words)?;
        let tag_width = enum_tag_width(
            u64::try_from(variants.len()).map_err(|_| TargetLayoutFailure::InvalidIr)?,
            false,
        )?;
        let mut views = Vec::new();
        let mut boundaries = std::collections::BTreeSet::from([0, layout.value.size]);
        for variant in variants {
            let mut fields = vec![IrType::Integer {
                width: tag_width,
                signed: false,
            }];
            fields.extend(variant.fields().iter().map(|field| field.ty()));
            let Some(mut leaves) = self.transfer_fields(fields)? else {
                return Ok(None);
            };
            // Keep the variant's actual field offsets, but transport the
            // tag together with its common padding in one natural integer.
            // This cannot reach any payload, pointer or non-byte leaf.
            let tag = leaves.first_mut().ok_or(TargetLayoutFailure::InvalidIr)?;
            tag.size = layout.tag_prefix_bytes;
            tag.access = TransferAccess::Integer((layout.tag_prefix_bytes * 8) as u16);
            if let Some(offset) = layout.handler_offset {
                for word in 0..words {
                    leaves.push(TransferGranule {
                        offset: offset + u64::from(word) * POINTER_LAYOUT.size,
                        size: POINTER_LAYOUT.size,
                        access: TransferAccess::Pointer,
                    });
                }
            }
            for leaf in &leaves {
                boundaries.insert(leaf.offset);
                boundaries.insert(leaf.offset + leaf.size);
            }
            if boundaries.len() > TRANSFER_MAX_GRANULES + 1 {
                return Ok(None);
            }
            views.push(leaves);
        }
        let boundaries: Vec<_> = boundaries.into_iter().collect();
        let mut result = Vec::new();
        for interval in boundaries.windows(2) {
            let offset = interval[0];
            let end = interval[1];
            // A pointer load is used only when every view has exactly that
            // pointer word here. Any overlaid/split word uses byte memmove.
            let pointer = views.iter().all(|leaves| {
                leaves.iter().any(|leaf| {
                    leaf.offset == offset
                        && leaf.offset + leaf.size == end
                        && leaf.access == TransferAccess::Pointer
                })
            });
            let mut plain = true;
            for leaf in views
                .iter()
                .flatten()
                .filter(|leaf| leaf.offset < end && offset < leaf.offset + leaf.size)
            {
                plain &= match leaf.access {
                    TransferAccess::Integer(_) => true,
                    TransferAccess::Scalar(
                        IrType::Unit | IrType::Integer { .. } | IrType::Float { .. },
                    ) => true,
                    TransferAccess::Scalar(IrType::Nominal(id)) => {
                        let nominal = self
                            .nominals
                            .get(id.index())
                            .ok_or(TargetLayoutFailure::InvalidIr)?;
                        if let IrNominalKind::Enum { variants } = nominal.kind() {
                            nominal.is_tag_only_enum()
                                && enum_tag_width(
                                    u64::try_from(variants.len())
                                        .map_err(|_| TargetLayoutFailure::InvalidIr)?,
                                    true,
                                )? % 8
                                    == 0
                        } else {
                            false
                        }
                    }
                    _ => false,
                };
            }
            result.push(TransferGranule {
                offset,
                size: end - offset,
                access: if pointer {
                    TransferAccess::Pointer
                } else if plain {
                    TransferAccess::Integer(((end - offset) * 8) as u16)
                } else {
                    TransferAccess::Bytes
                },
            });
        }
        Ok(Some(result))
    }

    /// Field offsets and aggregate size use the same target alignment walk.
    fn field_offsets(
        &mut self,
        fields: &[IrType],
    ) -> Result<Vec<(IrType, u64)>, TargetLayoutFailure> {
        let layouts = fields
            .iter()
            .map(|&ty| self.layout(ty))
            .collect::<Result<Vec<_>, _>>()?;
        let (_, offsets) = self.aggregate_offsets(layouts, TargetObject::Representation)?;
        Ok(fields.iter().copied().zip(offsets).collect())
    }

    fn struct_layout(&mut self, fields: Vec<IrType>) -> Result<Layout, TargetLayoutFailure> {
        let mut layouts = Vec::with_capacity(fields.len());
        for field in fields {
            layouts.push(self.layout(field)?);
        }
        self.aggregate_layout(layouts, TargetObject::Representation)
    }

    fn aggregate_layout(
        &self,
        fields: impl IntoIterator<Item = Layout>,
        object: TargetObject,
    ) -> Result<Layout, TargetLayoutFailure> {
        self.aggregate_offsets(fields, object)
            .map(|(layout, _)| layout)
    }

    fn aggregate_offsets(
        &self,
        fields: impl IntoIterator<Item = Layout>,
        object: TargetObject,
    ) -> Result<(Layout, Vec<u64>), TargetLayoutFailure> {
        let mut size = 0_u64;
        let mut alignment = 1_u64;
        let mut offsets = Vec::new();
        for field in fields {
            size = align_up(self.target, size, field.align, object)?;
            offsets.push(size);
            size = checked_add(size, field.size, self.target, object)?;
            alignment = alignment.max(field.align);
        }
        size = align_up(self.target, size, alignment, object)?;
        Ok((
            Layout {
                size,
                align: alignment,
            },
            offsets,
        ))
    }
}

fn checked_add(
    left: u64,
    right: u64,
    target: TargetLayout,
    object: TargetObject,
) -> Result<u64, TargetLayoutFailure> {
    let value = left
        .checked_add(right)
        .ok_or(TargetLayoutFailure::Unrepresentable(object))?;
    if value > target.address_index_max() {
        return Err(TargetLayoutFailure::Unrepresentable(object));
    }
    Ok(value)
}

fn checked_mul(
    left: u64,
    right: u64,
    target: TargetLayout,
    object: TargetObject,
) -> Result<u64, TargetLayoutFailure> {
    let value = left
        .checked_mul(right)
        .ok_or(TargetLayoutFailure::Unrepresentable(object))?;
    if value > target.address_index_max() {
        return Err(TargetLayoutFailure::Unrepresentable(object));
    }
    Ok(value)
}

fn align_up(
    target: TargetLayout,
    value: u64,
    alignment: u64,
    object: TargetObject,
) -> Result<u64, TargetLayoutFailure> {
    let mask = alignment
        .checked_sub(1)
        .ok_or(TargetLayoutFailure::InvalidIr)?;
    let aligned = value
        .checked_add(mask)
        .map(|sum| sum & !mask)
        .ok_or(TargetLayoutFailure::Unrepresentable(object))?;
    if aligned > target.address_index_max() {
        return Err(TargetLayoutFailure::Unrepresentable(object));
    }
    Ok(aligned)
}

fn as_object(failure: TargetLayoutFailure, object: TargetObject) -> TargetLayoutFailure {
    match failure {
        TargetLayoutFailure::Unrepresentable(_) => TargetLayoutFailure::Unrepresentable(object),
        other => other,
    }
}

#[cfg(test)]
mod enum_tag_tests {
    use super::{TargetLayoutFailure, enum_tag_width};

    #[test]
    fn tag_width_covers_every_dense_tag_without_widening_early() {
        let cases = [
            (0, 8, 1),
            (1, 8, 1),
            (2, 8, 1),
            (3, 8, 8),
            (255, 8, 8),
            (256, 8, 8),
            (257, 16, 16),
            (65535, 16, 16),
            (65536, 16, 16),
            (65537, 32, 32),
            (4294967295, 32, 32),
            (4294967296, 32, 32),
        ];
        for (count, payload, scalar) in cases {
            assert_eq!(
                enum_tag_width(count, false),
                Ok(payload),
                "payload count {count}"
            );
            assert_eq!(
                enum_tag_width(count, true),
                Ok(scalar),
                "scalar count {count}"
            );
        }
        for count in [4294967297, u64::MAX] {
            for tag_only in [false, true] {
                assert_eq!(
                    enum_tag_width(count, tag_only),
                    Err(TargetLayoutFailure::InvalidIr)
                );
            }
        }
    }
}

#[cfg(test)]
mod stack_probe_tests {
    use super::TargetLayout;

    #[test]
    fn darwin_uses_the_helper_only_when_native_codegen_accepts_it() {
        for triple in ["aarch64-apple-darwin", "x86_64-apple-darwin"] {
            let target = TargetLayout::for_triple(triple).expect("supported Darwin target");
            assert_eq!(
                target.stack_probe_attributes(true),
                "\"probe-stack\"=\"__chkstk_darwin\"",
                "{triple} with a supported helper"
            );
            assert_eq!(
                target.stack_probe_attributes(false),
                "\"probe-stack\"=\"inline-asm\" \"stack-probe-size\"=\"4096\"",
                "{triple} must retain 4 KiB page probing without the helper"
            );
        }
    }

    #[test]
    fn the_runtime_c_probe_arguments_follow_the_method_generated_code_uses() {
        for (triple, helper, arguments) in [
            (
                "x86_64-unknown-linux-gnu",
                false,
                &["-fstack-clash-protection"][..],
            ),
            (
                "aarch64-unknown-linux-gnu",
                true,
                &["-fstack-clash-protection"][..],
            ),
            ("aarch64-apple-darwin", true, &["-fstack-check"][..]),
            ("x86_64-apple-darwin", true, &["-fstack-check"][..]),
            (
                "aarch64-apple-darwin",
                false,
                &["-Xclang", "-fstack-clash-protection"][..],
            ),
            (
                "x86_64-apple-darwin",
                false,
                &["-Xclang", "-fstack-clash-protection"][..],
            ),
            ("x86_64-w64-windows-gnu", false, &[][..]),
        ] {
            let target = TargetLayout::for_triple(triple).expect("supported target");
            assert_eq!(
                target.runtime_stack_probe_arguments(helper),
                arguments,
                "{triple} with helper {helper}"
            );
        }
    }

    #[test]
    fn non_darwin_attributes_do_not_depend_on_the_darwin_helper() {
        for (triple, attributes) in [
            (
                "aarch64-unknown-linux-gnu",
                "\"probe-stack\"=\"inline-asm\"",
            ),
            ("x86_64-unknown-linux-gnu", "\"probe-stack\"=\"inline-asm\""),
            ("x86_64-w64-windows-gnu", "\"probe-stack\"=\"___chkstk_ms\""),
        ] {
            let target = TargetLayout::for_triple(triple).expect("supported non-Darwin target");
            for helper in [false, true] {
                assert_eq!(
                    target.stack_probe_attributes(helper),
                    attributes,
                    "{triple}"
                );
            }
        }
    }
}
