//! Emission of the [TYPE-9] windows: the window itself, its subscript, and
//! the [OP-10] boundary operations over it.
//!
//! A window carries no per-slot tag and no runtime discriminant: `len` and,
//! on a `Ring`, `head` are the complete typestate [WIN-1]. A boundary
//! operation updates those words and the selected slot through the reference
//! the operand names.
//!
//! The layout is header-first, so the inline and the boxed placement of one
//! shape share one address computation
//! (compiler/storage-representation): a `Slots` is `{ len, slots }` and a
//! `Ring` is `{ len, head, slots }`, each with a `cap` word after `len` in
//! the runtime-capacity placement and none at all where the type constant
//! already fixes it.
//!
//! Slots uses its proved logical offset directly. A Ring window is `len`
//! slots beginning at `head` modulo `cap` [WIN-1], so its subscript at
//! logical offset `i` reads slot `(head + i) mod cap`. Because
//! `head < cap` and `i < len <= cap`, the sum is below `2 * cap` and the
//! modulus is one conditional subtract; no division is emitted.

use crate::{IrBoundary, IrElement, IrMeasure, IrRunLength, IrWindowShape};

use super::*;

/// One emitted window's field layout [TYPE-9, WIN-1].
#[derive(Clone, Copy)]
struct RunShape {
    shape: IrWindowShape,
    element: IrElement,
    /// `Some` is the constant-capacity placement, whose capacity is the type
    /// constant and is stored nowhere.
    capacity: Option<u64>,
}

impl RunShape {
    const fn of(ty: IrType) -> Option<Self> {
        match ty {
            IrType::Window {
                shape,
                element,
                capacity,
            } => Some(Self {
                shape,
                element,
                capacity,
            }),
            _ => None,
        }
    }

    const fn element(self) -> IrElement {
        self.element
    }

    fn element_type(self, program: &IrProgram) -> Result<IrType, BackendFailure> {
        program
            .element(self.element())
            .ok_or(BackendFailure::InvalidIr)
    }

    /// The aggregate field index of `len`, which every row of [MSR-1]'s
    /// table has and which the header-first layout puts first.
    const fn length_field(self) -> u32 {
        0
    }

    /// The aggregate field index of `cap`, which only a runtime-capacity
    /// block stores.
    const fn capacity_field(self) -> Option<u32> {
        match self.capacity {
            Some(_) => None,
            None => Some(1),
        }
    }

    /// The aggregate field index of `head`, which only a `Ring` has [WIN-1].
    const fn head_field(self) -> Option<u32> {
        match (self.shape, self.capacity) {
            (IrWindowShape::Slots | IrWindowShape::Paged, _) => None,
            (IrWindowShape::Ring, Some(_)) => Some(1),
            (IrWindowShape::Ring, None) => Some(2),
        }
    }

    /// The aggregate field index of the slots, or the Paged directory tail.
    const fn slots_field(self) -> u32 {
        match (self.shape, self.capacity) {
            (IrWindowShape::Paged, _) => 3,
            (IrWindowShape::Slots, Some(_)) => 1,
            (IrWindowShape::Slots, None) | (IrWindowShape::Ring, Some(_)) => 2,
            (IrWindowShape::Ring, None) => 3,
        }
    }
}

impl<'program, 'state> FunctionEmitter<'program, 'state> {
    fn run_value_type(&self, run: IrValueId) -> Result<IrType, BackendFailure> {
        Ok(
            match self.value_type(run).ok_or(BackendFailure::InvalidIr)? {
                IrType::Address(referent) => referent.ty(),
                ty => ty,
            },
        )
    }

    /// Whether every element of `run` lies its offset times the element's
    /// stride past the first one, whatever the window stores: the run is
    /// reached by its address, after which its slots follow in the same
    /// block, and it is a `Slots`, whose logical offset is its physical one.
    pub(super) fn run_slots_follow_address(&self, run: IrValueId) -> Result<bool, BackendFailure> {
        if !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Ok(false);
        }
        Ok(RunShape::of(self.run_value_type(run)?)
            .is_some_and(|shape| shape.shape == IrWindowShape::Slots))
    }

    fn run_storage(&mut self, run: IrValueId) -> Result<Option<String>, BackendFailure> {
        if matches!(self.value_type(run), Some(IrType::Address(_))) {
            Ok(Some(self.value_name(run)))
        } else if self.storage.slot(run).is_some() {
            self.value_place(run).map(Some)
        } else {
            Ok(None)
        }
    }

    fn prepare_run_update(
        &mut self,
        result: IrValueId,
        run: IrValueId,
        ty: IrType,
    ) -> Result<IrValueId, BackendFailure> {
        if matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Ok(run);
        }
        if self.storage.slot(result).is_some() {
            let source = self.value_place(run)?;
            let destination = self.value_place(result)?;
            self.copy_storage(ty, &source, &destination)?;
            Ok(result)
        } else {
            Ok(run)
        }
    }

    pub(super) fn run_element_place(
        &mut self,
        run: IrValueId,
        offset: IrValueId,
        element: IrType,
        target_domain: IrTargetDomainObligation,
    ) -> Result<String, BackendFailure> {
        let run_type = self.run_value_type(run)?;
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if target_domain != IrTargetDomainObligation::ElementAddress
            || shape.element_type(self.program)? != element
            || self.value_type(offset)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
        {
            return Err(BackendFailure::InvalidIr);
        }
        let head = self.window_origin(shape, run_type, run)?;
        let physical = self.wrap_offset(shape, run_type, run, &head, &self.value_name(offset))?;
        self.element_pointer(run, shape, run_type, run, &physical)
            .map(|pointer| format!("%{pointer}"))
    }

    /// [OP-13] The empty window over `n` raw slots. Only descriptor words
    /// hold values: WIN-1 leaves every element slot uninitialized.
    pub(super) fn emit_fixed_vector(
        &mut self,
        result: IrValueId,
        ty: IrType,
    ) -> Result<(), BackendFailure> {
        let Some(shape) = RunShape::of(ty) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.capacity.is_none() || shape.shape == IrWindowShape::Paged {
            return Err(BackendFailure::InvalidIr);
        }
        let destination = self.value_place(result)?;
        for field in 0..shape.slots_field() {
            let address = self.aggregate_field_pointer(ty, &destination, field as usize)?;
            writeln!(self.output, "  store i64 0, ptr {address}")?;
        }
        Ok(())
    }

    /// [MSR-1] one measure of a storage shape, read at run time.
    pub(super) fn emit_container_measure(
        &mut self,
        result: IrValueId,
        ty: IrType,
        measure: IrMeasure,
        container: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty
            != (IrType::Integer {
                width: 64,
                signed: false,
            })
        {
            return Err(BackendFailure::InvalidIr);
        }
        // [MSR-1] a key set's count is its first word, held in a value or in
        // its place; the entries an entry binding names keep the set's count
        // in their record's third word [SHARE-2].
        match self.value_type(container) {
            Some(IrType::Address(IrAddressed::KeySet)) if measure == IrMeasure::Bytes => {
                return self.emit_key_set_bytes(result, container);
            }
            Some(IrType::KeySet) if measure == IrMeasure::Bytes => {
                // The byte account lives in the store, so read through the
                // same runtime bridge as an addressed KeySet.
                let address = self.next_temporary()?;
                self.names(&["wf__key_set_bytes"]);
                return writeln!(
                    self.output,
                    "  %{address} = alloca {{ i64, ptr }}
  store {{ i64, ptr }} {}, ptr %{address}
  {} = call i64 @wf__key_set_bytes(ptr %{address})",
                    self.value_name(container),
                    self.value_name(result)
                )
                .map_err(|_| BackendFailure::TextEmission);
            }
            Some(IrType::KeySet) if measure == IrMeasure::Length => {
                return writeln!(
                    self.output,
                    "  {} = extractvalue {{ i64, ptr }} {}, 0",
                    self.value_name(result),
                    self.value_name(container)
                )
                .map_err(|_| BackendFailure::TextEmission);
            }
            Some(IrType::Address(IrAddressed::KeySet)) if measure == IrMeasure::Length => {
                return writeln!(
                    self.output,
                    "  {} = load i64, ptr {}",
                    self.value_name(result),
                    self.value_name(container)
                )
                .map_err(|_| BackendFailure::TextEmission);
            }
            Some(IrType::KeySet | IrType::Address(IrAddressed::KeySet)) => {
                return Err(BackendFailure::InvalidIr);
            }
            _ => {}
        }
        let container_type = self.run_value_type(container)?;
        // A runtime-capacity `Array<T>` has no window at all: every slot
        // holds a value, so the one stored count is its `len`, and x1's
        // [MSR-1] table gives the two `Array` rows neither a `cap` cell nor a
        // `head` cell [WIN-1]. That word heads its block, exactly as a boxed
        // window's does (compiler/storage-representation), and the block is
        // reached only by pointer [TYPE-9].
        if matches!(container_type, IrType::Buffer { .. }) {
            return match measure {
                IrMeasure::Length => {
                    let address = self
                        .run_storage(container)?
                        .ok_or(BackendFailure::InvalidIr)?;
                    let pointer = self.aggregate_field_pointer(container_type, &address, 0)?;
                    writeln!(
                        self.output,
                        "  {} = load i64, ptr {pointer}{}{}",
                        self.value_name(result),
                        storage_alias::Role::ArrayLen.attachment(),
                        self.owner_alias.read(container)
                    )
                    .map_err(|_| BackendFailure::TextEmission)
                }
                IrMeasure::Capacity | IrMeasure::Head | IrMeasure::Pages | IrMeasure::Bytes => {
                    Err(BackendFailure::InvalidIr)
                }
            };
        }
        let Some(shape) = RunShape::of(container_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        let value = match measure {
            IrMeasure::Bytes => return Err(BackendFailure::InvalidIr),
            IrMeasure::Pages => {
                if shape.shape != IrWindowShape::Paged {
                    return Err(BackendFailure::InvalidIr);
                }
                let length = self.run_word(container_type, container, shape.length_field())?;
                self.paged_count(&length, shape.element_type(self.program)?)?
            }
            IrMeasure::Length => self.run_word(container_type, container, shape.length_field())?,
            // `head` is a `Ring`'s alone [WIN-1]; a `Slots` window begins at
            // slot zero and the measure table gives it no cell at all.
            IrMeasure::Head => {
                let field = shape.head_field().ok_or(BackendFailure::InvalidIr)?;
                self.run_word(container_type, container, field)?
            }
            // A constant capacity is the type constant and never reaches
            // emission; a runtime one is the block's own word.
            IrMeasure::Capacity => {
                let field = shape.capacity_field().ok_or(BackendFailure::InvalidIr)?;
                self.run_word(container_type, container, field)?
            }
        };
        writeln!(
            self.output,
            "  {} = add i64 {value}, 0",
            self.value_name(result)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// [REF-4] one range reference formed over typed owner storage.
    ///
    /// The window is `len` slots beginning at `head`, and the row's own
    /// requirement `vector.head <= vector.cap` is discharged before
    /// this operation exists [BLK-0], so `head + len <= cap` and the window
    /// is one contiguous range: the descriptor is the address of slot `head`
    /// together with `len`, and no modulus is emitted.
    ///
    /// A complete array instead contributes its type's length and the address
    /// of its first slot, without descriptor metadata in the owner.
    /// A descriptor that is not `measured` states no length, and the window's
    /// is not read.
    /// Both view modes point into the checked owner's stable storage. A
    /// descriptor copy does not create storage or prolong its lifetime.
    pub(super) fn emit_slice_from_run(
        &mut self,
        result: IrValueId,
        ty: IrType,
        run: IrValueId,
        length: IrRunLength,
    ) -> Result<(), BackendFailure> {
        let measured = match length {
            IrRunLength::Unstated => false,
            IrRunLength::ReadForSplit => self.sequential_clones.is_none(),
        };
        if let IrType::Run { element } = ty {
            return self.emit_paged_run(result, run, element, measured);
        }
        let IrType::Range { element } = ty else {
            return Err(BackendFailure::InvalidIr);
        };
        let run_type = self.run_value_type(run)?;
        if let IrType::Array {
            element: actual,
            length,
        } = run_type
        {
            if actual != element || !matches!(self.value_type(run), Some(IrType::Address(_))) {
                return Err(BackendFailure::InvalidIr);
            }
            let pointer = self.value_name(run);
            return self.emit_slice_descriptor(result, ty, &pointer, length);
        }
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.element_type(self.program)?
            != self
                .program
                .element(element)
                .ok_or(BackendFailure::InvalidIr)?
        {
            return Err(BackendFailure::InvalidIr);
        }
        let head = self.window_origin(shape, run_type, run)?;
        if !measured {
            let pointer = self.element_pointer(result, shape, run_type, run, &head)?;
            let descriptor_type = self.output.type_name(self.program, ty)?;
            return writeln!(
                self.output,
                "  {} = insertvalue {descriptor_type} zeroinitializer, ptr %{pointer}, 0",
                self.value_name(result),
            )
            .map_err(|_| BackendFailure::TextEmission);
        }
        let length = self.run_word(run_type, run, shape.length_field())?;
        let pointer = self.element_pointer(result, shape, run_type, run, &head)?;
        let descriptor_type = self.output.type_name(self.program, ty)?;
        let partial = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{partial} = insertvalue {descriptor_type} zeroinitializer, ptr %{pointer}, 0\n  {} = insertvalue {descriptor_type} %{partial}, i64 {length}, 1",
            self.value_name(result),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// [OP-4, WIN-1] one discharged subscript read at logical offset `i`.
    pub(super) fn emit_run_index(
        &mut self,
        result: IrValueId,
        ty: IrType,
        run: IrValueId,
        offset: IrValueId,
        target_domain: IrTargetDomainObligation,
    ) -> Result<(), BackendFailure> {
        if target_domain != IrTargetDomainObligation::ElementAddress {
            return Err(BackendFailure::InvalidIr);
        }
        let run_type = self.run_value_type(run)?;
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.element_type(self.program)? != ty
            || self.value_type(offset)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
        {
            return Err(BackendFailure::InvalidIr);
        }
        let head = self.window_origin(shape, run_type, run)?;
        let offset = self.value_name(offset);
        let physical = self.wrap_offset(shape, run_type, run, &head, &offset)?;
        let element_pointer = self.element_pointer(result, shape, run_type, run, &physical)?;
        self.load_place_result(result, ty, &format!("%{element_pointer}"))
    }

    /// [OP-10] capture the old physical slot, move the descriptor and return
    /// its element. Descriptor words and a nonempty element's bytes are
    /// disjoint in both Slots and Ring; a zero-sized element touches no bytes.
    /// No call, release or source observation intervenes. Writing the header
    /// first lets LLVM forward the element through later aggregate moves.
    pub(super) fn emit_run_taken(
        &mut self,
        result: IrValueId,
        ty: IrType,
        row: IrBoundary,
        run: IrValueId,
    ) -> Result<(), BackendFailure> {
        if row.places() || !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Err(BackendFailure::InvalidIr);
        }
        let run_type = self.run_value_type(run)?;
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.element_type(self.program)? != ty {
            return Err(BackendFailure::InvalidIr);
        }
        let physical = self.boundary_slot(shape, run_type, run, row)?;
        let element_pointer = self.element_pointer(result, shape, run_type, run, &physical)?;
        self.move_run_boundary(shape, run_type, run, row)?;
        self.load_place_result(result, ty, &format!("%{element_pointer}"))
    }

    /// [OP-10] place an element, then move the boundary.
    pub(super) fn emit_run_boundary(
        &mut self,
        result: IrValueId,
        ty: IrType,
        row: IrBoundary,
        run: IrValueId,
        value: Option<IrValueId>,
    ) -> Result<(), BackendFailure> {
        let run_type = self.run_value_type(run)?;
        if ty != IrType::Unit || !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Err(BackendFailure::InvalidIr);
        }
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        let Some(value) = value else {
            return Err(BackendFailure::InvalidIr);
        };
        if !row.places() || self.value_type(value) != Some(shape.element_type(self.program)?) {
            return Err(BackendFailure::InvalidIr);
        }
        let updated = self.prepare_run_update(result, run, run_type)?;
        let physical = self.boundary_slot(shape, run_type, run, row)?;
        let element_pointer = self.element_pointer(result, shape, run_type, updated, &physical)?;
        self.store_source_value_at(value, &format!("%{element_pointer}"))?;
        self.move_run_boundary(shape, run_type, run, row)?;
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    fn move_run_boundary(
        &mut self,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
        row: IrBoundary,
    ) -> Result<(), BackendFailure> {
        let length = self.run_word(run_type, run, shape.length_field())?;
        // The new descriptor words. A back operation leaves `head` where it
        // was; a front operation moves it by one, modulo the capacity.
        let new_length = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{new_length} = {} i64 {length}, 1",
            if row.places() { "add" } else { "sub" },
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        // A front row's new window origin is exactly the slot it just
        // touched: a front placement's is the slot it wrote, and a front
        // removal's is one past the slot it read.
        let new_head = if row.front() {
            Some(if row.places() {
                self.boundary_slot(shape, run_type, run, row)?
            } else {
                let head = self.window_origin(shape, run_type, run)?;
                self.wrap_offset(shape, run_type, run, &head, "1")?
            })
        } else {
            None
        };
        let destination = self.run_storage(run)?.ok_or(BackendFailure::InvalidIr)?;
        let owner_alias = if shape.capacity.is_none() {
            self.owner_alias.write(run)
        } else {
            String::new()
        };
        let length_address =
            self.aggregate_field_pointer(run_type, &destination, shape.length_field() as usize)?;
        writeln!(
            self.output,
            "  store i64 %{new_length}, ptr {length_address}{}{}",
            storage_alias::runtime_word(run_type, shape.length_field()),
            owner_alias
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        // Only a `Ring` stores a window origin [WIN-1]; a `Slots` window
        // begins at slot zero and no operation moves it, so a front
        // operation over one is no row of [OP-10] this emitter can serve.
        if let Some(new_head) = new_head {
            let field = shape.head_field().ok_or(BackendFailure::InvalidIr)?;
            let head_address =
                self.aggregate_field_pointer(run_type, &destination, field as usize)?;
            writeln!(
                self.output,
                "  store i64 {new_head}, ptr {head_address}{}{}",
                storage_alias::runtime_word(run_type, field),
                owner_alias
            )
            .map_err(|_| BackendFailure::TextEmission)?;
        }
        Ok(())
    }

    /// The physical slot one boundary operation touches [WIN-1].
    ///
    /// A back operation touches the slot one past the window's last, which is
    /// `(head + len) mod cap` for a placement and `(head + len - 1) mod cap`
    /// for a removal; a front placement touches `(head + cap - 1) mod cap`
    /// and a front removal touches `head` itself.
    fn boundary_slot(
        &mut self,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
        row: IrBoundary,
    ) -> Result<String, BackendFailure> {
        let head = self.window_origin(shape, run_type, run)?;
        match row {
            IrBoundary::TakeFront => Ok(head),
            // Placement proves cap > 0 and the Ring invariant gives head <
            // cap. Select a positive predecessor base before subtracting:
            // head + cap - 1 can overflow even for header-only storage.
            IrBoundary::PlaceFront => {
                let capacity = self.run_capacity(shape, run_type, run)?;
                let at_start = self.next_temporary()?;
                let predecessor = self.next_temporary()?;
                let physical = self.next_temporary()?;
                writeln!(
                    self.output,
                    "  %{at_start} = icmp eq i64 {head}, 0\n  %{predecessor} = select i1 %{at_start}, i64 {capacity}, i64 {head}\n  %{physical} = sub i64 %{predecessor}, 1",
                )
        .map_err(|_| BackendFailure::TextEmission)?;
                Ok(format!("%{physical}"))
            }
            IrBoundary::PlaceBack | IrBoundary::TakeBack => {
                let length = self.run_word(run_type, run, shape.length_field())?;
                let offset = if row.places() {
                    length
                } else {
                    let previous = self.next_temporary()?;
                    writeln!(self.output, "  %{previous} = sub i64 {length}, 1")
                        .map_err(|_| BackendFailure::TextEmission)?;
                    format!("%{previous}")
                };
                self.wrap_offset(shape, run_type, run, &head, &offset)
            }
        }
    }

    /// A Slots offset already names its physical slot: OP-4 and OP-10 prove
    /// the selected element exists, or that a placement has spare capacity.
    /// Only Ring needs `(base + offset) mod cap` [WIN-1].
    fn wrap_offset(
        &mut self,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
        base: &str,
        offset: &str,
    ) -> Result<String, BackendFailure> {
        if shape.shape != IrWindowShape::Ring {
            return Ok(offset.to_owned());
        }
        let capacity = self.run_capacity(shape, run_type, run)?;
        let sum = self.next_temporary()?;
        let over = self.next_temporary()?;
        let wrapped = self.next_temporary()?;
        let physical = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{sum} = add i64 {base}, {offset}\n  %{over} = icmp uge i64 %{sum}, {capacity}\n  %{wrapped} = sub i64 %{sum}, {capacity}\n  %{physical} = select i1 %{over}, i64 %{wrapped}, i64 %{sum}",
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        Ok(format!("%{physical}"))
    }

    /// One descriptor word of a run.
    fn run_word(
        &mut self,
        run_type: IrType,
        run: IrValueId,
        field: u32,
    ) -> Result<String, BackendFailure> {
        let llvm = self.output.type_name(self.program, run_type)?;
        let word = self.next_temporary()?;
        if let Some(address) = self.run_storage(run)? {
            let pointer = self.aggregate_field_pointer(run_type, &address, field as usize)?;
            let owner_alias = if storage_alias::runtime_word(run_type, field).is_empty() {
                String::new()
            } else {
                self.owner_alias.read(run)
            };
            writeln!(
                self.output,
                "  %{word} = load i64, ptr {pointer}{}{}",
                storage_alias::runtime_word(run_type, field),
                owner_alias
            )
            .map_err(|_| BackendFailure::TextEmission)?;
            return Ok(format!("%{word}"));
        }
        writeln!(
            self.output,
            "  %{word} = extractvalue {llvm} {}, {field}",
            self.value_name(run),
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        Ok(format!("%{word}"))
    }

    /// The run's capacity: a `FixedVector`'s type constant, or a `Vector`'s
    /// own descriptor word.
    fn run_capacity(
        &mut self,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
    ) -> Result<String, BackendFailure> {
        match (shape.capacity, shape.capacity_field()) {
            (Some(capacity), _) => Ok(capacity.to_string()),
            (None, Some(field)) => self.run_word(run_type, run, field),
            (None, None) => Err(BackendFailure::InvalidIr),
        }
    }

    /// The window origin [WIN-1]: a `Ring`'s stored `head`, and the constant
    /// zero for a `Slots`, whose window begins at slot zero and whose
    /// measure table gives it no `head` cell at all.
    fn window_origin(
        &mut self,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
    ) -> Result<String, BackendFailure> {
        match shape.head_field() {
            Some(field) => self.run_word(run_type, run, field),
            None => Ok("0".to_owned()),
        }
    }

    /// The address of one physical slot of a window.
    ///
    /// The slots follow the header in the same block in both placements
    /// (compiler/storage-representation), so one `getelementptr` serves the
    /// inline window and the boxed one alike; only where the block address
    /// comes from differs.
    fn element_pointer(
        &mut self,
        _result: IrValueId,
        shape: RunShape,
        run_type: IrType,
        run: IrValueId,
        physical: &str,
    ) -> Result<String, BackendFailure> {
        if shape.shape == IrWindowShape::Paged {
            let address = self.run_storage(run)?.ok_or(BackendFailure::InvalidIr)?;
            let directory = self.paged_directory(&address)?;
            return self.paged_element_pointer(
                &directory,
                physical,
                shape.element_type(self.program)?,
            );
        }
        let physical = self.element_address_index(shape.element_type(self.program)?, physical)?;
        let llvm = self.output.type_name(self.program, run_type)?;
        let slot = self.run_storage(run)?.ok_or(BackendFailure::InvalidIr)?;
        let pointer = self.next_temporary()?;
        if self.window_address_facts == WindowAddressFacts::Emit {
            // For positive stride S, the qualified complete object or
            // allocation has H + cap*S within the signed address domain.
            // OP-4/OP-10 and WIN-1 bound this physical index by cap, including
            // an empty range's one-past pointer. Its i64 value is therefore
            // nonnegative; for zero stride the actual operand above is zero.
            // Together with inbounds and the containing parent's qualified
            // extent, this states that the payload offset cannot reach back
            // into the header. It does not constrain logical Ring wrap sums.
            self.intrinsics.insert(IntrinsicDeclaration::Assume);
            self.output.symbol("llvm.assume");
            writeln!(
                self.output,
                "  %{pointer}.nonnegative = icmp sge i64 {physical}, 0\n  call void @llvm.assume(i1 %{pointer}.nonnegative)"
            )
        .map_err(|_| BackendFailure::TextEmission)?;
        }
        writeln!(
            self.output,
            "  %{pointer} = getelementptr inbounds {llvm}, ptr {slot}, i64 0, i32 {}, i64 {physical}",
            shape.slots_field(),
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        Ok(pointer)
    }
}

/// The label one shift leaves its block at: the loop is three LLVM blocks, so
/// a later phi in the same IR block must name the block the walk fell out of.
pub(super) fn run_shift_done_label(result: IrValueId) -> String {
    format!("run.shift.done.v{}", result.ordinal())
}

fn run_shift_head_label(result: IrValueId) -> String {
    format!("run.shift.head.v{}", result.ordinal())
}

fn run_shift_body_label(result: IrValueId) -> String {
    format!("run.shift.body.v{}", result.ordinal())
}

fn run_shift_pre_label(result: IrValueId) -> String {
    format!("run.shift.pre.v{}", result.ordinal())
}

pub(super) fn run_transfer_done_label(result: IrValueId) -> String {
    format!("run.move.done.v{}", result.ordinal())
}

fn run_transfer_head_label(result: IrValueId) -> String {
    format!("run.move.head.v{}", result.ordinal())
}

fn run_transfer_body_label(result: IrValueId) -> String {
    format!("run.move.body.v{}", result.ordinal())
}

fn run_transfer_pre_label(result: IrValueId) -> String {
    format!("run.move.pre.v{}", result.ordinal())
}

fn run_clear_label(result: IrValueId, part: &str) -> String {
    format!("run.clear.{part}.v{}", result.ordinal())
}

pub(super) fn window_block_ready_label(result: IrValueId) -> String {
    format!("window.block.ready.v{}", result.ordinal())
}

fn window_block_oom_label(result: IrValueId) -> String {
    format!("window.block.oom.v{}", result.ordinal())
}

fn window_block_allocate_label(result: IrValueId) -> String {
    format!("window.block.allocate.v{}", result.ordinal())
}

impl<'program, 'state> FunctionEmitter<'program, 'state> {
    /// The byte size of one element of this window, as the target's own
    /// layout of it. Target qualification proved it no larger than the
    /// source ceiling [OP-9, STOR-6].
    fn window_element_size(&mut self, shape: RunShape) -> Result<String, BackendFailure> {
        let element = self
            .output
            .type_name(self.program, shape.element_type(self.program)?)?;
        Ok(format!(
            "ptrtoint (ptr getelementptr ({element}, ptr null, i64 1) to i64)"
        ))
    }

    /// The byte offset of the first slot: the block's header, which the
    /// header-first layout puts ahead of the elements
    /// (compiler/storage-representation).
    fn window_header_size(
        &mut self,
        shape: RunShape,
        run_type: IrType,
    ) -> Result<String, BackendFailure> {
        let block = self.output.type_name(self.program, run_type)?;
        Ok(format!(
            "ptrtoint (ptr getelementptr ({block}, ptr null, i64 0, i32 {}) to i64)",
            shape.slots_field()
        ))
    }

    /// Copies one element between two physical slots of two windows.
    fn copy_between_slots(
        &mut self,
        element: IrType,
        source: &str,
        destination: &str,
    ) -> Result<(), BackendFailure> {
        self.copy_storage(element, source, destination)
    }

    /// [OP-10] `insert_at`'s and `remove_at`'s one shift of `window.filled`,
    /// with the boundary move that shift makes room for or closes.
    ///
    /// The walk runs in the direction that never overwrites a slot it has
    /// not yet read, and every slot it touches is reached through the
    /// window's own coordinate system, so one walk serves a `Slots` and a
    /// wrapped `Ring` alike [WIN-1].
    pub(super) fn emit_run_shift(
        &mut self,
        result: IrValueId,
        ty: IrType,
        run: IrValueId,
        index: IrValueId,
        open: bool,
    ) -> Result<(), BackendFailure> {
        let run_type = self.run_value_type(run)?;
        if ty != IrType::Unit || !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Err(BackendFailure::InvalidIr);
        }
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if self.value_type(index)
            != Some(IrType::Integer {
                width: 64,
                signed: false,
            })
        {
            return Err(BackendFailure::InvalidIr);
        }
        let element = shape.element_type(self.program)?;
        let index = self.value_name(index);
        let pre = run_shift_pre_label(result);
        let head_label = run_shift_head_label(result);
        let body = run_shift_body_label(result);
        let done = run_shift_done_label(result);
        {
            writeln!(self.output, "  br label %{pre}").map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(pre.to_string());
        };
        let length = self.run_word(run_type, run, shape.length_field())?;
        let origin = self.window_origin(shape, run_type, run)?;
        // A closing shift stops one slot below the window's last.
        let limit = if open {
            index.clone()
        } else {
            let limit = self.next_temporary()?;
            writeln!(self.output, "  %{limit} = sub i64 {length}, 1")
                .map_err(|_| BackendFailure::TextEmission)?;
            format!("%{limit}")
        };
        let counter = self.next_temporary()?;
        let stepped = self.next_temporary()?;
        let more = self.next_temporary()?;
        let start = if open { length.clone() } else { index.clone() };
        let comparison = if open { "ugt" } else { "ult" };
        {
            writeln!(self.output, "  br label %{head_label}")
                .map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(head_label.to_string());
            write!(self.output, "  %{counter} = phi i64 [ {start}, %{pre} ], [ %{stepped}, %{body} ]\n  %{more} = icmp {comparison} i64 %{counter}, {limit}\n  br i1 %{more}, label %{body}, label %{done}\n").map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(body.to_string());
        };
        writeln!(
            self.output,
            "  %{stepped} = {} i64 %{counter}, 1",
            if open { "sub" } else { "add" }
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        // An opening shift reads the slot below and writes the one at the
        // counter; a closing shift reads the slot above and writes the one at
        // the counter.
        let destination_offset =
            self.wrap_offset(shape, run_type, run, &origin, &format!("%{counter}"))?;
        let destination =
            self.element_pointer(result, shape, run_type, run, &destination_offset)?;
        let source_offset =
            self.wrap_offset(shape, run_type, run, &origin, &format!("%{stepped}"))?;
        let source = self.element_pointer(result, shape, run_type, run, &source_offset)?;
        self.copy_between_slots(element, &format!("%{source}"), &format!("%{destination}"))?;
        {
            writeln!(self.output, "  br label %{head_label}")
                .map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(done.to_string());
        };
        // The boundary move the shift opened or closed.
        let moved = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{moved} = {} i64 {length}, 1",
            if open { "add" } else { "sub" }
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let storage = self.run_storage(run)?.ok_or(BackendFailure::InvalidIr)?;
        let length_address =
            self.aggregate_field_pointer(run_type, &storage, shape.length_field() as usize)?;
        writeln!(
            self.output,
            "  store i64 %{moved}, ptr {length_address}{}",
            storage_alias::runtime_word(run_type, shape.length_field())
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    /// [OP-10] `insert_at`'s placement into the slot the shift opened.
    pub(super) fn emit_run_insert(
        &mut self,
        result: IrValueId,
        ty: IrType,
        run: IrValueId,
        index: IrValueId,
        value: IrValueId,
    ) -> Result<(), BackendFailure> {
        let run_type = self.run_value_type(run)?;
        if ty != IrType::Unit || !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Err(BackendFailure::InvalidIr);
        }
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        let element = shape.element_type(self.program)?;
        if self.value_type(value) != Some(element) {
            return Err(BackendFailure::InvalidIr);
        }
        let origin = self.window_origin(shape, run_type, run)?;
        let offset = self.value_name(index);
        let physical = self.wrap_offset(shape, run_type, run, &origin, &offset)?;
        let slot = self.element_pointer(result, shape, run_type, run, &physical)?;
        self.store_source_value_at(value, &format!("%{slot}"))?;
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    /// [OP-10] the run of elements `append` and `split_off` move between two
    /// windows, and the two boundary moves that go with it.
    pub(super) fn emit_run_transfer(
        &mut self,
        result: IrValueId,
        ty: IrType,
        destination: IrValueId,
        source: IrValueId,
        index: IrValueId,
    ) -> Result<(), BackendFailure> {
        let destination_type = self.run_value_type(destination)?;
        let source_type = self.run_value_type(source)?;
        if ty != IrType::Unit
            || !matches!(self.value_type(destination), Some(IrType::Address(_)))
            || !matches!(self.value_type(source), Some(IrType::Address(_)))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let (Some(destination_shape), Some(source_shape)) =
            (RunShape::of(destination_type), RunShape::of(source_type))
        else {
            return Err(BackendFailure::InvalidIr);
        };
        let element = source_shape.element_type(self.program)?;
        if destination_shape.element_type(self.program)? != element {
            return Err(BackendFailure::InvalidIr);
        }
        let index = self.value_name(index);
        let pre = run_transfer_pre_label(result);
        let head_label = run_transfer_head_label(result);
        let body = run_transfer_body_label(result);
        let done = run_transfer_done_label(result);
        let commit = format!("{done}.commit");
        let empty = self.next_temporary()?;
        {
            writeln!(self.output, "  br label %{pre}").map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(pre.to_string());
        };
        let source_length = self.run_word(source_type, source, source_shape.length_field())?;
        let destination_length = self.run_word(
            destination_type,
            destination,
            destination_shape.length_field(),
        )?;
        let source_origin = self.window_origin(source_shape, source_type, source)?;
        let destination_origin =
            self.window_origin(destination_shape, destination_type, destination)?;
        let count = self.next_temporary()?;
        let counter = self.next_temporary()?;
        let stepped = self.next_temporary()?;
        let more = self.next_temporary()?;
        {
            write!(
                self.output,
                "  %{count} = sub i64 {source_length}, {index}\n  %{empty} = icmp eq i64 %{count}, 0\n  br i1 %{empty}, label %{done}, label %{head_label}\n"
            )
        .map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(head_label.to_string());
            write!(self.output, "  %{counter} = phi i64 [ 0, %{pre} ], [ %{stepped}, %{body} ]\n  %{more} = icmp ult i64 %{counter}, %{count}\n  br i1 %{more}, label %{body}, label %{commit}\n").map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(body.to_string());
            writeln!(self.output, "  %{stepped} = add i64 %{counter}, 1")
                .map_err(|_| BackendFailure::TextEmission)?;
        };
        let source_logical = self.next_temporary()?;
        let destination_logical = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{source_logical} = add i64 {index}, %{counter}\n  %{destination_logical} = add i64 {destination_length}, %{counter}"
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let source_offset = self.wrap_offset(
            source_shape,
            source_type,
            source,
            &source_origin,
            &format!("%{source_logical}"),
        )?;
        let source_slot =
            self.element_pointer(result, source_shape, source_type, source, &source_offset)?;
        let destination_offset = self.wrap_offset(
            destination_shape,
            destination_type,
            destination,
            &destination_origin,
            &format!("%{destination_logical}"),
        )?;
        let destination_slot = self.element_pointer(
            result,
            destination_shape,
            destination_type,
            destination,
            &destination_offset,
        )?;
        self.copy_between_slots(
            element,
            &format!("%{source_slot}"),
            &format!("%{destination_slot}"),
        )?;
        {
            writeln!(self.output, "  br label %{head_label}")
                .map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(commit);
        };
        let grown = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{grown} = add i64 {destination_length}, %{count}"
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let source_storage = self.run_storage(source)?.ok_or(BackendFailure::InvalidIr)?;
        let source_length_address = self.aggregate_field_pointer(
            source_type,
            &source_storage,
            source_shape.length_field() as usize,
        )?;
        writeln!(
            self.output,
            "  store i64 {index}, ptr {source_length_address}{}",
            storage_alias::runtime_word(source_type, source_shape.length_field())
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let destination_storage = self
            .run_storage(destination)?
            .ok_or(BackendFailure::InvalidIr)?;
        let destination_length_address = self.aggregate_field_pointer(
            destination_type,
            &destination_storage,
            destination_shape.length_field() as usize,
        )?;
        writeln!(
            self.output,
            "  store i64 %{grown}, ptr {destination_length_address}{}",
            storage_alias::runtime_word(destination_type, destination_shape.length_field())
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        writeln!(self.output, "  br label %{done}")?;
        self.output.open_block(done);
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    /// [OP-10] `clear`: release the old window's elements in ascending
    /// logical order, then store zero to `len`.
    ///
    /// The element walk exists only when the element type's release action
    /// is non-empty, read from the one release classification [PROV-6]; an
    /// element type with empty release emits the length test and the store
    /// alone, so its work is independent of `len` and `cap`. A window whose
    /// `len` is already zero is not written: a zero-capacity runtime window is
    /// the shared immutable empty header [TYPE-12], and its `len` is zero.
    /// `cap`, a Ring's `head`, the slots and a Paged's pages are untouched, and
    /// nothing is allocated or freed besides what the elements own.
    pub(super) fn emit_run_clear(
        &mut self,
        result: IrValueId,
        ty: IrType,
        run: IrValueId,
    ) -> Result<(), BackendFailure> {
        let run_type = self.run_value_type(run)?;
        if ty != IrType::Unit || !matches!(self.value_type(run), Some(IrType::Address(_))) {
            return Err(BackendFailure::InvalidIr);
        }
        let Some(shape) = RunShape::of(run_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        let element = shape.element_type(self.program)?;
        let releases = cleanup::type_requires_cleanup(self.program, element)?;
        let pre = run_clear_label(result, "pre");
        let head_label = run_clear_label(result, "head");
        let body = run_clear_label(result, "body");
        let commit = run_clear_label(result, "commit");
        let done = run_clear_label(result, "done");
        writeln!(self.output, "  br label %{pre}").map_err(|_| BackendFailure::TextEmission)?;
        self.output.open_block(pre.clone());
        let length = self.run_word(run_type, run, shape.length_field())?;
        let origin = if releases {
            Some(self.window_origin(shape, run_type, run)?)
        } else {
            None
        };
        let empty = self.next_temporary()?;
        let first = if releases { &head_label } else { &commit };
        writeln!(
            self.output,
            "  %{empty} = icmp eq i64 {length}, 0\n  br i1 %{empty}, label %{done}, label %{first}"
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        if let Some(origin) = origin {
            let counter = self.next_temporary()?;
            let stepped = self.next_temporary()?;
            let more = self.next_temporary()?;
            self.output.open_block(head_label.clone());
            write!(
                self.output,
                "  %{counter} = phi i64 [ 0, %{pre} ], [ %{stepped}, %{body} ]\n  %{more} = icmp ult i64 %{counter}, {length}\n  br i1 %{more}, label %{body}, label %{commit}\n"
            )
            .map_err(|_| BackendFailure::TextEmission)?;
            self.output.open_block(body.clone());
            writeln!(self.output, "  %{stepped} = add i64 %{counter}, 1")
                .map_err(|_| BackendFailure::TextEmission)?;
            let physical =
                self.wrap_offset(shape, run_type, run, &origin, &format!("%{counter}"))?;
            let slot = self.element_pointer(result, shape, run_type, run, &physical)?;
            // [PROV-6] the element's own release action, read where it lies;
            // the walk emits straight-line calls, so `body` is still the block
            // that branches back.
            cleanup::emit_cleanup(
                self.program,
                self.cleanup,
                &mut self.output,
                &mut self.temporary,
                element,
                cleanup::CleanupOperand::Address(format!("%{slot}")),
            )?;
            writeln!(self.output, "  br label %{head_label}")
                .map_err(|_| BackendFailure::TextEmission)?;
        }
        self.output.open_block(commit);
        let storage = self.run_storage(run)?.ok_or(BackendFailure::InvalidIr)?;
        let length_address =
            self.aggregate_field_pointer(run_type, &storage, shape.length_field() as usize)?;
        writeln!(
            self.output,
            "  store i64 0, ptr {length_address}{}\n  br label %{done}",
            storage_alias::runtime_word(run_type, shape.length_field())
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.output.open_block(done);
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    /// [OP-13] one runtime-capacity window block and the cell that owns it.
    ///
    /// The block is `[len | cap | head? | slots]`: positive capacity owns
    /// one allocation and zero capacity shares the immutable empty header.
    /// The cell pointer is the block pointer and every later access reaches
    /// the header and the slots through one address
    /// (compiler/storage-representation). The window starts empty, which is
    /// exactly what the row's `ensures` publishes.
    pub(super) fn emit_window_block_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        capacity: IrValueId,
        obligations: crate::IrAllocationObligations,
    ) -> Result<(), BackendFailure> {
        if !obligations.target_domains.is_complete() || ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let IrNominalKind::Box { referent, .. } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let block_type = *referent;
        let Some(shape) = RunShape::of(block_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.capacity.is_some()
            || self.value_type(capacity)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
        {
            return Err(BackendFailure::InvalidIr);
        }
        if shape.shape == IrWindowShape::Paged {
            return self.emit_paged_new(result, ty, shape.element_type(self.program)?, capacity);
        }
        let element_size = self.window_element_size(shape)?;
        let header_size = self.window_header_size(shape, block_type)?;
        let nonnull = self.next_temporary()?;
        let fresh = self.next_temporary()?;
        let empty_count = self.next_temporary()?;
        let ready = window_block_ready_label(result);
        let oom = window_block_oom_label(result);
        let allocate = window_block_allocate_label(result);
        let empty = format!("{allocate}.empty");
        let size = format!("{allocate}.size");
        let init = format!("{allocate}.init");
        let count = self.value_name(capacity);
        self.output.symbol("wf__empty_window");
        writeln!(
            self.output,
            "  %{empty_count} = icmp eq i64 {count}, 0\n  br i1 %{empty_count}, label %{empty}, label %{size}"
        )?;
        self.output.open_block(empty.clone());
        writeln!(self.output, "  br label %{ready}")?;
        self.output.open_block(size);
        let bytes =
            self.emit_allocation_size(&count, &element_size, &header_size, &oom, &allocate)?;
        self.output.symbol("wf__heap_take");
        writeln!(
            self.output,
            "  %{fresh} = call ptr @wf__heap_take(i64 {bytes})\n  %{nonnull} = icmp ne ptr %{fresh}, null\n  br i1 %{nonnull}, label %{init}, label %{oom}"
        )?;
        self.output.open_block(oom);
        self.output.symbol("wf_resource_abort");
        writeln!(
            self.output,
            "  call void @wf_resource_abort()\n  unreachable"
        )?;
        self.output.open_block(init.clone());
        let block_address = format!("%{fresh}");
        let length_address = self.aggregate_field_pointer(
            block_type,
            &block_address,
            shape.length_field() as usize,
        )?;
        writeln!(
            self.output,
            "  store i64 0, ptr {length_address}{}",
            storage_alias::runtime_word(block_type, shape.length_field())
        )?;
        let capacity_field = shape.capacity_field().ok_or(BackendFailure::InvalidIr)?;
        let capacity_address =
            self.aggregate_field_pointer(block_type, &block_address, capacity_field as usize)?;
        writeln!(
            self.output,
            "  store i64 {count}, ptr {capacity_address}{}",
            storage_alias::runtime_word(block_type, capacity_field)
        )?;
        if let Some(head) = shape.head_field() {
            let head_address =
                self.aggregate_field_pointer(block_type, &block_address, head as usize)?;
            writeln!(
                self.output,
                "  store i64 0, ptr {head_address}{}",
                storage_alias::runtime_word(block_type, head)
            )?;
        }
        writeln!(self.output, "  br label %{ready}")?;
        self.output.open_block(ready);
        writeln!(
            self.output,
            "  {} = phi ptr [ @wf__empty_window, %{empty} ], [ %{fresh}, %{init} ]",
            self.value_name(result)
        )?;
        Ok(())
    }

    /// [OP-10] `grow`: the cell's content is reallocated at the new
    /// capacity.
    ///
    /// One `wf__heap_retake` keeps the header and the filled slots: the
    /// runtime copies a block below 1024 bytes into a fresh one and calls
    /// `realloc`, possibly in place, for a larger block. Zero growth leaves
    /// the shared empty header alone; positive growth of zero-stride
    /// elements takes a writable header when the old capacity is zero.
    /// The cell's pointer
    /// slot takes the returned block, which then records the new capacity.
    /// [EXEC-1] makes an address change legal at every value, because no
    /// judgment depends on the block's address; a failed retake leaves the
    /// old block and terminates [STOR-8].
    pub(super) fn emit_window_grow(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        cell: IrValueId,
        capacity: IrValueId,
        obligations: crate::IrAllocationObligations,
    ) -> Result<(), BackendFailure> {
        if !obligations.target_domains.is_complete()
            || ty != IrType::Unit
            || self.value_type(cell) != Some(IrType::Address(IrAddressed::Nominal(nominal)))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let IrNominalKind::Box { referent, .. } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let block_type = *referent;
        let Some(shape) = RunShape::of(block_type) else {
            return Err(BackendFailure::InvalidIr);
        };
        if shape.shape == IrWindowShape::Paged {
            return self.emit_paged_grow(
                result,
                ty,
                shape.element_type(self.program)?,
                cell,
                capacity,
            );
        }
        if shape.capacity.is_some() || shape.shape != IrWindowShape::Slots {
            return Err(BackendFailure::InvalidIr);
        }
        let element_size = self.window_element_size(shape)?;
        let header_size = self.window_header_size(shape, block_type)?;
        let cell_address = self.value_name(cell);
        let old = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{old} = load ptr, ptr {cell_address}{}",
            storage_alias::Role::BoxOwner.attachment()
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let capacity_field = shape.capacity_field().ok_or(BackendFailure::InvalidIr)?;
        let old_capacity_address =
            self.aggregate_field_pointer(block_type, &format!("%{old}"), capacity_field as usize)?;
        let old_capacity = self.next_temporary()?;
        writeln!(
            self.output,
            "  %{old_capacity} = load i64, ptr {old_capacity_address}{}",
            storage_alias::runtime_word(block_type, capacity_field)
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let fresh = self.next_temporary()?;
        let nonnull = self.next_temporary()?;
        let empty_count = self.next_temporary()?;
        let ready = window_block_ready_label(result);
        let oom = window_block_oom_label(result);
        let allocate = window_block_allocate_label(result);
        let size = format!("{allocate}.size");
        let init = format!("{allocate}.init");
        let count = self.value_name(capacity);
        // PRE-1 proves new cap >= old cap: new cap zero means the old
        // window is empty too, and no header or owner store is necessary.
        writeln!(
            self.output,
            "  %{empty_count} = icmp eq i64 {count}, 0\n  br i1 %{empty_count}, label %{ready}, label %{size}"
        )?;
        self.output.open_block(size);
        let old_bytes = self.emit_allocation_size(
            &format!("%{old_capacity}"),
            &element_size,
            &header_size,
            &oom,
            &format!("{allocate}.old_size"),
        )?;
        let bytes =
            self.emit_allocation_size(&count, &element_size, &header_size, &oom, &allocate)?;
        // Every positive growth retakes: from the shared empty header the
        // runtime always takes a writable block and copies the header.
        self.output.symbol("wf__heap_retake");
        writeln!(
            self.output,
            "  %{fresh} = call ptr @wf__heap_retake(ptr %{old}, i64 {old_bytes}, i64 {bytes})"
        )?;
        writeln!(
            self.output,
            "  %{nonnull} = icmp ne ptr %{fresh}, null\n  br i1 %{nonnull}, label %{init}, label %{oom}"
        )?;
        self.output.open_block(oom);
        self.output.symbol("wf_resource_abort");
        writeln!(
            self.output,
            "  call void @wf_resource_abort()\n  unreachable"
        )?;
        self.output.open_block(init);
        let fresh_block = format!("%{fresh}");
        let fresh_capacity_address =
            self.aggregate_field_pointer(block_type, &fresh_block, capacity_field as usize)?;
        writeln!(
            self.output,
            "  store i64 {count}, ptr {fresh_capacity_address}{capacity_alias}\n  store ptr %{fresh}, ptr {cell_address}{owner_alias}\n  br label %{ready}",
            capacity_alias = storage_alias::runtime_word(block_type, capacity_field),
            owner_alias = storage_alias::Role::BoxOwner.attachment(),
        )?;
        self.output.open_block(ready);
        self.emit_constant(result, ty, IrConstant::Unit)
    }

    /// [OP-14] the cell of a boxed window proved empty.
    pub(super) fn emit_cell_free(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        value: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Unit || self.value_type(value) != Some(IrType::Nominal(nominal)) {
            return Err(BackendFailure::InvalidIr);
        }
        let IrNominalKind::Box { referent, .. } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let referent = *referent;
        if matches!(
            referent,
            IrType::Window {
                shape: IrWindowShape::Paged,
                ..
            }
        ) {
            let helper = cleanup::run_drop_helper(self.program, self.cleanup, referent)?
                .ok_or(BackendFailure::InvalidIr)?;
            self.output.symbol(&helper);
            writeln!(
                self.output,
                "  call void @{helper}(ptr {})",
                self.value_name(value)
            )
            .map_err(|_| BackendFailure::TextEmission)?;
        }
        let pointer = self.value_name(value);
        let bytes = cleanup::allocation_bytes(
            self.program,
            &mut self.output,
            &mut self.temporary,
            referent,
            &pointer,
        )?;
        {
            self.output.symbol("wf__heap_give");
            writeln!(
                self.output,
                "  call void @wf__heap_give(ptr {}, i64 {bytes})",
                self.value_name(value)
            )
        }
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, ty, IrConstant::Unit)
    }
}
