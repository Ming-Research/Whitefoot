//! Places: forming the address of a place, or reading through it, and the
//! measures of the runs a place names.

use std::borrow::Cow;
use std::collections::HashMap;

use super::sources::{Deferred, Output};
use super::{MemoryBase, Representation, RewriteFailure, State, U64};
use crate::lowering::builder::lower_measure;
use crate::lowering::rewrite::storage::Storage;
use crate::semantic::{CheckedPlaceRoot, MeasureCell, MeasuredKind};
use crate::{
    IrAddressed, IrConstant, IrInstruction, IrNominalKind, IrOperation, IrPlace, IrPlaceStep,
    IrRootId, IrRootKey, IrStep, IrType, IrValueId, IrWindowShape,
};

/// The range a place reaches through, the steps below it, and the offsets
/// taken off the output to be put where each is projected, when forming the
/// range took them.
type RangeThrough<'p> = (IrValueId, &'p [IrStep], Option<Deferred>);

impl Representation<'_, '_> {
    /// Whether `place` starts at a root held as a value, not through a
    /// reference.
    pub(super) fn held_as_value(&self, place: &IrPlace) -> Result<bool, RewriteFailure> {
        Ok(place.steps.first() != Some(&IrStep::Referent)
            && self.storage(place.base)? == Storage::Value)
    }

    /// [MSR-1] a read of `measure` of the run `run` names: the constant the
    /// measure table fixes for its shape, with no read of the run, or the
    /// word read from the run's value or address.
    pub(super) fn read_measure(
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
    pub(super) fn fixed_measure(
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
    pub(super) fn runtime_measure(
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
    pub(super) fn value_path(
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
    pub(super) fn range_base<'p>(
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
    pub(super) fn range_through<'p>(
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
    pub(super) fn segment_element_measured(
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
    pub(super) fn formed_below<'p>(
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
    pub(super) fn place_base<'p>(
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
    pub(super) fn memory_base(&self, root: IrRootId) -> Result<MemoryBase, RewriteFailure> {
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
    pub(super) fn projection(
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
    pub(super) fn place_referent(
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
    pub(super) fn take_offsets(&self, out: &mut Output, place: &IrPlace) -> Deferred {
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
    pub(super) fn put_offset(out: &mut Output, deferred: &mut Deferred, value: IrValueId) {
        if let Some((_, group)) = deferred
            .iter_mut()
            .find(|(evaluated, _)| *evaluated == value)
        {
            out.append(group);
        }
    }

    /// Whether every taken instruction was put back.
    pub(super) fn all_put(deferred: &Deferred) -> bool {
        deferred.iter().all(|(_, group)| group.is_empty())
    }

    /// Projects `steps` from `address`, which holds `referent`, one step at a
    /// time, each subscript's offset put back where it is projected, to read.
    pub(super) fn project_steps(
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
    pub(super) fn project_access(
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
    pub(super) fn place_address(
        &mut self,
        out: &mut Output,
        place: &IrPlace,
        state: &State,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        self.place_access(out, place, state, false)
    }

    /// The address [`Self::place_address`] gives, for an access that writes
    /// when `write`.
    pub(super) fn place_access(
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
    pub(super) fn range_address(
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
    pub(super) fn range_element(&self, slice: IrValueId) -> Result<IrAddressed, RewriteFailure> {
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
}
