//! What a path names below a value of a checked type: the type of each
//! place the table holds a value at [validator rule 2], and how a relation's
//! read of a `Box`'s `inner` selects the content the table keys it by.

use super::super::relation::Parts;
use super::values::{Step, ValueId};
use super::{StateFailure, truth_tag};
use crate::release::{ReleaseQuery, ReleaseShape, has_release};
use crate::semantic::model::{
    CheckedConst, CheckedConstant, CheckedElement, CheckedField, CheckedNominal,
    CheckedNominalKind, CheckedShared, CheckedType, DerivedConst, IntegerType, MeasureCell,
    MeasuredKind, WindowShape,
};

/// What a path names: a value of one checked type; the number of the variant
/// a value holds, of how many the value's type has; or a run of elements of
/// one type (a range, a page, a window part, one `Segments` segment, or the
/// storage a range-reference parameter names), which has no checked type of
/// its own and whose element a subscript selects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Named {
    Value(CheckedType),
    Tag(u32),
    Run(CheckedType),
}

impl Named {
    /// The checked type of the value named, where it is a value: a variant's
    /// number is read as a `u32`.
    pub(super) const fn ty(self) -> Option<CheckedType> {
        match self {
            Self::Value(ty) => Some(ty),
            Self::Tag(_) => Some(CheckedType::Integer(IntegerType::U32)),
            Self::Run(_) => None,
        }
    }
}

/// The program's declarations a state reads: the types a path's steps select
/// through, and the constants.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Types<'f> {
    pub(crate) nominals: &'f [CheckedNominal],
    pub(crate) elements: &'f [CheckedType],
    /// The const expressions over const generics, by their id.
    pub(crate) derived_consts: &'f [DerivedConst],
    /// The named constants, by their id [CONST-2].
    pub(crate) constants: &'f [CheckedConstant],
}

impl Types<'_> {
    /// The declaration of a nominal type.
    pub(super) fn nominal(&self, ty: CheckedType) -> Option<&CheckedNominalKind> {
        let CheckedType::Nominal(nominal) = ty else {
            return None;
        };
        self.nominals
            .get(nominal.0 as usize)
            .map(|nominal| &nominal.kind)
    }

    /// How many variants a value of `ty` may hold: two for `Bool`, an
    /// enum's variants; none for any other type.
    fn variants(&self, ty: CheckedType) -> Option<u32> {
        match ty {
            CheckedType::Bool => Some(2),
            _ => match self.nominal(ty)? {
                CheckedNominalKind::Enum { variants } => u32::try_from(variants.len()).ok(),
                _ => None,
            },
        }
    }

    /// The parts a value equality of two values of `ty` relates [OP-16].
    pub(crate) fn parts(&self, ty: CheckedType) -> Parts {
        let fields = |fields: &[CheckedField]| {
            (0..)
                .zip(fields)
                .map(|(ordinal, field)| (ordinal, field.ty))
                .collect::<Vec<(u32, _)>>()
        };
        match ty {
            // [REL-3] a value of a type parameter is taken as an integer.
            CheckedType::Integer(_) | CheckedType::GenericInt(_) | CheckedType::Generic(_) => {
                Parts::Integer
            }
            CheckedType::Unit => Parts::Struct(Vec::new()),
            CheckedType::Bool => Parts::Enum(
                [true, false]
                    .map(|truth| (truth_tag(truth), Vec::new()))
                    .to_vec(),
            ),
            CheckedType::Array { element, length } => {
                self.element_type(element).map_or(Parts::Opaque, |element| {
                    Parts::Array(length.value(), element)
                })
            }
            _ => match self.nominal(ty) {
                Some(CheckedNominalKind::Struct { fields: parts }) => Parts::Struct(fields(parts)),
                Some(CheckedNominalKind::Enum { variants }) => Parts::Enum(
                    variants
                        .iter()
                        .map(|variant| (variant.tag, fields(&variant.fields)))
                        .collect(),
                ),
                Some(CheckedNominalKind::Box { content, .. }) => {
                    Parts::Struct(vec![(0, content.read())])
                }
                _ => Parts::Opaque,
            },
        }
    }

    /// Whether the release of a value of `ty`, a type with no copy
    /// capability, does work [TYPE-12, STOR-3]: a type parameter's may, since
    /// an instance's does.
    pub(crate) fn release_does_work(&self, ty: CheckedType) -> Result<bool, StateFailure> {
        let undeclared =
            || StateFailure(format!("a release of a type with no declaration: {ty:?}"));
        has_release(ty, ReleaseQuery::Scope, |current| {
            Ok(match current {
                CheckedType::KeySet => ReleaseShape::KeySet,
                CheckedType::Nominal(_) => match self.nominal(current).ok_or_else(undeclared)? {
                    CheckedNominalKind::Box { .. } => ReleaseShape::Box,
                    CheckedNominalKind::Shared { .. } => ReleaseShape::Shared,
                    CheckedNominalKind::Struct { fields } => {
                        ReleaseShape::Owned(fields.iter().map(|field| field.ty).collect())
                    }
                    CheckedNominalKind::Enum { variants } => ReleaseShape::Owned(
                        variants
                            .iter()
                            .flat_map(|variant| variant.fields.iter().map(|field| field.ty))
                            .collect(),
                    ),
                    CheckedNominalKind::Opaque => ReleaseShape::Empty,
                },
                CheckedType::Window {
                    shape: WindowShape::Paged,
                    ..
                } => ReleaseShape::Paged,
                CheckedType::Array {
                    element: held,
                    length,
                } => ReleaseShape::Repeated {
                    element: self.element(held)?,
                    statically_empty: length.value() == Some(0),
                    runtime_backing: false,
                },
                CheckedType::Window {
                    element: held,
                    capacity,
                    ..
                } => ReleaseShape::Repeated {
                    element: self.element(held)?,
                    statically_empty: capacity.and_then(CheckedConst::value) == Some(0),
                    runtime_backing: capacity.is_none(),
                },
                CheckedType::Buffer { element: held } | CheckedType::Segments { element: held } => {
                    ReleaseShape::Repeated {
                        element: self.element(held)?,
                        statically_empty: false,
                        runtime_backing: true,
                    }
                }
                CheckedType::Entries { element: held } => {
                    ReleaseShape::Borrowed(self.element(held)?)
                }
                CheckedType::Generic(_) => ReleaseShape::Unknown { may_release: true },
                CheckedType::Unit
                | CheckedType::Bool
                | CheckedType::Integer(_)
                | CheckedType::Float(_)
                | CheckedType::GenericInt(_)
                | CheckedType::GenericFloat(_) => ReleaseShape::Empty,
            })
        })
    }

    /// Whether `ty` is a `Box` [TYPE-9], whose content a path reaches by
    /// [`Step::Deref`].
    pub(super) fn is_box(&self, ty: CheckedType) -> bool {
        matches!(self.nominal(ty), Some(CheckedNominalKind::Box { .. }))
    }

    /// Whether `at` is a shared map, whose subscript is a [`Step::Key`] or
    /// a [`Step::Entries`].
    pub(super) fn is_map(&self, at: Named) -> bool {
        matches!(
            at,
            Named::Value(ty) if matches!(
                self.nominal(ty),
                Some(CheckedNominalKind::Shared {
                    shape: CheckedShared::Map { .. },
                    ..
                })
            )
        )
    }

    /// The step the subscript of value `subscript` takes of a shared map,
    /// where `named` is what the subscript is: a key set selects a run of
    /// entries [SHARE-2] and a key one entry [SHARE-1].
    pub(super) fn map_step(subscript: ValueId, named: Option<Named>) -> Step {
        if named == Some(Named::Value(CheckedType::KeySet)) {
            Step::Entries(subscript)
        } else {
            Step::Key(subscript)
        }
    }

    /// Whether one reference may name both: places of one type, or a run of
    /// elements and an `Entries` parameter's storage of the same elements,
    /// which is such a run [PRE-1]. A step names the same below either.
    pub(super) fn one_referent(&self, left: Named, right: Named) -> bool {
        let run = |named: Named| match named {
            Named::Run(element) => Some(element),
            Named::Value(CheckedType::Entries { element }) => self.element_type(element),
            Named::Value(_) | Named::Tag(_) => None,
        };
        left == right || run(left).is_some_and(|element| run(right) == Some(element))
    }

    /// What `step` names below `at`, where `named` gives what the place a
    /// [`Step::Tail`] ends at is read at. A step `at` has no such part for is
    /// a defect of the table or of the analysis phase.
    pub(super) fn step(
        &self,
        at: Named,
        step: &Step,
        named: impl Fn(ValueId) -> Option<Named>,
    ) -> Result<Named, StateFailure> {
        let none = || StateFailure(format!("the step {step:?} names nothing below {at:?}"));
        Ok(match (at, *step) {
            // [REF-1] the unknown steps end at the reference's referent.
            (_, Step::Tail(identity)) => named(identity).ok_or_else(none)?,
            (Named::Value(ty), Step::Field(field)) => match self.nominal(ty) {
                Some(CheckedNominalKind::Struct { fields }) => {
                    Named::Value(fields.get(field as usize).ok_or_else(none)?.ty)
                }
                _ => return Err(none()),
            },
            (Named::Value(ty), Step::Payload { variant, field }) => match self.nominal(ty) {
                Some(CheckedNominalKind::Enum { variants }) => Named::Value(
                    variants
                        .iter()
                        .find(|candidate| candidate.tag == variant)
                        .and_then(|variant| variant.fields.get(field as usize))
                        .ok_or_else(none)?
                        .ty,
                ),
                _ => return Err(none()),
            },
            (Named::Value(ty), Step::Deref) => match self.nominal(ty) {
                Some(CheckedNominalKind::Box { content, .. }) => Named::Value(content.read()),
                _ => return Err(none()),
            },
            // [REF-4] a subscript of a `Segments` selects one segment, and
            // `all` every element: a run of its elements.
            (
                Named::Value(CheckedType::Segments { element }),
                Step::Index(_) | Step::Page(_) | Step::All,
            ) => Named::Run(self.element(element)?),
            (
                Named::Value(CheckedType::Segments { .. }),
                Step::Range { .. } | Step::Part { .. },
            ) => {
                return Err(none());
            }
            (Named::Value(ty), Step::Index(_)) => {
                Named::Value(self.element(ty.storage_element().ok_or_else(none)?)?)
            }
            // [TYPE-12] a key selects one entry of a keyed table,
            // and a key set the run of entries of its keys.
            (Named::Value(ty), Step::Key(_) | Step::Entries(_)) => match self.nominal(ty) {
                Some(CheckedNominalKind::Shared {
                    shape: CheckedShared::Map { entry },
                    ..
                }) => match step {
                    Step::Entries(_) => Named::Run(*entry),
                    _ => Named::Value(*entry),
                },
                _ => return Err(none()),
            },
            (Named::Run(element), Step::Index(_)) => Named::Value(element),
            (Named::Value(ty), Step::Page(_) | Step::Range { .. } | Step::Part { .. }) => {
                Named::Run(self.element(ty.storage_element().ok_or_else(none)?)?)
            }
            (Named::Run(element), Step::Page(_) | Step::Range { .. } | Step::Part { .. }) => {
                Named::Run(element)
            }
            (Named::Value(ty), Step::Measure(measure)) => {
                let measured = ty.measured().ok_or_else(none)?;
                if measure.cell(measured) == MeasureCell::Absent {
                    return Err(none());
                }
                Named::Value(CheckedType::Integer(IntegerType::U64))
            }
            // [MSR-1] a run has the measures of a range.
            (Named::Run(_), Step::Measure(measure)) => {
                if measure.cell(MeasuredKind::Range) == MeasureCell::Absent {
                    return Err(none());
                }
                Named::Value(CheckedType::Integer(IntegerType::U64))
            }
            // [REL-1] a variant's number, read as an integer.
            (Named::Value(ty), Step::Tag) => Named::Tag(self.variants(ty).ok_or_else(none)?),
            (Named::Value(_), Step::All)
            | (Named::Tag(_), _)
            | (
                Named::Run(_),
                Step::Field(_)
                | Step::Payload { .. }
                | Step::Deref
                | Step::All
                | Step::Key(_)
                | Step::Entries(_)
                | Step::Tag,
            ) => {
                return Err(none());
            }
        })
    }

    /// What `path` names below `at`.
    pub(super) fn walk(
        &self,
        at: Named,
        path: &[Step],
        named: impl Fn(ValueId) -> Option<Named>,
    ) -> Result<Named, StateFailure> {
        path.iter()
            .try_fold(at, |at, step| self.step(at, step, &named))
    }

    /// The type of the element `element` names, where the program names it.
    pub(crate) fn element_type(&self, element: CheckedElement) -> Option<CheckedType> {
        self.elements.get(element.index()).copied()
    }

    /// The element of a run that a step or a formation may select over what
    /// `at` names: a range, a page, a window part, a segment or the entries of
    /// a key set.
    pub(super) fn run_element(&self, at: Named) -> Result<Option<CheckedType>, StateFailure> {
        Ok(match at {
            Named::Run(element) => Some(element),
            Named::Tag(_) => None,
            Named::Value(ty) => match (ty.storage_element(), self.nominal(ty)) {
                (Some(element), _) => Some(self.element(element)?),
                (
                    None,
                    Some(CheckedNominalKind::Shared {
                        shape: CheckedShared::Map { entry },
                        ..
                    }),
                ) => Some(*entry),
                _ => None,
            },
        })
    }

    fn element(&self, element: CheckedElement) -> Result<CheckedType, StateFailure> {
        self.elements
            .get(element.index())
            .copied()
            .ok_or_else(|| StateFailure(format!("element {} has no type", element.index())))
    }
}
