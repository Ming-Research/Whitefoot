//! One source-spelling walk for checker and proof diagnostic places.

use super::model::{CheckedMeasure, CheckedType, IntegerType};
use super::places::{CapturedValue, PlaceStep, WindowPart};
use crate::diagnostic_repairs::described;

#[derive(Clone)]
pub(super) enum PlaceProjection {
    Place(PlaceStep),
    Selected(PlaceSelector),
    FormalSubscript(u32),
    FormalPage(u32),
    /// A subscript the caller spelled from its checked offset expression,
    /// such as one inside a storage root, where the offset is no captured
    /// value; it selects an element of the given type.
    Subscript {
        offset: String,
        element: CheckedType,
    },
}

/// One step of a place, each value it selects by already spelled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PlaceSelector {
    /// Unknown steps, with what the place they end at is and whether it is a
    /// run, where that is known.
    Descendant(Option<(CheckedType, bool)>),
    Field(u32),
    Payload { variant: u32, field: u32 },
    Deref,
    Index(String),
    Entries(String),
    Page(String),
    Range(String, String),
    /// Every element of a `Segments`.
    All,
    Part(WindowPart),
    Measure(CheckedMeasure),
}

impl PlaceSelector {
    fn of<N: PlaceNames>(names: &N, step: PlaceStep) -> Result<Self, N::Error> {
        Ok(match step {
            PlaceStep::Descendant(target) => Self::Descendant(Some((target.ty, target.range))),
            PlaceStep::Field(field) => Self::Field(field),
            PlaceStep::Payload { variant, field } => Self::Payload { variant, field },
            PlaceStep::Deref => Self::Deref,
            PlaceStep::Index(offset) => Self::Index(names.offset(offset)?),
            PlaceStep::Entries(set) => Self::Entries(names.offset(set)?),
            PlaceStep::Page(offset) => Self::Page(names.offset(offset)?),
            PlaceStep::Range(span) => {
                Self::Range(names.offset(span.start)?, names.offset(span.end)?)
            }
            PlaceStep::Part(part) => Self::Part(part),
            PlaceStep::Measure(measure) => Self::Measure(measure),
        })
    }
}

/// The names and selected types retained by the stage rendering a place.
/// Lookup failure remains the checker's error or the proof renderer's
/// description of the name it could not find.
pub(super) trait PlaceNames {
    type Error;

    fn field(
        &self,
        ty: Option<CheckedType>,
        field: u32,
    ) -> Result<Option<(String, CheckedType)>, Self::Error>;
    fn payload(
        &self,
        ty: Option<CheckedType>,
        variant: u32,
        field: u32,
    ) -> Result<Option<(String, String, CheckedType)>, Self::Error>;
    fn deref(
        &self,
        ty: Option<CheckedType>,
    ) -> Result<(bool, Option<CheckedType>), Self::Error>;
    fn element(
        &self,
        ty: Option<CheckedType>,
        range: bool,
    ) -> Result<Option<CheckedType>, Self::Error>;
    fn table_entry(
        &self,
        ty: Option<CheckedType>,
    ) -> Result<Option<CheckedType>, Self::Error>;
    fn offset(&self, value: CapturedValue) -> Result<String, Self::Error>;
}

/// Root spelling is supplied by the caller: body bindings, entry images and
/// counted binders keep their distinct source roles while sharing selectors.
/// The type describes storage after the root reference boundary. Callers
/// spell and consume that boundary before passing the remaining projections.
pub(super) fn render_place_projections<N: PlaceNames>(
    names: &N,
    mut rendered: String,
    mut ty: Option<CheckedType>,
    mut range: bool,
    index_prefix: usize,
    projections: impl IntoIterator<Item = PlaceProjection>,
) -> Result<String, N::Error> {
    let path = projections.into_iter().collect::<Vec<_>>();
    for (position, projection) in path.iter().enumerate() {
        let step = match projection {
            // An atomic binder names its own entry, or over a key set its
            // entries, already.
            PlaceProjection::Place(PlaceStep::Index(_) | PlaceStep::Entries(_))
                if position < index_prefix =>
            {
                continue;
            }
            PlaceProjection::Place(step) => PlaceSelector::of(names, *step)?,
            PlaceProjection::Selected(step) => step.clone(),
            PlaceProjection::FormalSubscript(ordinal) => {
                rendered.push_str(&format!("[{}]", described(&format!("parameter #{ordinal}"))));
                ty = names.element(ty, range)?;
                range = false;
                continue;
            }
            PlaceProjection::FormalPage(ordinal) => {
                rendered.push_str(&format!(
                    ".pages[{}]",
                    described(&format!("parameter #{ordinal}"))
                ));
                ty = names.element(ty, range)?;
                range = true;
                continue;
            }
            PlaceProjection::Subscript { offset, element } => {
                rendered.push_str(&format!("[{offset}]"));
                ty = Some(*element);
                range = false;
                continue;
            }
        };
        match step {
            PlaceSelector::Descendant(target) => {
                rendered.push_str(".**");
                ty = target.map(|(ty, _)| ty);
                range = target.is_some_and(|(_, range)| range);
            }
            PlaceSelector::Field(field) => match names.field(ty, field)? {
                Some((name, selected)) => {
                    rendered.push('.');
                    rendered.push_str(&name);
                    ty = Some(selected);
                }
                None => {
                    rendered.push('.');
                    rendered.push_str(&described("a field with no source spelling"));
                    ty = None;
                }
            },
            PlaceSelector::Payload { variant, field } => match names.payload(ty, variant, field)? {
                Some((variant, field, selected)) => {
                    rendered.push_str(&format!(".{variant}.{field}"));
                    ty = Some(selected);
                }
                None => {
                    rendered.push('.');
                    rendered.push_str(&described("a variant with no source spelling"));
                    rendered.push('.');
                    rendered.push_str(&described("a field with no source spelling"));
                    ty = None;
                }
            },
            PlaceSelector::Deref => {
                let (boxed, selected) = names.deref(ty)?;
                rendered.push_str(if boxed { ".inner" } else { "^" });
                ty = selected;
            }
            PlaceSelector::Page(offset) => {
                rendered.push_str(&format!(".pages[{offset}]"));
                ty = names.element(ty, range)?;
                range = true;
            }
            PlaceSelector::Index(offset) => {
                rendered.push_str(&format!("[{offset}]"));
                let segment = !range && matches!(ty, Some(CheckedType::Segments { .. }));
                match names.table_entry(ty)? {
                    Some(entry) if !range => ty = Some(entry),
                    _ => {
                        ty = names.element(ty, range)?;
                        range = segment;
                    }
                }
            }
            PlaceSelector::Entries(set) => {
                rendered.push_str(&format!("[{set}]"));
                ty = names.table_entry(ty)?;
                range = true;
            }
            PlaceSelector::All => {
                rendered.push_str(".all");
                ty = names.element(ty, range)?;
                range = true;
            }
            // The run of every element, as the checker's own step names it.
            PlaceSelector::Range(..)
                if !range && matches!(ty, Some(CheckedType::Segments { .. })) =>
            {
                rendered.push_str(".all");
                ty = names.element(ty, range)?;
                range = true;
            }
            PlaceSelector::Range(start, end) => {
                rendered.push_str(&format!("[{start}..{end}]"));
                ty = names.element(ty, range)?;
                range = true;
            }
            PlaceSelector::Part(part) => {
                rendered.push('.');
                rendered.push_str(part.spelling());
                ty = names.element(ty, range)?;
                range = matches!(part, WindowPart::Filled | WindowPart::Free);
            }
            PlaceSelector::Measure(measure) => {
                rendered.push('.');
                rendered.push_str(measure.spelling());
                ty = Some(CheckedType::Integer(IntegerType::U64));
            }
        }
    }
    Ok(rendered)
}
