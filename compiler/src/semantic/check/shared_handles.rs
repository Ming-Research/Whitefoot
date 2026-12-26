//! Where a value holds a handle of a shared object, as the overlap permission
//! asks it of a written or consumed place [PAR-1].

use std::cell::RefCell;
use std::collections::HashMap;

use super::super::model::{CheckedNominalKind, CheckedShared, CheckedType};
use super::super::permission::SharedHandles;
use super::super::places::PlaceStep;
use super::TypeContext;

/// The program's types, with what each one asked about answered.
pub(super) struct HandleTypes<'types, 'unit> {
    types: &'types TypeContext<'unit>,
    known: RefCell<HashMap<CheckedType, Option<String>>>,
}

impl<'types, 'unit> HandleTypes<'types, 'unit> {
    pub(super) fn new(types: &'types TypeContext<'unit>) -> Self {
        Self {
            types,
            known: RefCell::new(HashMap::new()),
        }
    }

    fn part(&self, ty: CheckedType) -> Option<String> {
        if let Some(known) = self.known.borrow().get(&ty) {
            return known.clone();
        }
        let part = self
            .types
            .first_shared_handle_part(ty)
            .unwrap_or_else(|_| Some("a part of unknown type".to_owned()));
        self.known.borrow_mut().insert(ty, part.clone());
        part
    }

    /// What `step` selects below a value of `ty`; `None` for a step it does
    /// not know. A subscript, a range or a window part below a run of
    /// elements, which has no type of its own and is given as its element's,
    /// leaves the element's type.
    fn below(&self, ty: CheckedType, step: &PlaceStep) -> Option<CheckedType> {
        let kind = match ty {
            CheckedType::Nominal(id) => Some(&self.types.nominal(id).ok()?.kind),
            _ => None,
        };
        match step {
            PlaceStep::Field(field) => match kind? {
                CheckedNominalKind::Struct { fields } => {
                    fields.get(*field as usize).map(|field| field.ty)
                }
                _ => None,
            },
            PlaceStep::Payload { variant, field } => match kind? {
                CheckedNominalKind::Enum { variants } => variants
                    .iter()
                    .find(|candidate| candidate.tag == *variant)?
                    .fields
                    .get(*field as usize)
                    .map(|field| field.ty),
                _ => None,
            },
            PlaceStep::Deref => match kind? {
                CheckedNominalKind::Box { content, .. } => Some(content.read()),
                _ => None,
            },
            PlaceStep::Index(_)
            | PlaceStep::Entries(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_) => match (ty.storage_element(), kind) {
                (Some(element), _) => self.types.element_type(element).ok(),
                (
                    None,
                    Some(CheckedNominalKind::Shared {
                        shape: CheckedShared::Map { entry },
                        ..
                    }),
                ) => Some(*entry),
                (None, _) => Some(ty),
            },
            PlaceStep::Descendant(_) | PlaceStep::Measure(_) => None,
        }
    }
}

impl SharedHandles for HandleTypes<'_, '_> {
    fn handle_at(&self, root: CheckedType, path: &[PlaceStep]) -> Option<String> {
        let mut ty = root;
        for step in path {
            // A measure is descriptor storage, never a slot [MSR-1].
            if matches!(step, PlaceStep::Measure(_)) {
                return None;
            }
            let Some(below) = self.below(ty, step) else {
                break;
            };
            ty = below;
        }
        self.part(ty)
    }
}
