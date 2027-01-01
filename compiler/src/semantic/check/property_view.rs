//! The checker's types as the type property table of `kernel::property`
//! reads them [TYPE-12].

use super::super::kernel::property::{
    Capacity, Declared, Kind, Modifiers, PreludeStruct, Resolver, Types,
};
use super::super::model::{
    CheckedNominalKind, CheckedShared, CheckedType, FloatType, NominalId, WindowShape,
};
use super::TypeContext;

/// The checker's types, read as the property block reads a type.
pub(super) struct PropertyView<'a, 'unit>(pub(super) &'a TypeContext<'unit>);

impl Types for PropertyView<'_, '_> {
    type Ty = CheckedType;

    fn kind(&self, ty: CheckedType) -> Option<Kind<CheckedType>> {
        let types = self.0;
        let element =
            |element: super::super::model::CheckedElement| types.element_type(element).ok();
        let prelude = |form, arguments, capacity, entry| Kind::Prelude {
            form,
            arguments,
            capacity,
            entry,
        };
        Some(match ty {
            CheckedType::Unit => Kind::Unit,
            CheckedType::Bool => Kind::Enum {
                declared: Declared::default(),
                variants: 2,
                payloads: Vec::new(),
            },
            CheckedType::Integer(integer) => Kind::Integer {
                bits: integer.width(),
                signed: integer.signed(),
            },
            CheckedType::Float(float) => Kind::Float {
                bits: match float {
                    FloatType::F32 => 32,
                    FloatType::F64 => 64,
                },
            },
            CheckedType::Generic(_) | CheckedType::GenericInt(_) | CheckedType::GenericFloat(_) => {
                return None;
            }
            CheckedType::Array { element: e, length } => prelude(
                PreludeStruct::Array,
                vec![element(e)?],
                Capacity::Constant(Some(length.value()?)),
                None,
            ),
            CheckedType::Buffer { element: e } => prelude(
                PreludeStruct::Array,
                vec![element(e)?],
                Capacity::Runtime,
                None,
            ),
            CheckedType::Window {
                shape,
                element: e,
                capacity,
            } => prelude(
                match shape {
                    WindowShape::Slots => PreludeStruct::Slots,
                    WindowShape::Ring => PreludeStruct::Ring,
                    WindowShape::Paged => PreludeStruct::Paged,
                },
                vec![element(e)?],
                match capacity {
                    Some(capacity) => Capacity::Constant(Some(capacity.value()?)),
                    None => Capacity::Runtime,
                },
                None,
            ),
            CheckedType::Segments { element: e } => prelude(
                PreludeStruct::Segments,
                vec![element(e)?],
                Capacity::Runtime,
                None,
            ),
            CheckedType::KeySet => {
                prelude(PreludeStruct::KeySet, Vec::new(), Capacity::Runtime, None)
            }
            CheckedType::Entries { element: e } => prelude(
                PreludeStruct::Entries,
                Vec::new(),
                Capacity::Runtime,
                Some(element(e)?),
            ),
            CheckedType::Nominal(id) => return self.nominal_kind(id),
        })
    }
}

impl PropertyView<'_, '_> {
    /// A complete nominal instance's kind; `None` for one not yet complete.
    fn nominal_kind(&self, id: NominalId) -> Option<Kind<CheckedType>> {
        let types = self.0;
        if types.nominal_states.get(id.0 as usize) != Some(&2) {
            return None;
        }
        let nominal = types.nominal(id).ok()?;
        let template = types
            .source_nominal_instances
            .get(id.0 as usize)
            .and_then(Option::as_ref)
            .and_then(|(template, _)| types.nominal_templates.get(*template));
        let declared = || {
            let mut declared = Declared {
                opaque: false,
                modifiers: Modifiers {
                    nocopy: nominal.nocopy,
                    nodrop: nominal.linear,
                },
                host: None,
            };
            if let Some(template) = template {
                declared.opaque = types
                    .is_opaque_struct_declaration(template.declaration)
                    .unwrap_or(false);
                if let Some((crate::PackageKey::Standard, module)) =
                    types.declarations.declaration_home(template.declaration)
                    && crate::library::is_host_module(module)
                {
                    declared.host = Some((module.join("::"), template.name.clone()));
                }
            }
            declared
        };
        let name = template.map(|template| template.name.as_str());
        Some(match &nominal.kind {
            CheckedNominalKind::Struct { fields } => Kind::Struct {
                declared: declared(),
                fields: fields.iter().map(|field| field.ty).collect(),
            },
            CheckedNominalKind::Opaque => Kind::Struct {
                declared: Declared {
                    opaque: true,
                    ..declared()
                },
                fields: Vec::new(),
            },
            CheckedNominalKind::Enum { variants } => Kind::Enum {
                declared: declared(),
                variants: variants.len(),
                payloads: variants
                    .iter()
                    .flat_map(|variant| variant.fields.iter().map(|field| field.ty))
                    .collect(),
            },
            CheckedNominalKind::Box { content, .. } => Kind::Prelude {
                form: if content.is_frozen() {
                    PreludeStruct::Frozen
                } else {
                    PreludeStruct::Box
                },
                arguments: vec![content.read()],
                capacity: Capacity::Runtime,
                entry: None,
            },
            CheckedNominalKind::Shared { state, shape } => match shape {
                CheckedShared::Map { entry } => Kind::Prelude {
                    form: PreludeStruct::ConcurrentHashMap,
                    arguments: vec![*state],
                    capacity: Capacity::Runtime,
                    entry: Some(*entry),
                },
                CheckedShared::Object => {
                    let form = if types.is_decision_cell(id).ok()? {
                        PreludeStruct::DecisionCell
                    } else if name == Some("SharedRead") {
                        PreludeStruct::SharedRead
                    } else {
                        PreludeStruct::Shared
                    };
                    Kind::Prelude {
                        arguments: if form == PreludeStruct::DecisionCell {
                            Vec::new()
                        } else {
                            vec![*state]
                        },
                        form,
                        capacity: Capacity::Runtime,
                        entry: None,
                    }
                }
            },
        })
    }
}

impl TypeContext<'_> {
    /// Whether `ty` is an equality type [OP-16], as the property table gives
    /// it; `None` where the table cannot read a part the answer needs: a type
    /// parameter, a symbolic constant or a nominal not yet complete.
    pub(super) fn equality_type(&self, ty: CheckedType) -> Option<bool> {
        let view = PropertyView(self);
        Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        }
        .equality(ty)
    }

    /// Whether a const item may have type `ty` [CONST-2], as the property table
    /// gives it; `None` where the table cannot read an owned part.
    pub(super) fn const_item(&self, ty: CheckedType) -> Option<bool> {
        let view = PropertyView(self);
        Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        }
        .const_item(ty)
    }

    /// Whether a range step forms a reference over a place of type `ty`
    /// [REF-4], as the property table gives it; `None` for a type the table
    /// cannot read, a type parameter among them.
    pub(super) fn range_kind(&self, ty: CheckedType) -> Option<bool> {
        let view = PropertyView(self);
        Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        }
        .has_range_kind(ty)
    }

    /// Whether a shared object's state of type `ty` changes at most once
    /// [SHARE-2], as the property table gives it. A type the table cannot read,
    /// a type parameter among them, may change more often.
    pub(super) fn settles_once(&self, ty: CheckedType) -> bool {
        let view = PropertyView(self);
        Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        }
        .settles_once(ty)
            == Some(true)
    }

    /// Whether a value of each nominal type is or holds a handle of a shared
    /// object, by nominal id, as the table answers it [PAR-1]; a type it
    /// cannot answer holds one.
    pub(super) fn nominals_holding_handles(&self) -> Vec<bool> {
        let view = PropertyView(self);
        let resolver = Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        };
        self.nominals
            .iter()
            .map(|nominal| {
                resolver.first_shared_handle(CheckedType::Nominal(nominal.id)) != Some(None)
            })
            .collect()
    }
}
