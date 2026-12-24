//! The active checker's view of its types for the type property table of
//! `kernel::property` [TYPE-12], and the recording a compiler test reads.
//!
//! While a test records, the active checker answers each type property it
//! decides as it always does, and the property block answers the same
//! question from the table; both are recorded. Otherwise only the relation
//! formation reads the view, for OP-16 where it runs under the draft's rules
//! (`relation_shadow`), and nothing here changes a verdict of the active
//! rules. It is deleted with the active checker when the new checker becomes
//! active.

use std::collections::BTreeSet;

use super::super::kernel::property::recording::{self, Change, Deviation, Question, Record};
use super::super::kernel::property::{
    Capacity, Declared, Kind, Modifiers, Place, PreludeStruct, Resolver, Table, Types,
};
use super::super::model::{
    CheckedNominalKind, CheckedShared, CheckedType, FloatType, NominalId,
    WindowShape,
};
use super::linearity::LinearityClass;
use super::types::Placement;
use super::{CheckContext, TypeContext};

/// The active checker's types, read as the property block reads a type.
pub(super) struct PropertyView<'a, 'unit>(pub(super) &'a TypeContext<'unit>);

impl Types for PropertyView<'_, '_> {
    type Ty = CheckedType;

    fn kind(&self, ty: CheckedType) -> Option<Kind<CheckedType>> {
        let types = self.0;
        let element = |element: super::super::model::CheckedElement| types.element_type(element).ok();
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
            CheckedType::KeySet => prelude(PreludeStruct::KeySet, Vec::new(), Capacity::Runtime, None),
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
    /// Whether every part `ty` reaches is a type the view describes: no type
    /// parameter, no symbolic constant and no incomplete nominal.
    fn property_concrete(&self, ty: CheckedType) -> bool {
        #[cfg(test)]
        tests::note_concreteness_check();
        let view = PropertyView(self);
        let table: &Table = &super::super::kernel::property::TABLE;
        let resolver = Resolver {
            table,
            types: &view,
        };
        resolver.all_reached(ty).is_some()
    }

    /// Whether `ty` is an equality type [OP-16], as the draft's table gives
    /// it; `None` where the table cannot read a part the answer needs: a type
    /// parameter, a symbolic constant or a nominal not yet complete.
    pub(super) fn draft_equality_type(&self, ty: CheckedType) -> Option<bool> {
        let view = PropertyView(self);
        Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        }
        .equality(ty)
    }

    /// Whether a shared object's state of type `ty` changes at most once
    /// [SHARE-2], as the draft's table gives it. A type the table cannot read,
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

    /// Records one property the active checker decided, `old`, beside what
    /// `new` reads from the table and from each table of
    /// [`recording::EXPECTED`].
    pub(super) fn record_property(
        &self,
        question: Question,
        ty: CheckedType,
        site: Option<String>,
        old: bool,
        new: impl Fn(&Resolver<'_, PropertyView<'_, '_>>) -> Option<bool>,
    ) {
        self.record_property_at(question, ty, site, None, old, new);
    }

    /// [`Self::record_property`] for a property decided at a site, with the
    /// part the active checker refused there.
    fn record_property_at(
        &self,
        question: Question,
        ty: CheckedType,
        site: Option<String>,
        refused: Option<(String, Place)>,
        old: bool,
        new: impl Fn(&Resolver<'_, PropertyView<'_, '_>>) -> Option<bool>,
    ) {
        if recording::active() && self.property_concrete(ty) {
            self.record_concrete_property(question, ty, site, refused, old, new);
        }
    }

    /// Records a property after the caller has checked the type's completeness.
    fn record_concrete_property(
        &self,
        question: Question,
        ty: CheckedType,
        site: Option<String>,
        refused: Option<(String, Place)>,
        old: bool,
        new: impl Fn(&Resolver<'_, PropertyView<'_, '_>>) -> Option<bool>,
    ) {
        let view = PropertyView(self);
        let answer = |table: &Table| new(&Resolver { table, types: &view });
        let base_table = &super::super::kernel::property::TABLE;
        let original = answer(base_table);
        let under = recording::EXPECTED
            .iter()
            .zip(recording::expected_tables())
            .map(|(expected, table)| match expected.change {
                Change::Active(deviation) => {
                    self.deviation_answer(deviation, question, ty, original, base_table)
                }
                Change::Table(_) => answer(table),
                Change::Site { .. } => original,
            })
            .collect();
        recording::record(Record {
            question,
            ty: self
                .checked_type_name(ty)
                .unwrap_or_else(|_| format!("{ty:?}")),
            site,
            refused,
            old,
            new: original,
            under,
        });
    }

    /// The answer the active checker gives under `deviation`, from the
    /// table's answer `answer` to `question` about `ty`.
    fn deviation_answer(
        &self,
        deviation: Deviation,
        question: Question,
        ty: CheckedType,
        answer: Option<bool>,
        table: &Table,
    ) -> Option<bool> {
        match deviation {
            // No copy, where the table gives the runtime-capacity Array its
            // element's Copy answer [OWN-1].
            Deviation::RuntimeArrayCopy => {
                let CheckedType::Buffer { element } = ty else {
                    return answer;
                };
                let element = self.element_type(element).ok()?;
                let view = PropertyView(self);
                let resolver = Resolver {
                    table,
                    types: &view,
                };
                if question == Question::Copy
                    && answer.is_some()
                    && answer == resolver.copy(element)
                {
                    Some(false)
                } else {
                    answer
                }
            }
        }
    }

    /// The types this check formed: every complete nominal instance, every
    /// element type, the types their fields, payloads, contents and states
    /// name, and the type of each parameter and result of each signature,
    /// a reference's referent included.
    fn formed_types(&self) -> BTreeSet<CheckedType> {
        let mut formed = BTreeSet::new();
        for (index, nominal) in self.nominals.iter().enumerate() {
            if self.nominal_states.get(index) != Some(&2) {
                continue;
            }
            formed.insert(CheckedType::Nominal(nominal.id));
            match &nominal.kind {
                CheckedNominalKind::Struct { fields } => {
                    formed.extend(fields.iter().map(|field| field.ty));
                }
                CheckedNominalKind::Enum { variants } => formed.extend(
                    variants
                        .iter()
                        .flat_map(|variant| variant.fields.iter().map(|field| field.ty)),
                ),
                CheckedNominalKind::Box { content, .. } => {
                    formed.insert(content.read());
                }
                CheckedNominalKind::Shared { state, shape } => {
                    formed.insert(*state);
                    if let CheckedShared::Map { entry } = shape {
                        formed.insert(*entry);
                    }
                }
                CheckedNominalKind::Opaque => {}
            }
        }
        formed.extend(self.elements.iter().copied());
        for signature in &self.signatures {
            formed.extend(signature.parameters.iter().map(|parameter| parameter.ty));
            formed.insert(signature.result);
        }
        formed
    }

    /// Whether a value of each nominal type is or holds a handle of a shared
    /// object, by nominal id, as the table answers it [PAR-1]; a type it
    /// cannot answer holds one.
    #[cfg(test)]
    pub(super) fn nominals_holding_handles(&self) -> Vec<bool> {
        let view = PropertyView(self);
        let resolver = Resolver {
            table: &super::super::kernel::property::TABLE,
            types: &view,
        };
        self.nominals
            .iter()
            .map(|nominal| resolver.first_shared_handle(CheckedType::Nominal(nominal.id)) != Some(None))
            .collect()
    }

    /// Records, for every concrete type this check formed, the properties
    /// the active checker answers of a whole type: copy, drop, release,
    /// value equality, const items and own heap storage. Runs where a check
    /// attempt ends, on a stop as on success.
    pub(super) fn record_property_types(&self) {
        if !recording::active() {
            return;
        }
        let context = CheckContext::default();
        for ty in self.formed_types() {
            if !self.property_concrete(ty) {
                continue;
            }
            if let Some(old) = super::super::model::type_has_copy_capability(
                ty,
                &self.nominals,
                &self.elements,
                &|_| None,
            ) {
                self.record_concrete_property(Question::Copy, ty, None, None, old, |r| r.copy(ty));
            }
            if let Ok(class) = self.linearity_class(&context, ty) {
                self.record_concrete_property(
                    Question::Drop,
                    ty,
                    None,
                    None,
                    class != LinearityClass::Linear,
                    |r| r.droppable(ty),
                );
            }
            if let Ok(old) = self.has_nonempty_release(&context, ty) {
                self.record_concrete_property(Question::ReleaseDoesWork, ty, None, None, old, |r| {
                    r.release_does_work(ty)
                });
            }
            if let Ok(part) = self.first_non_equality_part(&context, ty) {
                self.record_concrete_property(Question::Equality, ty, None, None, part.is_none(), |r| {
                    r.equality(ty)
                });
            }
            if let Ok(old) = self.const_eligible_type(ty) {
                self.record_concrete_property(Question::ConstItem, ty, None, None, old, |r| r.const_item(ty));
            }
            if let Ok(part) = self.first_shared_handle_part(ty) {
                self.record_concrete_property(Question::SharedHandle, ty, None, None, part.is_some(), |r| {
                    r.first_shared_handle(ty).map(|part| part.is_some())
                });
            }
            if let Some(shape) = self.container_shape(ty) {
                self.record_concrete_property(
                    Question::HeapStorage,
                    ty,
                    None,
                    None,
                    super::types::names_heap_storage(shape.0, shape.1),
                    |r| r.heap_storage(ty),
                );
            }
        }
    }

    /// The written container shape of a type and its number of type and
    /// const arguments, as the type was spelled [STOR-8]; `None` for a type
    /// no container spelling forms.
    fn container_shape(&self, ty: CheckedType) -> Option<(crate::ContainerShape, usize)> {
        use crate::ContainerShape;
        Some(match ty {
            CheckedType::Array { .. } => (ContainerShape::Array, 2),
            CheckedType::Buffer { .. } => (ContainerShape::Array, 1),
            CheckedType::Window {
                shape, capacity, ..
            } => (
                match shape {
                    WindowShape::Slots => ContainerShape::Slots,
                    WindowShape::Ring => ContainerShape::Ring,
                    WindowShape::Paged => ContainerShape::Paged,
                },
                if capacity.is_some() { 2 } else { 1 },
            ),
            CheckedType::Segments { .. } => (ContainerShape::Segments, 1),
            CheckedType::KeySet => (ContainerShape::KeySet, 0),
            CheckedType::Entries { .. } => (ContainerShape::Entries, 1),
            CheckedType::Nominal(id) => match self.nominal(id).ok()?.kind {
                CheckedNominalKind::Box { content, .. } if !content.is_frozen() => {
                    (ContainerShape::Box, 1)
                }
                _ => return None,
            },
            _ => return None,
        })
    }

    /// Records a TYPE-9 placement judgment at `node`: `refused` is the part
    /// the active checker refused and the place it refused it at.
    pub(super) fn record_placement(
        &self,
        node: crate::syntax::NodeId,
        ty: CheckedType,
        position: Placement,
        refused: Option<(CheckedType, Placement)>,
    ) {
        if !recording::active() {
            return;
        }
        let place = |position: Placement| match position {
            Placement::Value => Place::Value,
            Placement::Reference => Place::Reference,
            Placement::BoxContent => Place::CellContent,
            Placement::SharedState => Place::SharedState,
            Placement::Exchange => Place::Exchange,
        };
        let site = self
            .declarations
            .tree
            .path(node)
            .map(|path| format!("{path:?} {position:?}"))
            .ok();
        let refused = refused.map(|(part, position)| {
            (
                self.checked_type_name(part)
                    .unwrap_or_else(|_| format!("{part:?}")),
                place(position),
            )
        });
        let at = place(position);
        let admitted = refused.is_none();
        self.record_property_at(Question::Placement, ty, site, refused, admitted, |r| {
            r.refused_placement(ty, at).map(|refused| refused.is_none())
        });
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};

    use super::*;
    use crate::semantic::check::{DeclarationInventory, TreeView};
    use crate::semantic::kernel::property::TABLE;

    thread_local! {
        static CONCRETENESS_CHECKS: Cell<Option<usize>> = const { Cell::new(None) };
    }

    pub(super) fn note_concreteness_check() {
        CONCRETENESS_CHECKS.with(|checks| {
            if let Some(count) = checks.get() {
                checks.set(Some(count + 1));
            }
        });
    }

    fn with_types(mut test: impl FnMut(TypeContext<'_>)) {
        crate::resolution::with_each_declaration_role(|resolved| {
            let declarations = DeclarationInventory {
                resolved,
                ledger_line_starts: Default::default(),
                target_ledger_sources: Default::default(),
                no_heap: false,
                tree: TreeView::new(resolved.syntax()).unwrap(),
            };
            test(TypeContext::new(&declarations, crate::VerdictScope::BUNDLE));
        });
    }

    #[test]
    fn property_record_queries_the_original_and_each_changed_table_once() {
        with_types(|mut types| {
            let element = types.intern_element(CheckedType::Bool).ok().unwrap();
            let ty = CheckedType::Buffer { element };
            let base = &*TABLE;
            let changed: Vec<_> = recording::EXPECTED
                .iter()
                .zip(recording::expected_tables())
                .filter_map(|(expected, table)| {
                    matches!(expected.change, Change::Table(_)).then_some(table)
                })
                .map(std::ptr::from_ref)
                .collect();
            let expected_calls: Vec<_> = std::iter::once(std::ptr::from_ref(base))
                .chain(changed.iter().copied())
                .collect();

            for answer in [Some(true), None] {
                let calls = RefCell::new(Vec::new());
                let recording = recording::Recording::start();
                types.record_property(Question::Copy, ty, None, false, |resolver| {
                    let table = std::ptr::from_ref(resolver.table);
                    calls.borrow_mut().push(table);
                    if changed.contains(&table) { Some(false) } else { answer }
                });
                let records = recording.finish();
                let [record] = records.as_slice() else { panic!("one property record: {records:?}") };
                assert_eq!(record.question, Question::Copy);
                assert!(!record.old);
                assert_eq!(record.new, answer);
                let under: Vec<_> = recording::EXPECTED
                    .iter()
                    .map(|expected| match expected.change {
                        Change::Table(_) => Some(false),
                        Change::Site { .. } => answer,
                        Change::Active(Deviation::RuntimeArrayCopy) => answer.map(|_| false),
                    })
                    .collect();
                assert_eq!(record.under, under);
                let calls = calls.into_inner();
                assert_eq!(calls.len(), expected_calls.len(), "one query per distinct table");
                assert_eq!(calls, expected_calls, "query the original, then changed entries in order");
            }
        });
    }

    #[test]
    fn formed_properties_check_concreteness_once_and_placement_checks_its_own_input() {
        with_types(|mut types| {
            let complete = CheckedType::Bool;
            let incomplete = CheckedType::Generic(crate::DeclarationId::from_index(0).unwrap());
            types.intern_element(complete).ok().unwrap();
            types.intern_element(incomplete).ok().unwrap();
            let formed = types.formed_types();
            assert_eq!(formed, BTreeSet::from([complete, incomplete]));

            CONCRETENESS_CHECKS.set(Some(0));
            let recording = recording::Recording::start();
            types.record_property_types();
            let questions: Vec<_> = recording.finish().into_iter().map(|record| {
                assert_eq!(record.ty, "Bool");
                record.question
            }).collect();
            let whole_checks = CONCRETENESS_CHECKS.replace(Some(0)).unwrap();
            assert_eq!(questions, [
                Question::Copy, Question::Drop, Question::ReleaseDoesWork,
                Question::Equality, Question::ConstItem, Question::SharedHandle,
            ]);

            let recording = recording::Recording::start();
            let node = crate::syntax::NodeId::from_index(0).unwrap();
            types.record_placement(node, complete, Placement::Value, None);
            types.record_placement(node, incomplete, Placement::Value, None);
            let placement_checks = CONCRETENESS_CHECKS.replace(None).unwrap();
            let records = recording.finish();
            let [record] = records.as_slice() else { panic!("one placement record: {records:?}") };
            assert_eq!(record.question, Question::Placement);
            assert_eq!(record.ty, "Bool");
            assert_eq!(record.new, Some(true));
            assert_eq!(placement_checks, 2, "placement checks both of its own inputs");
            assert_eq!(whole_checks, formed.len(), "one walk per type formed in this round");
        });
    }
}
