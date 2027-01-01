use crate::semantic::check::CheckContext;
use crate::semantic::check::TypeContext;
use std::collections::HashSet;

use crate::syntax::NodeId;
use crate::{
    BuiltinPreludeId, DeclarationClass, DeclarationRole, LexicalUseRole, Production,
    ResolvedTarget, SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::model::{
    CellContent, CheckedConstructor, CheckedField, CheckedNominal, CheckedNominalKind, CheckedType,
    CheckedVariant, IntegerType, NominalId,
};
use super::{CheckStop, Checker, PreludeType};

impl<'unit> Checker<'_, 'unit> {
    /// The ordered `(binder spelling, type)` rows of a `fn_decl`'s result
    /// list, or `None` when an ordinal's mode is one this compiler cannot
    /// carry in a result list yet.
    ///
    /// The mode judgment itself belongs to `build_function_signature`, which
    /// reports it at the offending `rtype`; this reader is the shared walk
    /// both the nominal pre-scan and the signature build take over the same
    /// ordinals [GRAM-2, REL-3].
    pub(super) fn result_list_fields(
        &mut self,
        check_context: &CheckContext<'_>,
        function: crate::syntax::NodeId,
        substitution: &super::generics::GenericSubstitution,
    ) -> Result<Option<Vec<(String, CheckedType)>>, CheckStop> {
        let mut rows = Vec::new();
        for binding in self
            .types
            .declarations
            .tree
            .children_with(function, crate::Production::ResultBinding)?
        {
            let [name] = self.types.declarations.tree.direct_identifiers(binding)?[..] else {
                return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
            };
            let name = std::str::from_utf8(self.types.declarations.tree.token_bytes(name)?)
                .map(str::to_owned)
                .map_err(|_| SemanticCompilerFailure::InvalidSourceEncoding)?;
            let rtype = self
                .types
                .declarations
                .tree
                .first_child_with(binding, crate::Production::Rtype)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let (mode, ty) = self.parse_rtype_with(check_context, rtype, substitution)?;
            if mode != super::super::model::CheckedMode::Own {
                return Ok(None);
            }
            rows.push((name, ty));
        }
        Ok(Some(rows))
    }
}

/// A field that closes a cycle of owned parts [TYPE-2].
struct LayoutCycle {
    position: (crate::SourceId, crate::ByteOffset),
    node: NodeId,
    field: String,
    /// The nominals from the one the field holds to the one that declares it.
    path: Vec<NominalId>,
}

impl<'unit> TypeContext<'unit> {
    /// Appends one nominal instance, a change to the table.
    pub(super) fn push_nominal(&mut self, nominal: CheckedNominal) {
        self.view.add_nominal(nominal.id);
        self.nominals.push(nominal);
        self.nominal_table_changed();
    }
    /// Notes a change to the nominal table, which its layout recursion
    /// judgment must see.
    pub(super) fn nominal_table_changed(&mut self) {
        self.nominal_generation = self.nominal_generation.wrapping_add(1);
    }
    fn nominal_dependencies(&self, index: usize) -> Result<Vec<NominalId>, CheckStop> {
        let nominal = self
            .nominals
            .get(index)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let fields: Vec<&CheckedField> = match &nominal.kind {
            CheckedNominalKind::Struct { fields } => fields.iter().collect(),
            CheckedNominalKind::Enum { variants } => variants
                .iter()
                .flat_map(|variant| variant.fields.iter())
                .collect(),
            // A handle is one pointer to the shared object, so its state is no
            // part of its layout [SHARE-1].
            CheckedNominalKind::Box { .. }
            | CheckedNominalKind::Opaque
            | CheckedNominalKind::Shared { .. } => Vec::new(),
        };
        self.embedded_nominals(fields.into_iter().map(|field| field.ty).collect())
    }
    /// The nominals whose layout the layout of a value of each type of
    /// `pending` reads, other than through a `Box`.
    ///
    /// An element type's size and alignment are read at a constant capacity
    /// of zero too [TYPE-2, TYPE-12].
    fn embedded_nominals(
        &self,
        mut pending: Vec<CheckedType>,
    ) -> Result<Vec<NominalId>, CheckStop> {
        let mut visited = HashSet::new();
        let mut dependencies = Vec::new();
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) {
                continue;
            }
            match ty {
                CheckedType::Nominal(id) => {
                    if !matches!(self.nominal(id)?.kind, CheckedNominalKind::Box { .. }) {
                        dependencies.push(id);
                    }
                }
                CheckedType::Array { element, .. } => {
                    pending.push(self.element_type(element)?);
                }
                CheckedType::Window { element, .. } => {
                    pending.push(self.element_type(element)?);
                }
                // The target spells an empty array as [0 x i8], independently
                // of T. Fixed runs retain their payload's element layout even
                // at N0; descriptor-owned runs never embed their elements.
                _ => {}
            }
        }
        Ok(dependencies)
    }
    pub(super) fn nominal(&self, id: NominalId) -> Result<&CheckedNominal, CheckStop> {
        self.nominals
            .get(id.0 as usize)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    pub(super) fn prelude_type(&self, id: NominalId) -> Option<PreludeType> {
        self.prelude_types.get(id.0 as usize).copied().flatten()
    }
    /// Rejects a nominal whose layout contains itself other than through a
    /// `Box`. A nominal whose embedded dependencies are all complete and
    /// free of cycles is walked once. The others are walked again after an
    /// instance was appended or completed or the selected view changed.
    ///
    /// [TYPE-2] rejects the declaration.
    pub(super) fn reject_recursive_nominal_layouts(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        if self.nominal_layouts_acyclic_at == Some(self.nominal_generation) {
            return Ok(());
        }
        let mut colors = std::collections::HashMap::new();
        for &id in &self.view.layout_pending {
            let root = id.0 as usize;
            #[cfg(test)]
            super::instance_work::add(|c| c.layout_roots += 1);
            if self.layout_complete.contains(&id) || colors.contains_key(&root) {
                continue;
            }
            colors.insert(root, 1_u8);
            let mut stack = vec![(root, 0_usize, self.nominal_dependencies(root)?)];
            while let Some((current, next, dependencies)) = stack.last_mut() {
                if *next == dependencies.len() {
                    #[cfg(test)]
                    super::instance_work::add(|c| c.layout_nodes += 1);
                    // A pending head can acquire a back edge on completion.
                    // Cache only closed subgraphs, independent of the view.
                    if self.nominal_states[*current] == 2
                        && dependencies
                            .iter()
                            .all(|id| self.layout_complete.contains(id))
                    {
                        let fresh = self.layout_complete.insert(self.nominals[*current].id);
                        debug_assert!(fresh);
                    }
                    colors.insert(*current, 2);
                    stack.pop();
                    continue;
                }
                #[cfg(test)]
                super::instance_work::add(|c| c.layout_edges += 1);
                let child = dependencies[*next];
                *next += 1;
                if self.layout_complete.contains(&child) {
                    continue;
                }
                let dependency = child.0 as usize;
                match colors.get(&dependency).copied() {
                    None => {
                        colors.insert(dependency, 1);
                        stack.push((dependency, 0, self.nominal_dependencies(dependency)?));
                    }
                    Some(1) => {
                        return self.reject_self_containment(check_context);
                    }
                    Some(2) => {}
                    _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
                }
            }
        }
        #[cfg(test)]
        super::instance_work::add(|c| {
            c.layout_slots += colors.len();
            c.layout_roots += self.view.layout_pending.len();
        });
        self.view
            .layout_pending
            .retain(|id| !self.layout_complete.contains(id));
        self.nominal_layouts_acyclic_at = Some(self.nominal_generation);
        Ok(())
    }
    /// [TYPE-2] reports a nominal type among its own proper owned parts, at
    /// the first field or payload field in source order that lies on such a
    /// cycle and whose written type names a nominal type of it.
    fn reject_self_containment(&self, check_context: &CheckContext<'_>) -> Result<(), CheckStop> {
        let mut first: Option<LayoutCycle> = None;
        for &holder in &self.view.nominals {
            for (node, field) in self.source_fields(holder)? {
                let written = self
                    .declarations
                    .tree
                    .first_child_with(node, Production::Type)?
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                let coordinate = self.declarations.tree.coordinate(node)?;
                let position = (coordinate.source(), coordinate.start());
                if first
                    .as_ref()
                    .is_some_and(|found| found.position <= position)
                    || !self.names_layout_nominal(check_context, written)?
                {
                    continue;
                }
                for held in self.embedded_nominals(vec![field.ty])? {
                    if let Some(cycle) = self.layout_path(held, holder)? {
                        first = Some(LayoutCycle {
                            position,
                            node,
                            field: field.name.clone(),
                            path: cycle,
                        });
                        break;
                    }
                }
            }
        }
        let LayoutCycle {
            node, field, path, ..
        } = first.ok_or(SemanticCompilerFailure::InvalidResolution)?;
        // The path runs from the nominal the field holds to the one that
        // declares the field, with which the payload begins.
        let mut cycle = Vec::with_capacity(path.len());
        for id in path.last().into_iter().chain(&path[..path.len() - 1]) {
            cycle.push(self.checked_type_name(CheckedType::Nominal(*id))?);
        }
        let written = self
            .declarations
            .tree
            .first_child_with(node, Production::Type)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let written = self.declarations.tree.source_spelling(written)?;
        self.declarations.issue_node(
            SemanticRule::Type2,
            node,
            SemanticIssueKind::NominalContainsItself {
                cycle,
                mechanical_fix: format!(
                    "hold the field through a `Box`: write its type as `{field}: Box<{written}>`"
                ),
            },
        )
    }
    /// Each field a source declaration writes for this nominal, a struct's
    /// fields or an enum's payload fields, with its node, in source order; a
    /// nominal no source declares, and one with no fields, has none.
    ///
    /// A nominal not complete yet has none either: the type arguments of
    /// its fields are judged before its own fields are kept, so no cycle
    /// found by then passes through it.
    fn source_fields(&self, id: NominalId) -> Result<Vec<(NodeId, &CheckedField)>, CheckStop> {
        if self.nominal_states.get(id.0 as usize).copied() != Some(2) {
            return Ok(Vec::new());
        }
        let Some((template, _)) = self
            .source_nominal_instances
            .get(id.0 as usize)
            .and_then(Option::as_ref)
        else {
            return Ok(Vec::new());
        };
        let template = self
            .nominal_templates
            .get(*template)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let tree = &self.declarations.tree;
        let (nodes, fields): (_, Vec<&CheckedField>) = match &self.nominal(id)?.kind {
            CheckedNominalKind::Struct { fields } if template.role == DeclarationRole::Struct => (
                tree.children_with(template.node, Production::Field)?,
                fields.iter().collect(),
            ),
            CheckedNominalKind::Enum { variants } => {
                let mut nodes = Vec::new();
                for variant in tree.children_with(template.node, Production::Variant)? {
                    if let Some(list) = tree.first_child_with(variant, Production::VfieldList)? {
                        nodes.extend(tree.children_with(list, Production::Vfield)?);
                    }
                }
                let fields = variants.iter().flat_map(|variant| &variant.fields);
                (nodes, fields.collect())
            }
            _ => return Ok(Vec::new()),
        };
        if nodes.len() != fields.len() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(nodes.into_iter().zip(fields).collect())
    }
    /// Whether a written type names a nominal type with fields. A written
    /// type that embeds a nominal and names none embeds it through a type
    /// parameter.
    fn names_layout_nominal(
        &self,
        check_context: &CheckContext<'_>,
        written: NodeId,
    ) -> Result<bool, CheckStop> {
        // The descendants leave the written type itself out.
        let nested = self
            .declarations
            .tree
            .descendants_with(written, Production::Type)?;
        for node in std::iter::once(written).chain(nested) {
            if !self.declarations.tree.names_nominal(node)? {
                continue;
            }
            match self
                .declarations
                .use_at(check_context, node, LexicalUseRole::Type)?
                .target()
            {
                ResolvedTarget::Source {
                    class: DeclarationClass::NominalType,
                    ..
                } => return Ok(true),
                ResolvedTarget::Prelude(id)
                    if id == BuiltinPreludeId::OPTION || id == BuiltinPreludeId::RESULT =>
                {
                    return Ok(true);
                }
                _ => {}
            }
        }
        Ok(false)
    }
    /// The shortest chain of nominals from `from` to `to`, both included,
    /// each embedding the next in its layout.
    fn layout_path(
        &self,
        from: NominalId,
        to: NominalId,
    ) -> Result<Option<Vec<NominalId>>, CheckStop> {
        let mut paths = std::collections::VecDeque::from([vec![from]]);
        let mut seen = HashSet::from([from]);
        while let Some(path) = paths.pop_front() {
            let last = path[path.len() - 1];
            if last == to {
                return Ok(Some(path));
            }
            for next in self.nominal_dependencies(last.0 as usize)? {
                if seen.insert(next) {
                    let mut longer = path.clone();
                    longer.push(next);
                    paths.push_back(longer);
                }
            }
        }
        Ok(None)
    }
    /// [OWN-1] whether this type has the copy capability: every part it
    /// owns has it and its declaration does not remove it.
    ///
    /// A type parameter standing for itself is copy exactly when its written
    /// bound grants copy [PROV-6, FN-2], which is what admits the bare use
    /// and the duplication its body writes; a generic nominal is therefore
    /// judged per instance, from the arguments its fields carry.
    pub(super) fn is_copy_type(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<bool, CheckStop> {
        let failure = std::cell::Cell::new(None);
        let answer = super::super::model::type_has_copy_capability(
            ty,
            &self.nominals,
            &self.elements,
            &|declaration| match self.generic_parameter_class(check_context, declaration) {
                Ok(class) => Some(class == super::linearity::LinearityClass::Copy),
                Err(stop) => {
                    failure.set(Some(stop));
                    None
                }
            },
        );
        if let Some(stop) = failure.take() {
            return Err(stop);
        }
        answer.ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    /// Intern a derived prelude result when the body first needs its type.
    pub(super) fn prelude_nominal(&mut self, ty: PreludeType) -> Result<NominalId, CheckStop> {
        self.intern_prelude_nominal(ty)
    }
    pub(super) fn intern_box_nominal(
        &mut self,
        referent: CheckedType,
    ) -> Result<NominalId, CheckStop> {
        if let Some(id) = self.box_nominals.get(&referent).copied() {
            self.activate_nominal(id)?;
            return Ok(id);
        }
        let id = NominalId(
            u32::try_from(self.nominals.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        let name = format!("box<{}>", self.checked_type_name(referent)?);
        self.push_nominal(CheckedNominal {
            id,
            name,
            kind: CheckedNominalKind::Box {
                content: CellContent::owned(referent),
                region: None,
            },
            linear: false,
            // [PRE-1] `opaque nocopy struct Box<T>`.
            nocopy: true,
            result_list: false,
        });
        self.nominal_nodes.push(None);
        self.nominal_states.push(2);
        self.source_nominal_instances.push(None);
        self.prelude_types.push(None);
        if self.box_nominals.insert(referent, id).is_some() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(id)
    }
    pub(super) fn intern_result_list_nominal(
        &mut self,
        results: &[(String, CheckedType)],
    ) -> Result<NominalId, CheckStop> {
        if let Some(id) = self.result_list_nominals.get(results).copied() {
            self.activate_nominal(id)?;
            return Ok(id);
        }
        let id = NominalId(
            u32::try_from(self.nominals.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        let mut rendered = Vec::with_capacity(results.len());
        let mut fields = Vec::with_capacity(results.len());
        for (name, ty) in results {
            rendered.push(format!("{name}: {}", self.checked_type_name(*ty)?));
            fields.push(CheckedField {
                name: name.clone(),
                ty: *ty,
                readonly: false,
            });
        }
        self.push_nominal(CheckedNominal {
            id,
            name: format!("({})", rendered.join(", ")),
            kind: CheckedNominalKind::Struct { fields },
            linear: false,
            nocopy: false,
            result_list: true,
        });
        self.nominal_nodes.push(None);
        self.nominal_states.push(2);
        self.source_nominal_instances.push(None);
        self.prelude_types.push(None);
        if self
            .result_list_nominals
            .insert(results.to_vec(), id)
            .is_some()
        {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(id)
    }
    pub(super) fn register_prelude_nominals(&mut self) -> Result<(), CheckStop> {
        self.intern_prelude_nominal(PreludeType::Overflow)?;
        self.intern_prelude_nominal(PreludeType::DivError)?;
        self.intern_prelude_nominal(PreludeType::NarrowError)?;
        self.intern_prelude_nominal(PreludeType::ScanStep)?;
        self.intern_prelude_nominal(PreludeType::DecisionState)?;
        Ok(())
    }
    pub(super) fn intern_prelude_nominal(
        &mut self,
        ty: PreludeType,
    ) -> Result<NominalId, CheckStop> {
        if let Some(id) = self.prelude_nominals.get(&ty).copied() {
            self.activate_nominal(id)?;
            return Ok(id);
        }
        let id = NominalId(
            u32::try_from(self.nominals.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        let (name, variants) = match ty {
            PreludeType::Option(value) => (
                format!("Option<{}>", self.checked_type_name(value)?),
                vec![
                    CheckedVariant {
                        name: "None".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::NONE),
                        tag: 0,
                        fields: Vec::new(),
                    },
                    CheckedVariant {
                        name: "Some".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::SOME),
                        tag: 1,
                        fields: vec![CheckedField {
                            name: "value".to_owned(),
                            ty: value,
                            readonly: false,
                        }],
                    },
                ],
            ),
            PreludeType::Result(ok, error) => (
                format!(
                    "Result<{}, {}>",
                    self.checked_type_name(ok)?,
                    self.checked_type_name(error)?
                ),
                vec![
                    CheckedVariant {
                        name: "Ok".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::OK),
                        tag: 0,
                        fields: vec![CheckedField {
                            name: "value".to_owned(),
                            ty: ok,
                            readonly: false,
                        }],
                    },
                    CheckedVariant {
                        name: "Err".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::ERR),
                        tag: 1,
                        fields: vec![CheckedField {
                            name: "error".to_owned(),
                            ty: error,
                            readonly: false,
                        }],
                    },
                ],
            ),
            PreludeType::Overflow => (
                "Overflow".to_owned(),
                vec![CheckedVariant {
                    name: "Overflow".to_owned(),
                    constructor: CheckedConstructor::Prelude(BuiltinPreludeId::OVERFLOW),
                    tag: 0,
                    fields: Vec::new(),
                }],
            ),
            PreludeType::DivError => (
                "DivError".to_owned(),
                vec![
                    CheckedVariant {
                        name: "DivideByZero".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::DIVIDE_BY_ZERO),
                        tag: 0,
                        fields: Vec::new(),
                    },
                    CheckedVariant {
                        name: "DivOverflow".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::DIV_OVERFLOW),
                        tag: 1,
                        fields: Vec::new(),
                    },
                ],
            ),
            PreludeType::DecisionState => (
                "DecisionState".to_owned(),
                [
                    ("Open", BuiltinPreludeId::OPEN, 0),
                    ("Written", BuiltinPreludeId::WRITTEN, 1),
                    ("Killed", BuiltinPreludeId::KILLED, 2),
                ]
                .into_iter()
                .map(|(name, constructor, tag)| CheckedVariant {
                    name: name.to_owned(),
                    constructor: CheckedConstructor::Prelude(constructor),
                    tag,
                    fields: Vec::new(),
                })
                .collect(),
            ),
            PreludeType::ScanStep => (
                "ScanStep".to_owned(),
                vec![
                    CheckedVariant {
                        name: "Next".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::NEXT),
                        tag: 0,
                        fields: vec![CheckedField {
                            name: "next".to_owned(),
                            ty: CheckedType::Integer(IntegerType::U64),
                            readonly: false,
                        }],
                    },
                    CheckedVariant {
                        name: "Needs".to_owned(),
                        constructor: CheckedConstructor::Prelude(BuiltinPreludeId::NEEDS),
                        tag: 1,
                        fields: vec![CheckedField {
                            name: "bytes".to_owned(),
                            ty: CheckedType::Integer(IntegerType::U64),
                            readonly: false,
                        }],
                    },
                ],
            ),
            PreludeType::NarrowError => (
                "NarrowError".to_owned(),
                vec![CheckedVariant {
                    name: "NarrowError".to_owned(),
                    constructor: CheckedConstructor::Prelude(BuiltinPreludeId::NARROW_ERROR),
                    tag: 0,
                    fields: Vec::new(),
                }],
            ),
        };
        self.push_nominal(CheckedNominal {
            id,
            name,
            kind: CheckedNominalKind::Enum { variants },
            linear: false,
            nocopy: false,
            result_list: false,
        });
        self.nominal_nodes.push(None);
        self.nominal_states.push(2);
        self.source_nominal_instances.push(None);
        self.prelude_types.push(Some(ty));
        if self.prelude_nominals.insert(ty, id).is_some() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(id)
    }
}

/// A cycle can close when a head already walked receives its fields, or be
/// seen first when another view is selected. Neither may be hidden by the
/// layouts already known to hold no cycle.
#[cfg(test)]
#[test]
fn a_layout_cycle_shows_after_a_completion_and_after_a_view_change() {
    crate::semantic::tests::with_resolved_semantics(
        b"fn sample() -> result: unit pure {\n  return unit;\n}\n",
        |resolved, _| {
            let declarations = super::DeclarationInventory::new(resolved)
                .ok()
                .expect("declarations");
            let holding = |ids: &[u32]| CheckedNominalKind::Struct {
                fields: ids
                    .iter()
                    .map(|&id| CheckedField {
                        name: "part".into(),
                        ty: CheckedType::Nominal(NominalId(id)),
                        readonly: false,
                    })
                    .collect(),
            };
            let table = |kinds: Vec<(CheckedNominalKind, u8)>| {
                let mut types = TypeContext::new(&declarations, crate::VerdictScope::Bundle);
                for (kind, state) in kinds {
                    let id = NominalId(u32::try_from(types.nominals.len()).unwrap());
                    types.nominal_states.push(state);
                    types.push_nominal(CheckedNominal {
                        id,
                        name: "Node".into(),
                        kind,
                        linear: false,
                        nocopy: true,
                        result_list: false,
                    });
                }
                types
            };
            fn accepts(types: &mut TypeContext<'_>) -> bool {
                types
                    .reject_recursive_nominal_layouts(&CheckContext::default())
                    .is_ok()
            }

            // 0 is a head without fields yet, 1 holds it, and 2 is unrelated.
            for (part, accepted) in [(1, false), (2, true)] {
                let mut types = table(vec![
                    (holding(&[]), 1),
                    (holding(&[0]), 2),
                    (holding(&[]), 2),
                ]);
                assert!(accepts(&mut types));
                assert_eq!(types.layout_complete, HashSet::from([NominalId(2)]));
                types.nominals[0].kind = holding(&[part]);
                types.nominal_states[0] = 2;
                types.nominal_table_changed();
                assert_eq!(
                    accepts(&mut types),
                    accepted,
                    "the head completed with {part}"
                );
            }

            // 1 and 2 hold each other, or 2 holds 1 through the box 3.
            for (back, accepted) in [(1, false), (3, true)] {
                let content = CellContent::owned(CheckedType::Nominal(NominalId(1)));
                let mut types = table(vec![
                    (holding(&[]), 2),
                    (holding(&[2]), 2),
                    (holding(&[back]), 2),
                    (
                        CheckedNominalKind::Box {
                            content,
                            region: None,
                        },
                        2,
                    ),
                ]);
                let whole = types.view.clone();
                let mut small = super::inventory::InventoryView::default();
                small.add_nominal(NominalId(0));
                types.select_view(small);
                assert!(accepts(&mut types));
                types.select_view(whole);
                assert_eq!(accepts(&mut types), accepted, "the view that holds {back}");
            }
        },
    );
}
