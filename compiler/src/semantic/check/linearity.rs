//! [PROV-6] the release graph, the linearity predicate, the `nodrop` and
//! `nocopy` modifiers, the capability bounds, and the statements that read
//! them.
//!
//! Everything here is derived from a type and a scope, never from a name, a
//! signature, or a statement's shape. Type-level ownership determines
//! linearity; the shared release classification separately determines which
//! actions can execute, including the absence of elements at zero extent.

use crate::semantic::check::CheckContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::HashSet;

use crate::syntax::NodeId;
use crate::{Production, SemanticIssueKind, SemanticRule, TerminalPredicate};

use super::super::model::{CheckedMode, CheckedNominalKind, CheckedShared, CheckedType, NominalId};
use super::CheckStop;

/// [OWN-1, PROV-6] the class read from a type's two capabilities, copy and
/// drop, and the class a type parameter's bound grants its body.
///
/// A type with both capabilities is copy, a type with drop alone is affine,
/// and a type with neither is linear; no type has copy without drop. The
/// three form the strict chain `copy < affine < linear`, ordered by what a
/// body may do with a value of the class: `copy` may duplicate it, use it bare
/// and drop it; `affine` may `move` it at most once and may drop it; `linear`
/// must consume it exactly once and may never drop it. A parameter written
/// `T: copy` is copy, `T: drop` is affine, and one written with no bound is
/// linear.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(in crate::semantic) enum LinearityClass {
    /// Duplicated on use and dropped without any action [OWN-1].
    Copy,
    /// Reclaimed without spending a capability and unmarked.
    Affine,
    /// Marked `nodrop`, or owning a part that is, or a type parameter whose
    /// declaration writes no bound.
    Linear,
}

impl LinearityClass {
    pub(in crate::semantic) const fn spelling(self) -> &'static str {
        match self {
            Self::Copy => "copy",
            Self::Affine => "affine",
            Self::Linear => "linear",
        }
    }

    /// [PROV-6] satisfaction is the filter itself: `T: copy` accepts copy
    /// arguments only, `T: drop` accepts copy and affine arguments, and a
    /// parameter with no bound accepts every class. With the bound read as
    /// the class it grants, that is `self <= bound`.
    pub(in crate::semantic) fn satisfies(self, bound: Self) -> bool {
        self <= bound
    }

    /// [GRAM-2] the `capability_bound` spelling that grants this class, which
    /// a rejection naming the written bound prints. A linear parameter writes
    /// no bound, and no argument fails to satisfy it.
    pub(in crate::semantic) const fn bound_spelling(self) -> &'static str {
        match self {
            Self::Copy => "copy",
            Self::Affine => "drop",
            Self::Linear => "no bound",
        }
    }
}

impl<'unit> TypeContext<'unit> {
    /// [PROV-6, TYPE-8] whether this type is or reaches a view, which owns
    /// nothing and contributes no release-graph node.
    pub(in crate::semantic) fn is_loan_bearing(&self, ty: CheckedType) -> Result<bool, CheckStop> {
        let mut visited = HashSet::new();
        self.loan_bearing_with(ty, &mut visited)
    }
    fn loan_bearing_with(
        &self,
        ty: CheckedType,
        visited: &mut HashSet<NominalId>,
    ) -> Result<bool, CheckStop> {
        #[cfg(test)]
        super::instance_work::add(|c| c.loan += 1);
        match ty {
            CheckedType::Buffer { element } | CheckedType::Segments { element } => {
                self.loan_bearing_with(self.element_type(element)?, visited)
            }
            CheckedType::Array { element, .. } | CheckedType::Window { element, .. } => {
                self.loan_bearing_with(self.element_type(element)?, visited)
            }
            CheckedType::Nominal(id) => {
                if !visited.insert(id) {
                    return Ok(false);
                }
                for component in self.owned_components(id)? {
                    if self.loan_bearing_with(component, visited)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }
    /// The types one nominal owns directly [PROV-6]: its fields, its enum
    /// variant payloads and its `box` referent, and the state of a shared
    /// object's handle for its linearity alone.
    fn owned_components(&self, id: NominalId) -> Result<Vec<CheckedType>, CheckStop> {
        Ok(match &self.nominal(id)?.kind {
            CheckedNominalKind::Struct { fields } => fields.iter().map(|field| field.ty).collect(),
            CheckedNominalKind::Enum { variants } => variants
                .iter()
                .flat_map(|variant| variant.fields.iter().map(|field| field.ty))
                .collect(),
            CheckedNominalKind::Box { content, .. } => vec![content.read()],
            // A handle to a linear state is linear, since the handle whose
            // `shared_close` is last receives the state [PROV-6, SHARE-1];
            // its release action stays the handle's own leaf [STOR-3]. The
            // prelude bounds every other handle's state and a table's values
            // by `drop`.
            CheckedNominalKind::Shared {
                state,
                shape: CheckedShared::Object,
            } => vec![*state],
            CheckedNominalKind::Opaque
            | CheckedNominalKind::Shared {
                shape: CheckedShared::Map { .. },
                ..
            } => Vec::new(),
        })
    }
    /// [PROV-6] the nodes of this type's release graph, each visited once.
    ///
    /// A loan-bearing value contributes no node, which is why a view can
    /// neither own a release nor make its holder linear. The visited set
    /// makes this type-level walk terminate even when the graph has a cycle.
    pub(in crate::semantic) fn release_graph_nodes(
        &self,
        ty: CheckedType,
    ) -> Result<Vec<CheckedType>, CheckStop> {
        let mut nodes = Vec::new();
        let mut seen_nominals = HashSet::new();
        let mut pending = vec![ty];
        while let Some(current) = pending.pop() {
            #[cfg(test)]
            super::instance_work::add(|c| c.release += 1);
            if self.is_loan_bearing(current)? {
                continue;
            }
            if let CheckedType::Nominal(id) = current
                && !seen_nominals.insert(id)
            {
                continue;
            }
            if !nodes.contains(&current) {
                nodes.push(current);
            }
            match current {
                CheckedType::Buffer { element } | CheckedType::Segments { element } => {
                    pending.push(self.element_type(element)?);
                }
                // A run owns the elements of its window [BLK-1], so its
                // element is a sub-node exactly as a field is.
                CheckedType::Array { element, .. } | CheckedType::Window { element, .. } => {
                    pending.push(self.element_type(element)?);
                }
                CheckedType::Nominal(id) => pending.extend(self.owned_components(id)?),
                _ => {}
            }
        }
        Ok(nodes)
    }
    /// [PROV-6] whether any node of this type's release graph carries the
    /// `nodrop` modifier, this type's own node included.
    pub(in crate::semantic) fn owns_modifier_linear_node(
        &self,
        ty: CheckedType,
    ) -> Result<Option<NominalId>, CheckStop> {
        for node in self.release_graph_nodes(ty)? {
            if let CheckedType::Nominal(id) = node
                && self.nominal(id)?.linear
            {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }
    /// Whether consuming an owned value or writing through a reference may
    /// reclaim storage [STOR-3, SHARE-1]. Reference writes follow fields,
    /// payloads and elements, including those reached through borrowed views.
    /// Scheduling uses this conservative classification only to narrow
    /// overlap; even a statically empty run retains its element's actions.
    pub(super) fn may_release_storage(
        &self,
        ty: CheckedType,
        mode: CheckedMode,
    ) -> Result<bool, CheckStop> {
        crate::release::has_release(
            ty,
            crate::release::ReleaseQuery::StorageReclaim {
                through_views: mode.is_reference(),
            },
            |current| self.release_shape(None, current),
        )
    }

    /// [STOR-3, FN-10] whether the release graph can execute an action.
    /// Capability alone is insufficient: a nocopy aggregate of scalars and
    /// a statically empty run both have empty releases.
    pub(super) fn has_nonempty_release(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<bool, CheckStop> {
        crate::release::has_release(ty, crate::release::ReleaseQuery::Scope, |current| {
            self.release_shape(Some(check_context), current)
        })
    }

    fn release_shape(
        &self,
        check_context: Option<&CheckContext<'_>>,
        ty: CheckedType,
    ) -> Result<crate::release::ReleaseShape<CheckedType>, CheckStop> {
        use super::super::model::WindowShape;
        use crate::release::ReleaseShape;
        Ok(match ty {
            CheckedType::KeySet => ReleaseShape::KeySet,
            CheckedType::Nominal(id) => match &self.nominal(id)?.kind {
                CheckedNominalKind::Box { .. } => ReleaseShape::Box,
                CheckedNominalKind::Shared { .. } => ReleaseShape::Shared,
                CheckedNominalKind::Struct { .. } | CheckedNominalKind::Enum { .. } => {
                    ReleaseShape::Owned(self.owned_components(id)?)
                }
                CheckedNominalKind::Opaque => ReleaseShape::Empty,
            },
            CheckedType::Window {
                shape: WindowShape::Paged,
                ..
            } => ReleaseShape::Paged,
            CheckedType::Array { element, length } => ReleaseShape::Repeated {
                element: self.element_type(element)?,
                statically_empty: length.value() == Some(0),
                runtime_backing: false,
            },
            CheckedType::Window {
                element, capacity, ..
            } => ReleaseShape::Repeated {
                element: self.element_type(element)?,
                statically_empty: capacity.and_then(super::super::model::CheckedConst::value)
                    == Some(0),
                runtime_backing: capacity.is_none(),
            },
            CheckedType::Buffer { element } | CheckedType::Segments { element } => {
                ReleaseShape::Repeated {
                    element: self.element_type(element)?,
                    statically_empty: false,
                    runtime_backing: true,
                }
            }
            CheckedType::Entries { element } => ReleaseShape::Borrowed(self.element_type(element)?),
            CheckedType::Generic(_) => ReleaseShape::Unknown {
                may_release: match check_context {
                    Some(context) => !self.is_copy_type(context, ty)?,
                    None => true,
                },
            },
            CheckedType::Unit
            | CheckedType::Bool
            | CheckedType::Integer(_)
            | CheckedType::Float(_)
            | CheckedType::GenericInt(_)
            | CheckedType::GenericFloat(_) => ReleaseShape::Empty,
        })
    }
    /// [PROV-6] the linearity class of a value of this type in the scope now
    /// being checked.
    ///
    /// The copy half is [OWN-1]'s structural capability: every owned part is
    /// copy and the declaration removes nothing. The drop half is [PROV-6]'s
    /// closure: a type lacks drop exactly when its declaration carries
    /// `nodrop`, or it owns at any depth a type that lacks it, a type
    /// parameter written with no bound included.
    ///
    /// A type parameter standing for itself at a symbolic instance [FN-2] has
    /// exactly the class its written bound grants: the body is checked once
    /// under that bound and the bound is what the body was written for.
    pub(in crate::semantic) fn linearity_class(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<LinearityClass, CheckStop> {
        if let CheckedType::Generic(declaration) = ty {
            return self.generic_parameter_class(check_context, declaration);
        }
        if self.is_copy_type(check_context, ty)? {
            return Ok(LinearityClass::Copy);
        }
        Ok(
            if self.linear_release_obligation(check_context, ty)?.is_some() {
                LinearityClass::Linear
            } else {
                LinearityClass::Affine
            },
        )
    }
    /// [PROV-6] The linear node, if any, in this type's release graph.
    pub(super) fn linear_release_obligation(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<Option<String>, CheckStop> {
        // The marked nominal is named as the source writes its type, with an
        // instance's type and const arguments [GRAM-3], not by the key the
        // checker interned it under.
        if let Some(marked) = self.owns_modifier_linear_node(ty)? {
            return Ok(Some(self.checked_type_name(CheckedType::Nominal(marked))?));
        }
        // A symbolic type parameter carries its class in the written bound,
        // not on a nominal node, so inspect each graph node explicitly.
        for node in self.release_graph_nodes(ty)? {
            if let CheckedType::Generic(declaration) = node
                && self.generic_parameter_class(check_context, declaration)?
                    == LinearityClass::Linear
            {
                return Ok(Some(format!(
                    "the absent bound of {}, which grants its body no drop capability",
                    self.declarations.declaration_spelling(declaration)?
                )));
            }
        }
        Ok(None)
    }
    /// Validates that the complete graph admits a compiler-derived release.
    pub(in crate::semantic::check) fn validate_scope_release(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
        name: &str,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let linear = self.linear_release_obligation(check_context, ty)?;
        self.release_graph_nodes(ty)?;
        if linear.is_none() {
            return Ok(());
        }
        // [WIN-3] "No operation releases a linear element: a storage whose
        // element type is linear is itself linear [PROV-6] and the program
        // must take every element out and consume it, and then, with the
        // storage proved empty, call `free_empty` [OP-14]." A proved-empty
        // run therefore takes no compiler-derived release of its own either:
        // `free_empty` is a written call that consumes the window, so a run
        // reaching a scope exit is refused here whatever its length. Under
        // [STOR-8]'s one trusted heap, this graph carries no writer-visible
        // provider effect.
        self.reject_linear_value_not_consumed(check_context, ty, name, node)?;
        Ok(())
    }
    /// [PROV-6] a value linear in this scope may not reach a scope exit by a
    /// compiler-derived release: in this scope no derived release exists to
    /// carry it. A repair uses only consumption forms its type admits.
    pub(in crate::semantic) fn reject_linear_value_not_consumed(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
        name: &str,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        // [PROV-6] a type parameter with no bound is linear at its symbolic
        // instance: the body is checked once under what its bound grants, and
        // with no bound it must consume the value exactly once and may never
        // drop it. The obligation names the absent bound rather than a
        // nominal, because at the symbolic instance no nominal carries it.
        let Some(marked) = self.linear_release_obligation(check_context, ty)? else {
            return Ok(());
        };
        let kind = self.linear_value_kind(check_context, ty)?;
        self.declarations.issue_node::<()>(
            SemanticRule::Prov6,
            node,
            SemanticIssueKind::LinearValueNotConsumed {
                binding: name.to_owned(),
                obligation: marked,
                mechanical_fix: super::repairs::linear_scope_exit_repair(kind, name),
            },
        )?;
        Ok(())
    }
    /// Which forms can consume a value at the site being diagnosed.
    fn linear_value_kind(
        &self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
    ) -> Result<super::repairs::LinearValueKind, CheckStop> {
        use super::repairs::LinearValueKind;
        Ok(match ty {
            CheckedType::Nominal(id) => match &self.nominal(id)?.kind {
                CheckedNominalKind::Opaque => LinearValueKind::Host,
                CheckedNominalKind::Enum { variants }
                    if self.repair_fields_accessible(
                        check_context,
                        id,
                        variants
                            .iter()
                            .enumerate()
                            .map(|(variant, data)| (Some(variant), data.fields.len())),
                    )? =>
                {
                    LinearValueKind::Enum
                }
                CheckedNominalKind::Struct { fields }
                    if self.repair_fields_accessible(
                        check_context,
                        id,
                        [(None, fields.len())],
                    )? =>
                {
                    LinearValueKind::Struct
                }
                CheckedNominalKind::Box { content, .. }
                    if matches!(content.read(), CheckedType::Window { capacity: None, .. }) =>
                {
                    LinearValueKind::Window
                }
                _ => LinearValueKind::Whole,
            },
            CheckedType::Window { .. } => LinearValueKind::Window,
            _ => LinearValueKind::Whole,
        })
    }
    /// A diagnostic may suggest binding fields only where those fields are
    /// available under the same module rules as a destructuring consume.
    fn repair_fields_accessible(
        &self,
        check_context: &CheckContext<'_>,
        nominal: NominalId,
        groups: impl IntoIterator<Item = (Option<usize>, usize)>,
    ) -> Result<bool, CheckStop> {
        let (Some(module), Some(writer)) =
            (self.nominal_module(nominal), check_context.writing_module)
        else {
            return Ok(true);
        };
        if writer == module {
            return Ok(true);
        }
        if !self.declarations.module_lists(writer, module) {
            return Ok(false);
        }
        for (variant, count) in groups {
            for field in 0..count {
                if !self.field_declared_public(nominal, variant, field)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
    /// [PROV-6] The declaration itself requires a whole consume even
    /// when no other field remains. The owner is the residual in this case.
    pub(super) fn reject_nodrop_projection(
        &self,
        check_context: &CheckContext<'_>,
        owner: Option<NominalId>,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let Some(id) = owner else {
            return Ok(());
        };
        let ty = CheckedType::Nominal(id);
        let obligation = self.checked_type_name(ty)?;
        let kind = self.linear_value_kind(check_context, ty)?;
        self.declarations.issue_node(
            SemanticRule::Prov7,
            node,
            SemanticIssueKind::LinearValuePartiallyConsumed {
                residual: obligation.clone(),
                obligation,
                mechanical_fix: super::repairs::nodrop_projection_repair(kind),
            },
        )
    }
    /// [PROV-6, WIN-3] Check the unselected parts independently of the
    /// declaration. The moved field itself needs no drop capability.
    pub(in crate::semantic) fn reject_partial_consume(
        &self,
        check_context: &CheckContext<'_>,
        root: CheckedType,
        selected: &[u32],
        node: NodeId,
    ) -> Result<(), CheckStop> {
        for (_, residual) in self.residual_drop_paths(check_context, root, selected)? {
            let Some(obligation) = self.linear_release_obligation(check_context, residual)? else {
                continue;
            };
            self.declarations.issue_node::<()>(
                SemanticRule::Prov7,
                node,
                SemanticIssueKind::LinearValuePartiallyConsumed {
                    obligation,
                    residual: self.checked_type_name(residual)?,
                    mechanical_fix: "destructure the whole value with let N(f: a, ...) = move v;",
                },
            )?;
        }
        Ok(())
    }
    /// [PROV-6, FN-2] the class a type parameter's bound grants its body.
    ///
    /// A `gparam` writes a `capability_bound`, a built-in bound TYPEID —
    /// `Int`, `Float` or `Eq`, each of which implies copy [FN-2, OWN-1] — or no
    /// bound at all, which grants no capability and is the linear class. The
    /// reader is over the parameter's own declaration and never over a use of
    /// it.
    pub(in crate::semantic) fn generic_parameter_class(
        &self,
        check_context: &CheckContext<'_>,
        declaration: crate::DeclarationId,
    ) -> Result<LinearityClass, CheckStop> {
        Ok(
            match self.generic_parameter_bound(check_context, declaration)? {
                super::generics::GenericBound::Class(class) => class,
                super::generics::GenericBound::Int
                | super::generics::GenericBound::Float
                | super::generics::GenericBound::Eq => LinearityClass::Copy,
            },
        )
    }

    pub(super) fn generic_parameter_bound(
        &self,
        check_context: &CheckContext<'_>,
        declaration: crate::DeclarationId,
    ) -> Result<super::generics::GenericBound, CheckStop> {
        let record = self
            .declarations
            .resolved
            .declaration(declaration)
            .ok_or(crate::SemanticCompilerFailure::InvalidResolution)?;
        let node = self
            .declarations
            .tree
            .node_with_path(record.origin().node())
            .ok_or(crate::SemanticCompilerFailure::InvalidResolution)?;
        if self.declarations.tree.production(node)? == Production::Type {
            // A group binder's application is the `pack_use` holding its
            // `targs`, or the `type_path` of a qualified group written
            // beside them.
            let mut application = node;
            loop {
                match self.declarations.tree.production(application)? {
                    Production::PackUse => break,
                    Production::Gparam | Production::BindingDecl => {
                        application = self
                            .declarations
                            .tree
                            .group_application(application)?
                            .ok_or(crate::SemanticCompilerFailure::InvalidResolution)?;
                        break;
                    }
                    _ => {
                        application = self
                            .declarations
                            .tree
                            .parent(application)?
                            .ok_or(crate::SemanticCompilerFailure::InvalidResolution)?;
                    }
                }
            }
            for parameter in self.expand_formal_parameters(check_context, application)? {
                if let super::generics::GenericParameter::Type {
                    declaration: candidate,
                    bound,
                } = parameter
                    && candidate == declaration
                {
                    return Ok(bound);
                }
            }
            return Err(crate::SemanticCompilerFailure::InvalidResolution.into());
        }
        self.written_generic_bound(node)
    }
    /// [PROV-6] an instantiation whose argument's class does not satisfy the written bound is
    /// refused at the call, naming the parameter, the bound and the argument. The caller gives the
    /// rule: the specification judges an instantiation by FN-2, and the bound a window row's record
    /// places on the element type by PROV-6 [OP-10].
    ///
    /// The bound is a capability filter, so it is a ceiling and not an
    /// equality: no bound accepts every class, `drop` accepts copy and
    /// affine, and `copy` accepts copy alone.
    pub(in crate::semantic) fn check_linearity_bound(
        &self,
        check_context: &CheckContext<'_>,
        parameter: &str,
        bound: LinearityClass,
        argument: CheckedType,
        (rule, node): (SemanticRule, NodeId),
    ) -> Result<(), CheckStop> {
        let actual = self.linearity_class(check_context, argument)?;
        if actual.satisfies(bound) {
            return Ok(());
        }
        let argument = self.checked_type_name(argument)?;
        self.declarations.issue_node::<()>(
            rule,
            node,
            SemanticIssueKind::LinearityBoundMismatch {
                parameter: parameter.to_owned(),
                bound: bound.bound_spelling(),
                argument,
                actual: actual.spelling(),
            },
        )?;
        Ok(())
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// Whether a `struct_decl` or `enum_decl` node writes `nodrop`, the
    /// modifier that removes the drop capability and copy with it [OWN-1].
    pub(in crate::semantic) fn declaration_is_linear(
        &self,
        node: NodeId,
    ) -> Result<bool, CheckStop> {
        Ok(self
            .tree
            .direct_token_with(node, TerminalPredicate::Fixed(crate::FixedTerminal::Nodrop))?
            .is_some())
    }
    /// Whether a `struct_decl` or `enum_decl` node writes `nocopy`, the
    /// modifier that removes the copy capability alone [OWN-1, GRAM-2].
    pub(in crate::semantic) fn declaration_is_nocopy(
        &self,
        node: NodeId,
    ) -> Result<bool, CheckStop> {
        Ok(self
            .tree
            .direct_token_with(node, TerminalPredicate::Fixed(crate::FixedTerminal::Nocopy))?
            .is_some())
    }
    /// [PROV-6, GRAM-2] the class a `gparam`'s written capability bound
    /// grants, when it writes one: `copy` grants both capabilities and `drop`
    /// grants drop alone, which are the copy and affine classes read at the
    /// parameter.
    pub(in crate::semantic) fn written_linearity_bound(
        &self,
        node: NodeId,
    ) -> Result<Option<LinearityClass>, CheckStop> {
        let Some(bound) = self
            .tree
            .first_child_with(node, Production::CapabilityBound)?
        else {
            return Ok(None);
        };
        for (terminal, class) in [
            (crate::FixedTerminal::Copy, LinearityClass::Copy),
            (crate::FixedTerminal::Drop, LinearityClass::Affine),
        ] {
            if self
                .tree
                .direct_token_with(bound, TerminalPredicate::Fixed(terminal))?
                .is_some()
            {
                return Ok(Some(class));
            }
        }
        Err(crate::SemanticCompilerFailure::InvalidCanonicalTree.into())
    }
}
