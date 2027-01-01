use crate::semantic::check::CheckContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::{HashMap, HashSet};

use crate::syntax::NodeId;
use crate::syntax::terminal::TerminalPredicate;
use crate::{
    BuiltinPreludeId, DeclarationClass, DeclarationRole, DependentDeclarationRole, LexicalUseRole,
    Production, ResolvedTarget, SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::model::{
    CellContent, CheckedConstructor, CheckedElement, CheckedField, CheckedNominal,
    CheckedNominalKind, CheckedNumericType, CheckedShared, CheckedType, CheckedVariant,
    IntegerType, NominalId,
};
use super::generics::GenericSubstitution;
use super::linearity::LinearityClass;
use super::{CheckStop, Checker, ConstructorTemplate, NominalTemplate, PreludeType};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Family {
    Different,
    Physical,
    Both,
}

impl<'unit> Checker<'_, 'unit> {
    /// Scratch inventory for selector signatures. Invalid source templates
    /// are unavailable only to signatures that name them; unrelated nominal
    /// declarations cannot suppress an independently decidable REL-3 verdict.
    pub(super) fn declare_nominals_for_postconditions(
        &mut self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        let nodes = items
            .iter()
            .copied()
            .filter(|node| {
                self.types
                    .declarations
                    .tree
                    .production(*node)
                    .is_ok_and(|production| {
                        matches!(production, Production::StructDecl | Production::EnumDecl)
                    })
            })
            .collect::<Vec<_>>();
        for node in nodes {
            match self.types.declare_nominal_template(check_context, node) {
                Ok(()) => {}
                Err(CheckStop::Issue(_) | CheckStop::Unsupported(_)) => {
                    let role = match self.types.declarations.tree.production(node)? {
                        Production::StructDecl => DeclarationRole::Struct,
                        Production::EnumDecl => DeclarationRole::Enum,
                        _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
                    };
                    self.analysis.mark_postcondition_unavailable(
                        self.types.declarations.declaration_at(node, role)?.id(),
                    );
                }
                Err(stop) => return Err(stop),
            }
        }
        // Source instances are created and completed lazily by the exact
        // signature/type helpers. This is the dependency-local equivalent of
        // `complete_nominals`; PRE-1 instances remain ordinary shared setup.
        self.types.register_prelude_nominals()?;
        // Symbolic fields and payloads can name integer constants [CONST-1].
        self.collect_constants_for_postconditions(check_context, items)?;

        // A generic nominal declaration is a usable FN-2 signature premise
        // only after its ordinary symbolic template judgment succeeds. Keep
        // that judgment dependency-local: a bad template is unavailable to
        // headers and call arguments that name it, while an unrelated
        // selector remains independently decidable.
        for template_index in 0..self.types.nominal_templates.len() {
            let template = self
                .types
                .nominal_templates
                .get(template_index)
                .cloned()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if (template.generic_parameters.is_empty() && template.region_parameters.is_empty())
                || self
                    .analysis
                    .postcondition_declaration_unavailable(template.declaration)
            {
                continue;
            }
            let checkpoint = self.types.view.clone();
            let result = (|| {
                let substitution = Checker::symbolic_nominal_substitution(
                    &template.generic_parameters,
                    &template.region_parameters,
                )?;
                self.ensure_source_nominal_instance(check_context, template_index, substitution)?;
                self.types.reject_recursive_nominal_layouts(check_context)
            })();
            self.types.select_view(checkpoint);
            match result {
                Ok(()) => {}
                Err(
                    CheckStop::Issue(_)
                    | CheckStop::Unsupported(_)
                    | CheckStop::PostconditionPrerequisiteUnavailable,
                ) => self
                    .analysis
                    .mark_postcondition_unavailable(template.declaration),
                Err(stop) => return Err(stop),
            }
        }
        Ok(())
    }

    /// `argument` with `regions` substituted below it. `done` holds the
    /// functions already gone through: one that several others name is
    /// substituted once.
    fn substitute_function_argument_regions(
        &mut self,
        check_context: &CheckContext<'_>,
        argument: super::behavior::FunctionArgument,
        regions: &[(crate::DeclarationId, crate::DeclarationId)],
        done: &mut HashMap<super::behavior::FunctionReferenceId, super::behavior::FunctionArgument>,
    ) -> Result<super::behavior::FunctionArgument, CheckStop> {
        use super::generics::GenericArgument;
        let super::behavior::FunctionArgument::Source { reference: id, .. } = argument else {
            return Ok(argument);
        };
        if regions.is_empty() {
            return Ok(argument);
        }
        if let Some(substituted) = done.get(&id) {
            return Ok(*substituted);
        }
        let reference = self.types.function_reference(id)?;
        let mut bindings = Vec::new();
        for (key, argument) in reference.substitution.entries() {
            let argument =
                match argument {
                    GenericArgument::Type(ty) => GenericArgument::Type(
                        self.substitute_type_regions(check_context, *ty, regions)?,
                    ),
                    GenericArgument::Function(value) => {
                        GenericArgument::Function(self.substitute_function_argument_regions(
                            check_context,
                            *value,
                            regions,
                            done,
                        )?)
                    }
                    GenericArgument::Const(value) => GenericArgument::Const(*value),
                };
            bindings.push((*key, argument));
        }
        let axis = reference
            .substitution
            .region_arguments()
            .iter()
            .map(|(formal, actual)| (*formal, Checker::substituted_region(regions, *actual)))
            .collect();
        let substitution = GenericSubstitution::from_bindings(bindings)?.with_regions(axis);
        let substituted = self
            .types
            .intern_function_reference(reference.declaration, &substitution)?;
        done.insert(id, substituted);
        Ok(substituted)
    }

    pub(super) fn complete_nominals(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        self.types.register_prelude_nominals()?;
        self.complete_pending_source_nominals(check_context)?;
        self.types.reject_recursive_nominal_layouts(check_context)?;
        self.validate_nominal_templates(check_context)
    }

    pub(super) fn ensure_nominals_in_node(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        for ty in self.types.declarations.nominal_type_descendants(node)? {
            self.ensure_nominal_type_head(check_context, ty, substitution)?;
        }
        for construct in self.types.declarations.tree.constructor_descendants(node)? {
            self.ensure_source_constructor_instance(check_context, construct, substitution)?;
        }
        self.ensure_implicit_prelude_nominals(check_context, node, substitution, false)?;
        self.types.reject_recursive_nominal_layouts(check_context)?;
        self.validate_object_instances(check_context)
    }

    /// Performs the ordinary nominal pre-scan for one function without
    /// entering its REL-3 clause. Ensures entries use private provisional
    /// links and must first pass the clause subset judgment; they are consumed
    /// only by the postcondition checker after that admission.
    pub(super) fn ensure_nominals_in_function(
        &mut self,
        check_context: &CheckContext<'_>,
        function: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        if self
            .types
            .declarations
            .tree
            .descendants_with(function, Production::EnsuresClause)?
            .is_empty()
        {
            self.ensure_nominals_in_node(check_context, function, substitution)?;
            return self.ensure_result_list_nominal(check_context, function, substitution);
        }
        // Preserve the exact ordinary category order across the retained
        // subtree: every type, then every constructor, then every implicit
        // PRE-1 instance, followed by one recursive-layout judgment.
        for ty in self.types.declarations.nominal_type_descendants(function)? {
            if self.types.declarations.node_is_inside_postcondition(ty)? {
                continue;
            }
            self.ensure_nominal_type_head(check_context, ty, substitution)?;
        }
        for construct in self
            .types
            .declarations
            .tree
            .constructor_descendants(function)?
        {
            if self
                .types
                .declarations
                .node_is_inside_postcondition(construct)?
            {
                continue;
            }
            self.ensure_source_constructor_instance(check_context, construct, substitution)?;
        }
        self.ensure_implicit_prelude_nominals(check_context, function, substitution, true)?;
        self.ensure_result_list_nominal(check_context, function, substitution)?;
        self.types.reject_recursive_nominal_layouts(check_context)?;
        self.validate_object_instances(check_context)
    }

    /// Interns the compiler-owned result-list nominal of a `fn_decl` that
    /// writes an ordered result list [GRAM-2, REL-3].
    ///
    /// It is the callable's result type, so every pre-scan that precedes
    /// `build_function_signature` runs this one walk; a single-result
    /// declaration has no list and nothing is interned.
    pub(super) fn ensure_result_list_nominal(
        &mut self,
        check_context: &CheckContext<'_>,
        function: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        if self
            .types
            .declarations
            .tree
            .children_with(function, Production::ResultBinding)?
            .len()
            < 2
        {
            return Ok(());
        }
        let Some(results) = self.result_list_fields(check_context, function, substitution)? else {
            return Ok(());
        };
        self.types.intern_result_list_nominal(&results).map(|_| ())
    }

    /// Interns only nominal instances read by `build_function_signature`.
    /// The throwaway REL-3 preflight must not inspect requires, ensures, or the
    /// executable body before selector admission.
    pub(super) fn ensure_nominals_in_function_signature(
        &mut self,
        check_context: &CheckContext<'_>,
        function: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        if let Some(parameters) = self
            .types
            .declarations
            .tree
            .first_child_with(function, Production::ParamList)?
        {
            self.ensure_nominals_in_node(check_context, parameters, substitution)?;
        }
        // [GRAM-2] a `fn_decl` writes one result or an ordered result list;
        // every ordinal's `rtype` is a signature type, and a list also needs
        // the compiler-owned nominal that carries the ordinals [REL-3].
        let result_bindings = self
            .types
            .declarations
            .tree
            .children_with(function, Production::ResultBinding)?;
        if result_bindings.is_empty() {
            return Err(SemanticCompilerFailure::InvalidCanonicalTree.into());
        }
        for binding in &result_bindings {
            let result = self
                .types
                .declarations
                .tree
                .first_child_with(*binding, Production::Rtype)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            self.ensure_nominals_in_node(check_context, result, substitution)?;
        }
        self.ensure_result_list_nominal(check_context, function, substitution)
    }

    pub(super) fn ensure_nominal_type(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        for nested in self.types.declarations.nominal_type_descendants(node)? {
            self.ensure_nominal_type_head(check_context, nested, substitution)?;
        }
        self.ensure_nominal_type_head(check_context, node, substitution)
    }

    fn ensure_nominal_type_head(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        // [TYPE-9] `box<T>` is no longer a grammar atom: `Box<T>` is the
        // prelude's opaque struct and reaches the container branch below.
        if !self.types.declarations.tree.names_nominal(node)? {
            return Ok(());
        }
        let usage = self
            .types
            .declarations
            .use_at(check_context, node, LexicalUseRole::Type)?;
        // S39 a written `Box<'s, T>` is interned here, exactly as a written
        // `box<T>` is: the parse path is `&self` and cannot intern, and a
        // nominal's own field types are parsed there.
        if let ResolvedTarget::Container(id) = usage.target()
            && crate::container_nominal(id)
                .is_some_and(|entry| entry.shape == crate::ContainerShape::Box)
        {
            // [TYPE-9] `Box<T>`: one written type argument, its content.
            // The argument is reached the way every other `targs` argument
            // is -- the argument list, then its one `targ`, then that
            // argument's `type` -- because `type := TYPEID targs?` puts no
            // `type` among the head's own children.
            let Some(targs) = self.types.declarations.tree.argument_list(node)? else {
                return Ok(());
            };
            let arguments = self
                .types
                .declarations
                .tree
                .children_with(targs, Production::Targ)?;
            let [referent] = arguments.as_slice() else {
                return Ok(());
            };
            let Some(referent_node) = self
                .types
                .declarations
                .tree
                .first_child_with(*referent, Production::Type)?
            else {
                return Ok(());
            };
            self.ensure_nominals_in_node(check_context, referent_node, substitution)?;
            let referent = self.parse_type_with(check_context, referent_node, substitution)?;
            self.types.intern_box_nominal(referent)?;
            return Ok(());
        }
        match usage.target() {
            ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::OPTION => {
                let value = self.option_type_argument_with(check_context, node, substitution)?;
                self.types
                    .intern_prelude_nominal(PreludeType::Option(value))?;
                Ok(())
            }
            ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::RESULT => {
                let (ok, error) =
                    self.result_type_arguments_with(check_context, node, substitution)?;
                self.types
                    .intern_prelude_nominal(PreludeType::Result(ok, error))?;
                Ok(())
            }
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::NominalType,
            } => {
                if self
                    .analysis
                    .postcondition_declaration_unavailable(declaration)
                {
                    return Err(CheckStop::PostconditionPrerequisiteUnavailable);
                }
                let Some(template_index) = self
                    .types
                    .nominal_templates_by_declaration
                    .get(&declaration)
                    .copied()
                else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                let template = self
                    .types
                    .nominal_templates
                    .get(template_index)
                    .cloned()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let instance = self.nominal_generic_substitution(
                    check_context,
                    node,
                    &template.generic_parameters,
                    &template.region_parameters,
                    substitution,
                )?;
                self.ensure_source_nominal_instance(check_context, template_index, instance)?;
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn ensure_source_constructor_instance(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        caller: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        let usage =
            self.types
                .declarations
                .use_at(check_context, node, LexicalUseRole::Construct)?;
        // [TYPE-5] a prelude variant constructor writes its nominal's
        // arguments, so the instance it names is interned from those written
        // arguments here, before function checking reads it immutably.
        if let ResolvedTarget::Prelude(id) = usage.target() {
            match id.ordinal() {
                5 | 6 => {
                    let value = self.option_type_argument_with(check_context, node, caller)?;
                    self.types
                        .intern_prelude_nominal(PreludeType::Option(value))?;
                }
                11 | 13 => {
                    let (ok, error) =
                        self.result_type_arguments_with(check_context, node, caller)?;
                    self.types
                        .intern_prelude_nominal(PreludeType::Result(ok, error))?;
                }
                _ => {}
            }
            return Ok(());
        }
        let ResolvedTarget::Source { declaration, .. } = usage.target() else {
            return Ok(());
        };
        // [TYPE-2] an opaque struct has no usable constructor and contributes
        // no constructor template, so no instance is ever named through its
        // entry; this pre-scan interns nothing for it and leaves the refusal
        // to the ordinary construct judgment, which is where the rule sites
        // its hard error.
        if self.types.is_opaque_struct_declaration(declaration)? {
            return Ok(());
        }
        // [FORM-8] a construct whose field operands determine a region
        // parameter does not write it, so this pre-scan cannot read the
        // instance off the written list: it is formed while the operands are
        // checked, and interned then through the deferred-nominal route.
        if self
            .types
            .constructor_shape(declaration)?
            .is_some_and(|site| site.shape.determining_field.iter().any(Option::is_some))
        {
            return Ok(());
        }
        let constructor = *self
            .types
            .constructor_templates_by_declaration
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let template_index = match constructor {
            ConstructorTemplate::Struct { template }
            | ConstructorTemplate::Enum { template, .. } => template,
        };
        let template = self
            .types
            .nominal_templates
            .get(template_index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let substitution = self.nominal_generic_substitution(
            check_context,
            node,
            &template.generic_parameters,
            &template.region_parameters,
            caller,
        )?;
        self.ensure_source_nominal_instance(check_context, template_index, substitution)?;
        Ok(())
    }

    fn ensure_implicit_prelude_nominals(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
        skip_postconditions: bool,
    ) -> Result<(), CheckStop> {
        // A `propagate_let_rhs` needed its operand's `Result` instance
        // interned from the let's written annotation. [TYPE-5] deletes that
        // annotation and [ERR-3] derives the binder from the operand's own
        // Ok payload instead, so the instance is the callee's and its
        // signature already interned it.

        for call in self
            .types
            .declarations
            .tree
            .descendants_with(node, Production::Call)?
        {
            if skip_postconditions && self.types.declarations.node_is_inside_postcondition(call)? {
                continue;
            }
            let callee = self
                .types
                .declarations
                .tree
                .first_child_with(call, Production::Callee)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            let spelling = self.types.declarations.tree.direct_spelling(callee)?;
            if spelling == b"cvt.checked" {
                self.ensure_conversion_result(check_context, call, substitution)?;
                continue;
            }
            let error = if matches!(
                spelling.as_slice(),
                b"iadd.checked"
                    | b"isub.checked"
                    | b"imul.checked"
                    | b"iabs.checked"
                    | b"ineg.checked"
            ) {
                Some(PreludeType::Overflow)
            } else if matches!(spelling.as_slice(), b"idiv.checked" | b"irem.checked") {
                Some(PreludeType::DivError)
            } else {
                None
            };
            let Some(error) = error else {
                continue;
            };
            let Some(targs) = self.types.declarations.tree.argument_list(call)? else {
                continue;
            };
            let arguments = self
                .types
                .declarations
                .tree
                .children_with(targs, Production::Targ)?;
            let [argument] = arguments.as_slice() else {
                continue;
            };
            let Some(ty_node) = self
                .types
                .declarations
                .tree
                .first_child_with(*argument, Production::Type)?
            else {
                continue;
            };
            let operand = self.parse_type_with(check_context, ty_node, substitution)?;
            if !matches!(
                operand,
                CheckedType::Integer(_) | CheckedType::GenericInt(_)
            ) {
                continue;
            }
            let error = CheckedType::Nominal(self.types.prelude_nominal(error)?);
            self.types
                .intern_prelude_nominal(PreludeType::Result(operand, error))?;
        }
        Ok(())
    }

    fn ensure_conversion_result(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        let Some(targs) = self.types.declarations.tree.argument_list(node)? else {
            return Ok(());
        };
        let arguments = self
            .types
            .declarations
            .tree
            .children_with(targs, Production::Targ)?;
        let [source_argument, destination_argument] = arguments.as_slice() else {
            return Ok(());
        };
        let (Some(source_node), Some(destination_node)) = (
            self.types
                .declarations
                .tree
                .first_child_with(*source_argument, Production::Type)?,
            self.types
                .declarations
                .tree
                .first_child_with(*destination_argument, Production::Type)?,
        ) else {
            return Ok(());
        };
        let (source, destination) = (
            self.parse_type_with(check_context, source_node, substitution)?,
            self.parse_type_with(check_context, destination_node, substitution)?,
        );
        let (Some(_), Some(destination)) = (
            CheckedNumericType::from_type(source),
            CheckedNumericType::from_type(destination),
        ) else {
            return Ok(());
        };
        let error = CheckedType::Nominal(self.types.prelude_nominal(PreludeType::NarrowError)?);
        self.types
            .intern_prelude_nominal(PreludeType::Result(destination.ty(), error))?;
        Ok(())
    }

    pub(super) fn ensure_source_nominal_instance(
        &mut self,
        check_context: &CheckContext<'_>,
        template_index: usize,
        substitution: GenericSubstitution,
    ) -> Result<NominalId, CheckStop> {
        let id = self
            .types
            .declare_source_nominal_instance(template_index, substitution)?;
        self.complete_source_nominal_instance(check_context, id)?;
        Ok(id)
    }

    fn complete_pending_source_nominals(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let mut index = 0_usize;
        while index < self.types.view.nominals.len() {
            let id = self.types.view.nominals[index];
            if self
                .types
                .source_nominal_instances
                .get(id.0 as usize)
                .is_some_and(Option::is_some)
            {
                self.complete_source_nominal_instance(check_context, id)?;
            }
            index = index
                .checked_add(1)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        }
        self.validate_object_instances(check_context)
    }

    /// [SHARE-1] the judgments of a frozen object's value and of a linear
    /// state, over every instance of the selected view interned so far. Each
    /// pass that may intern an instance runs them: the function pre-scans,
    /// and a `Box` field's referent while the struct that holds the field is
    /// still being completed. An instance accepted once every nominal it
    /// reaches is complete is kept and not judged again, since nothing either
    /// judgment reads of it can change; any other is judged at each pass.
    fn validate_object_instances(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        // A newly declared head may become a handle when it completes.
        // Keep it in its original position across view changes and retain
        // shared handles even after acceptance for postcondition contexts.
        let types = &mut self.types;
        types.view.object_candidates.retain(|id| {
            #[cfg(test)]
            super::instance_work::add(|c| c.objects += 1);
            let index = id.0 as usize;
            types.nominal_states[index] != 2
                || match types.nominals[index].kind {
                    CheckedNominalKind::Shared {
                        shape: CheckedShared::Object,
                        ..
                    } => true,
                    CheckedNominalKind::Box { content, .. } => {
                        content.is_frozen() && !types.accepted_object_instances.contains(id)
                    }
                    _ => false,
                }
        });
        self.validate_frozen_instances()?;
        self.validate_shared_instances(check_context)
    }

    /// [SHARE-1] an object whose state is linear holds no handle to itself:
    /// each such state type, followed through the state behind every handle
    /// it holds, has no part that is its own handle type, since a handle the
    /// object held would keep its count from reaching the last
    /// `shared_close`.
    ///
    /// Inside a postcondition's context a type parameter's bound is looked up
    /// through that postcondition's own record, so the judgment there neither
    /// takes a kept acceptance nor keeps one.
    fn validate_shared_instances(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let keeps = check_context.active_postcondition.is_none();
        let mut accepted = Vec::new();
        for id in &self.types.view.object_candidates {
            #[cfg(test)]
            super::instance_work::add(|c| c.objects += 1);
            let CheckedNominalKind::Shared {
                state,
                shape: CheckedShared::Object,
            } = self.types.nominal(*id)?.kind
            else {
                continue;
            };
            if keeps && self.types.accepted_object_instances.contains(id) {
                continue;
            }
            #[cfg(test)]
            judged::record(*id, self.types)?;
            // [PROV-6] a type parameter written with no bound is linear at
            // the symbolic instance its function is checked at.
            let part =
                if self.types.linearity_class(check_context, state)? == LinearityClass::Linear {
                    self.types.first_own_handle_part(state, *id)?
                } else {
                    None
                };
            let Some(part) = part else {
                if keeps && self.types.reaches_only_complete_nominals(state)? {
                    accepted.push(*id);
                }
                continue;
            };
            let (template, substitution) = self.types.source_nominal_instances[id.0 as usize]
                .as_ref()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let template = &self.types.nominal_templates[*template];
            let key = template
                .generic_parameters
                .first()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
                .key();
            let site = self
                .types
                .behavior_binding_site(template.node, key, substitution)?;
            let handle = self.types.checked_type_name(CheckedType::Nominal(*id))?;
            return self.types.declarations.issue_node(
                SemanticRule::Share1,
                site,
                SemanticIssueKind::SharedStateHoldsOwnHandle {
                    mechanical_fix: format!(
                        "keep `{part}` out of the state: hold the `{handle}` outside the object, or give the inner object a state type of its own"
                    ),
                    part,
                    handle,
                },
            );
        }
        self.types.accepted_object_instances.extend(accepted);
        Ok(())
    }

    /// [SHARE-1] a frozen object's content has no part that changes; the
    /// judgment reads no context.
    fn validate_frozen_instances(&mut self) -> Result<(), CheckStop> {
        let mut accepted = Vec::new();
        for id in &self.types.view.object_candidates {
            #[cfg(test)]
            super::instance_work::add(|c| c.objects += 1);
            let CheckedNominalKind::Box { content, .. } = self.types.nominal(*id)?.kind else {
                continue;
            };
            if !content.is_frozen() {
                continue;
            }
            let referent = content.read();
            if self.types.accepted_object_instances.contains(id) {
                continue;
            }
            #[cfg(test)]
            judged::record(*id, self.types)?;
            let (template, substitution) = self.types.source_nominal_instances[id.0 as usize]
                .as_ref()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let template = &self.types.nominal_templates[*template];
            let key = template
                .generic_parameters
                .first()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
                .key();
            let site = self
                .types
                .behavior_binding_site(template.node, key, substitution)?;
            self.types.reject_frozen_part(site, referent)?;
            if self.types.reaches_only_complete_nominals(referent)? {
                accepted.push(*id);
            }
        }
        self.types.accepted_object_instances.extend(accepted);
        Ok(())
    }

    fn validate_nominal_templates(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let checkpoint = self.types.view.clone();
        for template_index in 0..self.types.nominal_templates.len() {
            let parameters = self.types.nominal_templates[template_index]
                .generic_parameters
                .clone();
            let region_parameters = self.types.nominal_templates[template_index]
                .region_parameters
                .clone();
            if parameters.is_empty() && region_parameters.is_empty() {
                continue;
            }
            let substitution =
                Checker::symbolic_nominal_substitution(&parameters, &region_parameters)?;
            let id =
                self.ensure_source_nominal_instance(check_context, template_index, substitution)?;
            // [FORM-8] the one place a declaration's fields can be read
            // against its own region parameters: this instance carries each
            // region parameter as its own argument, so a field type naming
            // one is visibly that parameter and not some caller's actual.
            if !region_parameters.is_empty() {
                let constructors =
                    self.types
                        .constructor_shapes(check_context, id, &region_parameters)?;
                self.types
                    .nominal_templates
                    .get_mut(template_index)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .constructors = constructors;
            }
        }
        self.types.reject_recursive_nominal_layouts(check_context)?;
        self.types.select_view(checkpoint);
        Ok(())
    }

    /// The instance one `construct` names, at the regions its own field
    /// operands determined and the ones it wrote [FORM-8, TYPE-5].
    ///
    /// No position of the writer's text need spell that instance — a
    /// construct whose every region parameter a field determines writes no
    /// region argument at all — so the interning pass cannot have found it,
    /// so the body interns the selected instance as soon as it is known.
    pub(super) fn constructed_nominal(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        site: &super::ConstructorSite,
        determined: &[(crate::DeclarationId, crate::DeclarationId)],
        caller: &GenericSubstitution,
    ) -> Result<NominalId, CheckStop> {
        let substitution = self.nominal_generic_substitution_with(
            check_context,
            node,
            &site.generic_parameters,
            &site.region_parameters,
            determined,
            caller,
        )?;
        let declaration = self
            .types
            .nominal_templates
            .get(site.template)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .declaration;
        if let Some(existing) = self
            .types
            .source_nominal_instance(declaration, &substitution)
        {
            self.types.activate_nominal(existing)?;
            self.complete_source_nominal_instance(check_context, existing)?;
            return Ok(existing);
        }
        self.ensure_source_nominal_instance(check_context, site.template, substitution)
    }

    fn complete_source_nominal_instance(
        &mut self,
        check_context: &CheckContext<'_>,
        id: NominalId,
    ) -> Result<(), CheckStop> {
        match self
            .types
            .nominal_states
            .get(id.0 as usize)
            .copied()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
        {
            2 => return self.types.activate_nominal_fields(id),
            1 => return Ok(()),
            0 => {}
            _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
        }
        self.types.nominal_states[id.0 as usize] = 1;
        #[cfg(test)]
        super::generics::count_instance();
        let (template_index, substitution) = self
            .types
            .source_nominal_instances
            .get(id.0 as usize)
            .and_then(Clone::clone)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let template = self
            .types
            .nominal_templates
            .get(template_index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let kind = (|| {
            Ok(match template.role {
                DeclarationRole::Struct
                    if template.name == "DecisionCell"
                        && self
                            .types
                            .declarations
                            .is_prelude_opaque_declaration(template.node)? =>
                {
                    CheckedNominalKind::Shared {
                        state: CheckedType::Integer(IntegerType::U32),
                        shape: CheckedShared::Object,
                    }
                }
                DeclarationRole::Struct
                    if template.name == "Frozen"
                        && self
                            .types
                            .declarations
                            .is_prelude_opaque_declaration(template.node)? =>
                {
                    CheckedNominalKind::Box {
                        content: CellContent::frozen(
                            substitution
                                .first_type_argument()
                                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                        ),
                        region: None,
                    }
                }
                DeclarationRole::Struct
                    if matches!(
                        template.name.as_str(),
                        "Shared" | "SharedRead" | "ConcurrentHashMap"
                    ) && self
                        .types
                        .declarations
                        .is_prelude_opaque_declaration(template.node)? =>
                {
                    let state = substitution
                        .first_type_argument()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let shape = if matches!(template.name.as_str(), "Shared" | "SharedRead") {
                        CheckedShared::Object
                    } else {
                        // A table's entries are the prelude's `Option<V>`.
                        let entry = CheckedType::Nominal(
                            self.types
                                .intern_prelude_nominal(PreludeType::Option(state))?,
                        );
                        CheckedShared::Map { entry }
                    };
                    CheckedNominalKind::Shared { state, shape }
                }
                DeclarationRole::Struct
                    if self
                        .types
                        .declarations
                        .is_opaque_declaration(template.node)?
                        && self
                            .types
                            .declarations
                            .tree
                            .children_with(template.node, Production::Field)?
                            .is_empty() =>
                {
                    CheckedNominalKind::Opaque
                }
                DeclarationRole::Struct => CheckedNominalKind::Struct {
                    fields: self.parse_struct_fields(
                        check_context,
                        template.node,
                        &substitution,
                    )?,
                },
                DeclarationRole::Enum => CheckedNominalKind::Enum {
                    variants: self.parse_enum_variants(
                        check_context,
                        template.node,
                        &substitution,
                    )?,
                },
                _ => return Err(CheckStop::from(SemanticCompilerFailure::InvalidResolution)),
            })
        })();
        let kind = match kind {
            Ok(kind) => kind,
            Err(stop) => {
                self.types.nominal_states[id.0 as usize] = 0;
                return Err(stop);
            }
        };
        self.types
            .nominals
            .get_mut(id.0 as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .kind = kind;
        self.types.nominal_table_changed();
        self.types.nominal_states[id.0 as usize] = 2;
        Ok(())
    }

    fn parse_struct_fields(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<Vec<CheckedField>, CheckStop> {
        let nodes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Field)?;
        let mut seen = HashSet::with_capacity(nodes.len());
        let mut fields = Vec::with_capacity(nodes.len());
        for field in nodes {
            let declaration = self
                .types
                .declarations
                .dependent_declaration_at(field, DependentDeclarationRole::Field)?;
            let name = declaration.spelling().to_owned();
            if !seen.insert(name.clone()) {
                return self.types.declarations.issue_node(
                    SemanticRule::Type6,
                    field,
                    SemanticIssueKind::DuplicateFieldLabel { label: name },
                );
            }
            let ty = self
                .types
                .declarations
                .tree
                .first_child_with(field, Production::Type)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            self.ensure_nominal_type(check_context, ty, substitution)?;
            let parsed = self.parse_type_with(check_context, ty, substitution)?;
            self.types.reject_placement(
                ty,
                parsed,
                super::types::Placement::Value,
                substitution,
            )?;
            // [TYPE-2, GRAM-2] `field := "readonly"? IDENT ":" type ";"`: the
            // written modifier is what makes the field unassignable.
            let readonly = self
                .types
                .declarations
                .tree
                .direct_token_with(
                    field,
                    TerminalPredicate::Fixed(crate::FixedTerminal::Readonly),
                )?
                .is_some();
            fields.push(CheckedField {
                name,
                ty: parsed,
                readonly,
            });
        }
        Ok(fields)
    }

    fn parse_enum_variants(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        substitution: &GenericSubstitution,
    ) -> Result<Vec<CheckedVariant>, CheckStop> {
        let nodes = self
            .types
            .declarations
            .tree
            .children_with(node, Production::Variant)?;
        let mut variants = Vec::with_capacity(nodes.len());
        for variant_node in nodes {
            let declaration = self
                .types
                .declarations
                .declaration_at(variant_node, DeclarationRole::Variant)?;
            let declaration_id = declaration.id();
            let name = declaration.spelling().to_owned();
            let tag = u32::try_from(variants.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            let mut fields = Vec::new();
            let mut seen = HashSet::new();
            if let Some(list) = self
                .types
                .declarations
                .tree
                .first_child_with(variant_node, Production::VfieldList)?
            {
                for field in self
                    .types
                    .declarations
                    .tree
                    .children_with(list, Production::Vfield)?
                {
                    let declaration = self
                        .types
                        .declarations
                        .dependent_declaration_at(field, DependentDeclarationRole::VariantField)?;
                    let field_name = declaration.spelling().to_owned();
                    if !seen.insert(field_name.clone()) {
                        return self.types.declarations.issue_node(
                            SemanticRule::Type6,
                            field,
                            SemanticIssueKind::DuplicateFieldLabel { label: field_name },
                        );
                    }
                    let ty = self
                        .types
                        .declarations
                        .tree
                        .first_child_with(field, Production::Type)?
                        .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                    self.ensure_nominal_type(check_context, ty, substitution)?;
                    let parsed = self.parse_type_with(check_context, ty, substitution)?;
                    self.types.reject_placement(
                        ty,
                        parsed,
                        super::types::Placement::Value,
                        substitution,
                    )?;
                    // [GRAM-2] a `vfield` carries no modifier: `readonly` is
                    // a `field` alternative and an enum payload has none.
                    fields.push(CheckedField {
                        name: field_name,
                        ty: parsed,
                        readonly: false,
                    });
                }
            }
            variants.push(CheckedVariant {
                name,
                constructor: CheckedConstructor::Source(declaration_id),
                tag,
                fields,
            });
        }
        Ok(variants)
    }

    /// The actual one formal region of a call denotes, or the region itself
    /// when this call substitutes nothing for it [FORM-8].
    pub(super) fn substituted_region(
        regions: &[(crate::DeclarationId, crate::DeclarationId)],
        region: crate::DeclarationId,
    ) -> crate::DeclarationId {
        regions
            .iter()
            .find_map(|(formal, actual)| (*formal == region).then_some(*actual))
            .unwrap_or(region)
    }

    /// One checked type with each formal region replaced by the actual a call
    /// determined for it [FN-2, FORM-8, PROV-1].
    ///
    /// A call's region arguments are fixed by its operands and by the `::`
    /// members [FORM-8] leaves it to write, and [FN-2] substitutes them into
    /// every position of the callee's signature — a result position exactly as
    /// much as a parameter position. Two calls of one declaration at two
    /// stores therefore hand back two types, which is what [PROV-1]'s
    /// invariant store region means where the value is produced rather than
    /// consumed.
    ///
    /// The walk is structural and closed over the checked type domain, so a
    /// region is reached wherever it occurs: under `Option` and `Result`, in
    /// a source nominal's own instance and in that instance's type arguments,
    /// in a run's element position, and in the compiler-owned result-list
    /// nominal a multi-result callable hands back [REL-3]. A run's release
    /// class is a function of its region's declaration [PROV-6], so it is
    /// re-read from the substituted region rather than carried across.
    ///
    /// An instance the substitution names may exist nowhere in the caller's
    /// written text — no position of `let held = make(store: &uniq one);`
    /// spells the result's type — so a miss is the ordinary deferred-nominal
    /// report the driver repairs, exactly as a derived `box<T>` is.
    pub(super) fn substitute_type_regions(
        &mut self,
        check_context: &CheckContext<'_>,
        ty: CheckedType,
        regions: &[(crate::DeclarationId, crate::DeclarationId)],
    ) -> Result<CheckedType, CheckStop> {
        if regions.is_empty() {
            return Ok(ty);
        }
        Ok(match ty {
            CheckedType::Unit
            | CheckedType::Bool
            | CheckedType::Integer(_)
            | CheckedType::Float(_)
            | CheckedType::Generic(_)
            | CheckedType::GenericInt(_)
            | CheckedType::GenericFloat(_) => ty,
            CheckedType::Nominal(id) => {
                self.substitute_nominal_regions(check_context, id, regions)?
            }
            CheckedType::Array { element, length } => CheckedType::Array {
                element: self.substitute_element_regions(check_context, element, regions)?,
                length,
            },
            CheckedType::Buffer { element } => CheckedType::Buffer {
                element: self.substitute_element_regions(check_context, element, regions)?,
            },
            CheckedType::Segments { element } => CheckedType::Segments {
                element: self.substitute_element_regions(check_context, element, regions)?,
            },
            CheckedType::Entries { element } => CheckedType::Entries {
                element: self.substitute_element_regions(check_context, element, regions)?,
            },
            CheckedType::KeySet => ty,
            CheckedType::Window {
                shape,
                element,
                capacity,
            } => CheckedType::Window {
                shape,
                element: self.substitute_element_regions(check_context, element, regions)?,
                capacity,
            },
        })
    }

    /// One slot's content with the same substitution [BLK-1].
    fn substitute_element_regions(
        &mut self,
        check_context: &CheckContext<'_>,
        element: CheckedElement,
        regions: &[(crate::DeclarationId, crate::DeclarationId)],
    ) -> Result<CheckedElement, CheckStop> {
        let ty = self.substitute_type_regions(
            check_context,
            self.types.element_type(element)?,
            regions,
        )?;
        self.types.intern_element(ty)
    }

    /// One nominal instance with the same substitution, reported as a
    /// deferred nominal when the instance it names is not interned yet.
    fn substitute_nominal_regions(
        &mut self,
        check_context: &CheckContext<'_>,
        id: NominalId,
        regions: &[(crate::DeclarationId, crate::DeclarationId)],
    ) -> Result<CheckedType, CheckStop> {
        if let Some(prelude) = self.types.prelude_type(id) {
            let substituted =
                match prelude {
                    PreludeType::Option(value) => PreludeType::Option(
                        self.substitute_type_regions(check_context, value, regions)?,
                    ),
                    PreludeType::Result(ok, error) => PreludeType::Result(
                        self.substitute_type_regions(check_context, ok, regions)?,
                        self.substitute_type_regions(check_context, error, regions)?,
                    ),
                    PreludeType::Overflow
                    | PreludeType::DivError
                    | PreludeType::NarrowError
                    | PreludeType::ScanStep
                    | PreludeType::DecisionState => prelude,
                };
            if substituted == prelude {
                return Ok(CheckedType::Nominal(id));
            }
            return Ok(CheckedType::Nominal(
                self.types.prelude_nominal(substituted)?,
            ));
        }
        if let Some((template, instance)) = self
            .types
            .source_nominal_instance_entry(id)?
            .map(|(template, instance)| (template, instance.clone()))
        {
            let mut done = HashMap::new();
            let mut changed = false;
            let mut bindings = Vec::with_capacity(instance.entries().len());
            for (declaration, argument) in instance.entries() {
                bindings.push((
                    *declaration,
                    match argument {
                        super::generics::GenericArgument::Type(ty) => {
                            let substituted =
                                self.substitute_type_regions(check_context, *ty, regions)?;
                            changed |= substituted != *ty;
                            super::generics::GenericArgument::Type(substituted)
                        }
                        super::generics::GenericArgument::Const(value) => {
                            super::generics::GenericArgument::Const(*value)
                        }
                        super::generics::GenericArgument::Function(value) => {
                            let substituted = self.substitute_function_argument_regions(
                                check_context,
                                *value,
                                regions,
                                &mut done,
                            )?;
                            changed |= substituted != *value;
                            super::generics::GenericArgument::Function(substituted)
                        }
                    },
                ));
            }
            let mut axis = Vec::with_capacity(instance.region_arguments().len());
            for (formal, actual) in instance.region_arguments() {
                let substituted = Checker::substituted_region(regions, *actual);
                changed |= substituted != *actual;
                axis.push((*formal, substituted));
            }
            if !changed {
                return Ok(CheckedType::Nominal(id));
            }
            let target = GenericSubstitution::from_bindings(bindings)?.with_regions(axis);
            let declaration = self
                .types
                .nominal_templates
                .get(template)
                .cloned()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?
                .declaration;
            if let Some(existing) = self.types.source_nominal_instance(declaration, &target) {
                return Ok(CheckedType::Nominal(existing));
            }
            return self
                .ensure_source_nominal_instance(check_context, template, target)
                .map(CheckedType::Nominal);
        }
        if let Some((results, _)) = self
            .types
            .result_list_nominals
            .iter()
            .find(|(_, candidate)| **candidate == id)
            .map(|(results, id)| (results.clone(), *id))
        {
            let mut changed = false;
            let mut substituted = Vec::with_capacity(results.len());
            for (name, ty) in &results {
                let ordinal = self.substitute_type_regions(check_context, *ty, regions)?;
                changed |= ordinal != *ty;
                substituted.push((name.clone(), ordinal));
            }
            if !changed {
                return Ok(CheckedType::Nominal(id));
            }
            return self
                .types
                .intern_result_list_nominal(&substituted)
                .map(CheckedType::Nominal);
        }
        match self.types.nominal(id)?.kind {
            CheckedNominalKind::Box { content, .. } => {
                let substituted =
                    self.substitute_type_regions(check_context, content.read(), regions)?;
                if substituted == content.read() {
                    return Ok(CheckedType::Nominal(id));
                }
                self.types
                    .intern_box_nominal(substituted)
                    .map(CheckedType::Nominal)
            }
            CheckedNominalKind::Struct { .. }
            | CheckedNominalKind::Enum { .. }
            | CheckedNominalKind::Opaque
            | CheckedNominalKind::Shared { .. } => Ok(CheckedType::Nominal(id)),
        }
    }

    fn queue_region_blind_fields(
        left: &[CheckedField],
        right: &[CheckedField],
        pending: &mut Vec<(CheckedType, CheckedType)>,
    ) -> bool {
        if left.len() != right.len() {
            return false;
        }
        for (left, right) in left.iter().zip(right) {
            if left.name != right.name {
                return false;
            }
            pending.push((left.ty, right.ty));
        }
        true
    }

    pub(super) fn source_constructor(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        declaration: crate::DeclarationId,
        caller: &GenericSubstitution,
    ) -> Result<super::Constructor, CheckStop> {
        let constructor = *self
            .types
            .constructor_templates_by_declaration
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let template_index = match constructor {
            ConstructorTemplate::Struct { template }
            | ConstructorTemplate::Enum { template, .. } => template,
        };
        let template = self
            .types
            .nominal_templates
            .get(template_index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let substitution = self.nominal_generic_substitution(
            check_context,
            node,
            &template.generic_parameters,
            &template.region_parameters,
            caller,
        )?;
        let nominal = self
            .types
            .source_nominal_instance(template.declaration, &substitution)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(match constructor {
            ConstructorTemplate::Struct { .. } => super::Constructor::Struct(nominal),
            ConstructorTemplate::Enum { variant, .. } => {
                super::Constructor::Enum { nominal, variant }
            }
        })
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// Whether `node` is an opaque struct the prelude declares [PRE-1].
    pub(super) fn is_prelude_opaque_declaration(&self, node: NodeId) -> Result<bool, CheckStop> {
        let source = self.tree.coordinate(node)?.source();
        Ok(self
            .resolved
            .syntax()
            .classified_bundle()
            .source_bundle()
            .file(source)
            .is_some_and(|file| file.prelude() == Some(crate::source::PreludeSource::Opaque)))
    }

    /// [TYPE-2] whether this `struct_decl` carries the `opaque` modifier.
    ///
    /// The modifier is a written one, and [GRAM-2] admits it on a source
    /// `struct_decl` exactly as on the prelude's own opaque structs, so the
    /// written token decides it first. The prelude-file test stays beside it
    /// because the prelude's opaque declarations are read through a record
    /// reader that fixes the modifier by its phase rather than by a token.
    fn is_opaque_declaration(&self, node: NodeId) -> Result<bool, CheckStop> {
        if self
            .tree
            .direct_token_with(node, TerminalPredicate::Fixed(crate::FixedTerminal::Opaque))?
            .is_some()
        {
            return Ok(true);
        }
        self.is_prelude_opaque_declaration(node)
    }
    fn nominal_type_descendants(&self, node: NodeId) -> Result<Vec<NodeId>, CheckStop> {
        let mut nested = self.tree.descendants_with(node, Production::Type)?;
        let mut uses = Vec::with_capacity(nested.len());
        for ty in nested {
            if self
                .optional_declaration_at(ty, DeclarationRole::GenericType)?
                .is_none()
            {
                uses.push(ty);
            }
        }
        nested = uses;
        nested.sort_by(|left, right| {
            let left_depth = self.tree.depth(*left);
            let right_depth = self.tree.depth(*right);
            right_depth
                .cmp(&left_depth)
                .then(left.index().cmp(&right.index()))
        });
        Ok(nested)
    }
}

impl<'unit> TypeContext<'unit> {
    /// [TYPE-6] whether this nominal is an instance of that source
    /// declaration.
    pub(super) fn nominal_instantiates(
        &self,
        nominal: crate::NominalId,
        declaration: crate::DeclarationId,
    ) -> Result<bool, CheckStop> {
        let Some(template) = self.nominal_templates_by_declaration.get(&declaration) else {
            return Ok(false);
        };
        Ok(self
            .source_nominal_instances
            .get(nominal.0 as usize)
            .and_then(|entry| entry.as_ref())
            .is_some_and(|(index, _)| index == template))
    }
    /// The constructor shape one `construct` names, when its declaration
    /// carries `region_params` [FORM-8]; `None` for every declaration that
    /// does not, where a construct writes no region argument at all and the
    /// instance is formed from the written list alone.
    pub(super) fn constructor_shape(
        &self,
        declaration: crate::DeclarationId,
    ) -> Result<Option<super::ConstructorSite>, CheckStop> {
        let constructor = *self
            .constructor_templates_by_declaration
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let (template_index, variant) = match constructor {
            ConstructorTemplate::Struct { template } => (template, None),
            ConstructorTemplate::Enum { template, variant } => (template, Some(variant)),
        };
        let template = self
            .nominal_templates
            .get(template_index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let Some(shape) = template
            .constructors
            .get(variant.unwrap_or(0) as usize)
            .cloned()
        else {
            return Ok(None);
        };
        Ok(Some(super::ConstructorSite {
            template: template_index,
            variant,
            generic_parameters: template.generic_parameters.clone(),
            region_parameters: template.region_parameters.clone(),
            shape,
        }))
    }
    /// Only the name graph is needed for bucketing. Arguments precede
    /// their applications, even where a field points back to its owner.
    /// Equal buckets still need the complete field and release comparison.
    fn family_bucket(&self, id: NominalId, earlier: &[u64]) -> Result<u64, CheckStop> {
        use super::generics::GenericArgument;
        use std::hash::{DefaultHasher, Hash, Hasher};

        let mut hash = DefaultHasher::new();
        let child = |ty: CheckedType, hash: &mut DefaultHasher| -> Result<(), CheckStop> {
            std::mem::discriminant(&ty).hash(hash);
            match ty {
                CheckedType::Nominal(id) => earlier
                    .get(id.0 as usize)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .hash(hash),
                // Their element ids can differ within a physical family.
                CheckedType::Array { .. }
                | CheckedType::Buffer { .. }
                | CheckedType::Window { .. }
                | CheckedType::Segments { .. } => {}
                _ => ty.hash(hash),
            }
            Ok(())
        };
        if let CheckedNominalKind::Box { content, .. } = self.nominal(id)?.kind {
            // Owned and frozen cells can share a physical family.
            0_u8.hash(&mut hash);
            child(content.read(), &mut hash)?;
        } else if let Some((template, substitution)) = self.source_nominal_instance_entry(id)? {
            1_u8.hash(&mut hash);
            template.hash(&mut hash);
            for (key, argument) in substitution.entries() {
                key.hash(&mut hash);
                match argument {
                    GenericArgument::Type(ty) => child(*ty, &mut hash)?,
                    _ => argument.hash(&mut hash),
                }
            }
        } else if let Some(prelude) = self.prelude_type(id) {
            2_u8.hash(&mut hash);
            std::mem::discriminant(&prelude).hash(&mut hash);
            match prelude {
                PreludeType::Option(value) => child(value, &mut hash)?,
                PreludeType::Result(ok, error) => {
                    child(ok, &mut hash)?;
                    child(error, &mut hash)?;
                }
                _ => {}
            }
        } else {
            3_u8.hash(&mut hash);
            self.result_list_ordinal_names(id).hash(&mut hash);
        }
        Ok(hash.finish())
    }

    /// Select the earliest physical match and the earliest match that
    /// also shares all release actions. Hash iteration never orders ids.
    pub(super) fn nominal_aliases(&self) -> Result<(Vec<NominalId>, Vec<NominalId>), CheckStop> {
        let mut buckets = HashMap::<u64, Vec<NominalId>>::new();
        let mut keys = Vec::with_capacity(self.nominals.len());
        let mut lowering = Vec::with_capacity(self.nominals.len());
        let mut physical = Vec::with_capacity(self.nominals.len());
        for nominal in &self.nominals {
            let id = nominal.id;
            let key = self.family_bucket(id, &keys)?;
            keys.push(key);
            let candidates = buckets.entry(key).or_default();
            let mut first = None;
            let mut exact = id;
            #[cfg(test)]
            super::instance_work::add(|c| c.buckets += 1);
            for &candidate in candidates.iter() {
                #[cfg(test)]
                super::instance_work::add(|c| c.pairs += 1);
                match self.nominal_family(id, candidate)? {
                    Family::Different => continue,
                    Family::Physical => {
                        first.get_or_insert(candidate);
                    }
                    Family::Both => {
                        exact = candidate;
                        break;
                    }
                }
            }
            lowering.push(exact);
            physical.push(first.unwrap_or(exact));
            candidates.push(id);
        }
        Ok((lowering, physical))
    }

    fn nominal_family(&self, left: NominalId, right: NominalId) -> Result<Family, CheckStop> {
        let mut family = Family::Both;
        // Every obligation is a pair of nodes in the finite checked type
        // graph. Visit each pair once, including recursive boxes, and finish
        // every reachable obligation. Neither depth nor traversal order can
        // turn two members of one family into unrelated representations.
        let mut pending = vec![(CheckedType::Nominal(left), CheckedType::Nominal(right))];
        let mut visited = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            #[cfg(test)]
            super::instance_work::add(|c| c.shapes += 1);
            if left == right || !visited.insert((left, right)) {
                continue;
            }
            let same = match (left, right) {
                (CheckedType::Nominal(left), CheckedType::Nominal(right)) => self
                    .nominals_have_same_region_erased_shape(
                        left,
                        right,
                        &mut family,
                        &mut pending,
                    )?,
                (
                    CheckedType::Window {
                        shape: left_shape,
                        element: left,
                        capacity: left_capacity,
                    },
                    CheckedType::Window {
                        shape: right_shape,
                        element: right,
                        capacity: right_capacity,
                    },
                ) => {
                    pending.push((self.element_type(left)?, self.element_type(right)?));
                    left_shape == right_shape && left_capacity == right_capacity
                }
                (
                    CheckedType::Array {
                        element: left,
                        length: left_length,
                    },
                    CheckedType::Array {
                        element: right,
                        length: right_length,
                    },
                ) => {
                    pending.push((self.element_type(left)?, self.element_type(right)?));
                    left_length == right_length
                }
                (CheckedType::Buffer { element: left }, CheckedType::Buffer { element: right })
                | (
                    CheckedType::Segments { element: left },
                    CheckedType::Segments { element: right },
                ) => {
                    pending.push((self.element_type(left)?, self.element_type(right)?));
                    true
                }
                _ => false,
            };
            if !same {
                return Ok(Family::Different);
            }
        }
        Ok(family)
    }
    fn nominals_have_same_region_erased_shape(
        &self,
        left: NominalId,
        right: NominalId,
        family: &mut Family,
        pending: &mut Vec<(CheckedType, CheckedType)>,
    ) -> Result<bool, CheckStop> {
        // Box content lives in the kind, rather than in fields. The ordinary
        // lowering alias retains Box's release action;
        // the physical family defers it to the closed release environment.
        match (&self.nominal(left)?.kind, &self.nominal(right)?.kind) {
            (
                CheckedNominalKind::Box { content: left, .. },
                CheckedNominalKind::Box { content: right, .. },
            ) => {
                pending.push((left.read(), right.read()));
                if left.release() != right.release() {
                    *family = Family::Physical;
                }
                return Ok(true);
            }
            (CheckedNominalKind::Box { .. }, _) | (_, CheckedNominalKind::Box { .. }) => {
                return Ok(false);
            }
            _ => {}
        }
        if !self.nominal_names_are_region_blind_equal(left, right, pending)? {
            return Ok(false);
        }
        let (left_nominal, right_nominal) = (self.nominal(left)?, self.nominal(right)?);
        if left_nominal.linear != right_nominal.linear
            || left_nominal.nocopy != right_nominal.nocopy
        {
            return Ok(false);
        }
        match (&left_nominal.kind, &right_nominal.kind) {
            (
                CheckedNominalKind::Struct { fields: left },
                CheckedNominalKind::Struct { fields: right },
            ) => Ok(Checker::queue_region_blind_fields(left, right, pending)),
            (
                CheckedNominalKind::Enum { variants: left },
                CheckedNominalKind::Enum { variants: right },
            ) => {
                if left.len() != right.len() {
                    return Ok(false);
                }
                for (left, right) in left.iter().zip(right) {
                    if left.name != right.name
                        || left.tag != right.tag
                        || !Checker::queue_region_blind_fields(&left.fields, &right.fields, pending)
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
    /// Compare identity before content: identical layout never merges two
    /// source declarations, different const arguments, or phantom type
    /// arguments. A type argument may itself contain the only region axis.
    fn nominal_names_are_region_blind_equal(
        &self,
        left: NominalId,
        right: NominalId,
        pending: &mut Vec<(CheckedType, CheckedType)>,
    ) -> Result<bool, CheckStop> {
        let (left_source, right_source) = (
            self.source_nominal_instance_entry(left)?,
            self.source_nominal_instance_entry(right)?,
        );
        if let (Some((left_template, left_instance)), Some((right_template, right_instance))) =
            (left_source, right_source)
        {
            if left_template != right_template
                || left_instance.entries().len() != right_instance.entries().len()
            {
                return Ok(false);
            }
            for ((left_declaration, left_argument), (right_declaration, right_argument)) in
                left_instance.entries().iter().zip(right_instance.entries())
            {
                if left_declaration != right_declaration {
                    return Ok(false);
                }
                use super::generics::GenericArgument;
                match (left_argument, right_argument) {
                    (GenericArgument::Type(left), GenericArgument::Type(right)) => {
                        pending.push((*left, *right));
                    }
                    (GenericArgument::Const(left), GenericArgument::Const(right))
                        if left == right => {}
                    (GenericArgument::Function(left), GenericArgument::Function(right))
                        if left == right => {}
                    _ => return Ok(false),
                }
            }
            return Ok(true);
        }
        if left_source.is_some() || right_source.is_some() {
            return Ok(false);
        }
        let (left_prelude, right_prelude) = (self.prelude_type(left), self.prelude_type(right));
        if let (Some(left), Some(right)) = (left_prelude, right_prelude) {
            return Ok(match (left, right) {
                (PreludeType::Option(left), PreludeType::Option(right)) => {
                    pending.push((left, right));
                    true
                }
                (
                    PreludeType::Result(left_ok, left_error),
                    PreludeType::Result(right_ok, right_error),
                ) => {
                    pending.push((left_ok, right_ok));
                    pending.push((left_error, right_error));
                    true
                }
                (left, right) => left == right,
            });
        }
        if left_prelude.is_some() || right_prelude.is_some() {
            return Ok(false);
        }
        let (left_list, right_list) = (
            self.result_list_ordinal_names(left),
            self.result_list_ordinal_names(right),
        );
        Ok(matches!((left_list, right_list), (Some(left), Some(right)) if left == right))
    }
    /// The ordinal names of a compiler-owned result-list nominal [REL-3],
    /// absent for every nominal that is not one.
    fn result_list_ordinal_names(&self, id: NominalId) -> Option<Vec<String>> {
        self.result_list_nominals
            .iter()
            .find(|(_, candidate)| **candidate == id)
            .map(|(results, _)| results.iter().map(|(name, _)| name.clone()).collect())
    }
    /// The template index and instance arguments of one source nominal, when
    /// it is a source declaration's instance rather than a compiler-owned
    /// nominal [S20].
    pub(super) fn source_nominal_instance_entry(
        &self,
        id: NominalId,
    ) -> Result<Option<(usize, &GenericSubstitution)>, CheckStop> {
        Ok(self
            .source_nominal_instances
            .get(id.0 as usize)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?
            .as_ref()
            .map(|(template, substitution)| (*template, substitution)))
    }
    /// One nominal instance's region axis [S20], absent for every nominal that
    /// is not a source declaration's instance.
    pub(super) fn nominal_region_axis(
        &self,
        id: NominalId,
    ) -> Result<Option<&[(crate::DeclarationId, crate::DeclarationId)]>, CheckStop> {
        Ok(self
            .source_nominal_instance_entry(id)?
            .map(|(_, substitution)| substitution.region_arguments()))
    }
    pub(super) fn source_nominal_instance(
        &self,
        declaration: crate::DeclarationId,
        substitution: &GenericSubstitution,
    ) -> Option<NominalId> {
        let instances = self.nominals_by_declaration.get(&declaration)?;
        #[cfg(test)]
        super::instance_work::add(|c| c.probes += 1);
        instances.by_arguments.get(substitution).copied()
    }
    pub(super) fn declare_nominals(
        &mut self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        let nodes = items
            .iter()
            .copied()
            .filter(|node| {
                self.declarations
                    .tree
                    .production(*node)
                    .is_ok_and(|production| {
                        matches!(production, Production::StructDecl | Production::EnumDecl)
                    })
            })
            .collect::<Vec<_>>();
        for node in nodes {
            self.declare_nominal_template(check_context, node)?;
        }
        for index in 0..self.nominal_templates.len() {
            if self.nominal_templates[index].generic_parameters.is_empty()
                && self.nominal_templates[index].region_parameters.is_empty()
            {
                self.declare_source_nominal_instance(index, GenericSubstitution::default())?;
            }
        }
        Ok(())
    }
    fn declare_nominal_template(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let role = match self.declarations.tree.production(node)? {
            Production::StructDecl => DeclarationRole::Struct,
            Production::EnumDecl => DeclarationRole::Enum,
            _ => return Err(SemanticCompilerFailure::InvalidCanonicalTree.into()),
        };
        let declaration = self.declarations.declaration_at(node, role)?;
        let declaration_id = declaration.id();
        if self
            .nominal_templates_by_declaration
            .contains_key(&declaration_id)
        {
            return Ok(());
        }
        // Parse every source-bearing premise before publishing any table
        // entry, so a tolerant scratch failure is atomic.
        let generic_parameters = self.parse_generic_parameters(check_context, node)?;
        let variants = if role == DeclarationRole::Enum {
            self.declarations
                .tree
                .children_with(node, Production::Variant)?
        } else {
            Vec::new()
        };
        let linear = self.declarations.declaration_is_linear(node)?;
        let nocopy = self.declarations.declaration_is_nocopy(node)?;
        // [GRAM-2] no nominal declares a region parameter in v0.60.
        let region_parameters = Vec::new();
        let template = NominalTemplate {
            declaration: declaration_id,
            node,
            name: declaration.spelling().to_owned(),
            role,
            generic_parameters,
            region_parameters,
            linear,
            nocopy,
            constructors: Vec::new(),
        };
        let template_index = self.nominal_templates.len();
        if self
            .nominal_templates_by_declaration
            .insert(declaration_id, template_index)
            .is_some()
        {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        if role == DeclarationRole::Struct
            && !self.declarations.is_opaque_declaration(node)?
            && self
                .constructor_templates_by_declaration
                .insert(
                    declaration_id,
                    ConstructorTemplate::Struct {
                        template: template_index,
                    },
                )
                .is_some()
        {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        for (variant, variant_node) in variants.into_iter().enumerate() {
            let declaration = self
                .declarations
                .declaration_at(variant_node, DeclarationRole::Variant)?;
            let variant =
                u32::try_from(variant).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            if self
                .constructor_templates_by_declaration
                .insert(
                    declaration.id(),
                    ConstructorTemplate::Enum {
                        template: template_index,
                        variant,
                    },
                )
                .is_some()
            {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            }
        }
        self.nominal_templates.push(template);
        Ok(())
    }
    /// Whether every nominal `ty` reaches is complete: through fields,
    /// variant payloads, a `box` referent, a shared object's state, a shared
    /// map's state and entry, and the element of every storage type. A
    /// complete nominal's kind is never written again and elements and
    /// bounds never change, so a judgment over these parts alone that holds
    /// now holds for good. A struct whose fields are still being formed is
    /// incomplete, and so is one declared and not yet formed.
    pub(super) fn reaches_only_complete_nominals(
        &self,
        ty: CheckedType,
    ) -> Result<bool, CheckStop> {
        let mut seen = HashSet::new();
        let mut pending = vec![ty];
        while let Some(current) = pending.pop() {
            match current {
                CheckedType::Unit
                | CheckedType::Bool
                | CheckedType::Integer(_)
                | CheckedType::Float(_)
                | CheckedType::Generic(_)
                | CheckedType::GenericInt(_)
                | CheckedType::GenericFloat(_)
                | CheckedType::KeySet => {}
                CheckedType::Array { element, .. }
                | CheckedType::Buffer { element }
                | CheckedType::Window { element, .. }
                | CheckedType::Segments { element }
                | CheckedType::Entries { element } => pending.push(self.element_type(element)?),
                CheckedType::Nominal(id) => {
                    if !seen.insert(id) {
                        continue;
                    }
                    if self.nominal_states.get(id.0 as usize).copied() != Some(2) {
                        return Ok(false);
                    }
                    match &self.nominal(id)?.kind {
                        CheckedNominalKind::Struct { fields } => {
                            pending.extend(fields.iter().map(|field| field.ty));
                        }
                        CheckedNominalKind::Enum { variants } => pending.extend(
                            variants
                                .iter()
                                .flat_map(|variant| variant.fields.iter().map(|field| field.ty)),
                        ),
                        CheckedNominalKind::Box { content, .. } => pending.push(content.read()),
                        CheckedNominalKind::Shared {
                            state,
                            shape: CheckedShared::Object,
                        } => pending.push(*state),
                        CheckedNominalKind::Shared {
                            state,
                            shape: CheckedShared::Map { entry },
                        } => {
                            pending.push(*state);
                            pending.push(*entry);
                        }
                        CheckedNominalKind::Opaque => {}
                    }
                }
            }
        }
        Ok(true)
    }
    fn declare_source_nominal_instance(
        &mut self,
        template_index: usize,
        substitution: GenericSubstitution,
    ) -> Result<NominalId, CheckStop> {
        let template = self
            .nominal_templates
            .get(template_index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if let Some(id) = self.source_nominal_instance(template.declaration, &substitution) {
            self.activate_substitution(&substitution)?;
            if self.view.add_nominal(id) {
                self.nominal_layouts_acyclic_at = None;
            }
            return Ok(id);
        }
        let id = NominalId(
            u32::try_from(self.nominals.len())
                .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        let name = if substitution.len() == 0 {
            template.name.clone()
        } else {
            format!("{}<instance:{}>", template.name, id.0)
        };
        self.nominal_nodes.push(Some(template.node));
        self.nominal_states.push(0);
        self.source_nominal_instances
            .push(Some((template_index, substitution.clone())));
        self.prelude_types.push(None);
        self.push_nominal(CheckedNominal {
            id,
            name,
            kind: match template.role {
                DeclarationRole::Struct
                    if self.declarations.is_opaque_declaration(template.node)? =>
                {
                    CheckedNominalKind::Opaque
                }
                DeclarationRole::Struct => CheckedNominalKind::Struct { fields: Vec::new() },
                DeclarationRole::Enum => CheckedNominalKind::Enum {
                    variants: Vec::new(),
                },
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            },
            linear: template.linear,
            nocopy: template.nocopy,
            result_list: false,
        });
        let instances = self
            .nominals_by_declaration
            .entry(template.declaration)
            .or_default();
        instances.by_arguments.insert(substitution, id);
        instances.ordered.push(id);
        Ok(id)
    }
    /// One declaration's constructors, read off its symbolic instance
    /// [FORM-8].
    ///
    /// A field determines a region parameter exactly when its declared type
    /// names that region — the same relation [FORM-8] uses at a call, where a
    /// parameter whose type names a formal region determines it from the
    /// actual. Where two fields name one region parameter the first decides
    /// it and the rest are the ordinary [TYPE-5] equality against the formed
    /// instance, exactly as a call's second store operand is.
    fn constructor_shapes(
        &self,
        check_context: &CheckContext<'_>,
        id: NominalId,
        region_parameters: &[crate::DeclarationId],
    ) -> Result<Vec<super::ConstructorShape>, CheckStop> {
        let variants: Vec<&[super::super::model::CheckedField]> = match &self.nominal(id)?.kind {
            CheckedNominalKind::Struct { fields } => vec![fields.as_slice()],
            CheckedNominalKind::Enum { variants } => variants
                .iter()
                .map(|variant| variant.fields.as_slice())
                .collect(),
            _ => return Ok(Vec::new()),
        };
        let mut constructors = Vec::with_capacity(variants.len());
        for fields in variants {
            let field_regions = fields
                .iter()
                .map(|field| self.type_region_shape(check_context, field.ty, None))
                .collect::<Result<Vec<_>, _>>()?;
            let mut determining_field = vec![None; region_parameters.len()];
            for (index, shape) in field_regions.iter().enumerate() {
                for (slot, formal) in region_parameters.iter().enumerate() {
                    if determining_field[slot].is_none() && shape.determines(*formal) {
                        determining_field[slot] = Some(index);
                    }
                }
            }
            constructors.push(super::ConstructorShape {
                fields: fields.iter().map(|field| field.name.clone()).collect(),
                determining_field,
            });
        }
        Ok(constructors)
    }
    /// [TYPE-2] whether this declaration is an `opaque struct`, whose
    /// constructor entry exists only to be refused.
    ///
    /// An opaque struct contributes no constructor template at all, so the
    /// refusal has to be made from the nominal template before the ordinary
    /// constructor lookup, which would otherwise report a missing entry as a
    /// resolution failure rather than as the rule's own hard error.
    pub(super) fn is_opaque_struct_declaration(
        &self,
        declaration: crate::DeclarationId,
    ) -> Result<bool, CheckStop> {
        let Some(&index) = self.nominal_templates_by_declaration.get(&declaration) else {
            return Ok(false);
        };
        let template = self
            .nominal_templates
            .get(index)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(template.role == DeclarationRole::Struct
            && self.declarations.is_opaque_declaration(template.node)?)
    }
    /// [TYPE-2, PRE-2] where an opaque struct a construct names comes from,
    /// which selects the repair of its refusal. The standard library declares
    /// opaque structs only in its host modules, each a fieldless host handle
    /// that a host function forms [PRE-2], so its package decides; a program's
    /// own opaque struct never has a value.
    pub(super) fn opaque_struct_kind(
        &self,
        declaration: crate::DeclarationId,
    ) -> Result<super::repairs::OpaqueStruct, CheckStop> {
        use super::repairs::OpaqueStruct;
        let template = self
            .nominal_templates_by_declaration
            .get(&declaration)
            .and_then(|&index| self.nominal_templates.get(index))
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        if self.declarations.tree.is_prelude_node(template.node)? {
            return Ok(match template.name.as_str() {
                "Frozen" => OpaqueStruct::Frozen,
                "Shared" => OpaqueStruct::Shared,
                "SharedRead" => OpaqueStruct::SharedRead,
                "DecisionCell" => OpaqueStruct::DecisionCell,
                "ConcurrentHashMap" => OpaqueStruct::ConcurrentHashMap,
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            });
        }
        if self
            .declarations
            .declaration_home(declaration)
            .is_none_or(|(package, _)| *package != crate::PackageKey::Standard)
        {
            return Ok(super::repairs::OpaqueStruct::Program);
        }
        if !self
            .declarations
            .tree
            .children_with(template.node, Production::Field)?
            .is_empty()
        {
            return Ok(super::repairs::OpaqueStruct::HostValue);
        }
        Ok(super::repairs::OpaqueStruct::HostHandle {
            linear: self.declarations.declaration_is_linear(template.node)?,
        })
    }
}

/// The [SHARE-1] object judgments made on this thread, each by the instance
/// judged and its name, for the tests that count them. Two instances can
/// share a name, as the symbolic instances of two functions' own `T` do. A
/// check runs the judgments on the thread that called it: the work it spreads
/// over other threads borrows the inventory immutably and so cannot intern or
/// judge.
#[cfg(test)]
pub(in crate::semantic) mod judged {
    use super::{CheckStop, CheckedType, NominalId, TypeContext};
    use crate::semantic::instance_work;
    use std::cell::RefCell;

    thread_local! {
        static JUDGED: RefCell<Vec<(NominalId, String)>> = const { RefCell::new(Vec::new()) };
    }

    /// The name is only for the test, so its rendering is not counted.
    pub(super) fn record(instance: NominalId, types: &TypeContext<'_>) -> Result<(), CheckStop> {
        let (nodes, bytes) = instance_work::display_work();
        let name = types.checked_type_name(CheckedType::Nominal(instance))?;
        instance_work::add(|c| {
            c.diagnostic = nodes;
            c.display_bytes = bytes;
        });
        JUDGED.with(|judged| judged.borrow_mut().push((instance, name)));
        Ok(())
    }

    /// Every judgment recorded on this thread since the last call.
    pub(in crate::semantic) fn take() -> Vec<(NominalId, String)> {
        JUDGED.with(|judged| std::mem::take(&mut *judged.borrow_mut()))
    }
}

/// The source interner would give duplicate declarations the same id.
/// Exercise the family comparison with independently numbered graphs.
#[cfg(test)]
#[test]
fn aliases_keep_the_first_match_for_each_release_policy() {
    crate::semantic::tests::with_resolved_semantics(
        b"fn sample() -> result: unit pure {\n  return unit;\n}\n",
        |resolved, _| {
            let declarations = DeclarationInventory::new(resolved)
                .ok()
                .expect("declarations");
            let mut types = TypeContext::new(&declarations, crate::VerdictScope::Bundle);
            let cell = |content| CheckedNominalKind::Box {
                content,
                region: None,
            };
            let field = |name: &str, ty| CheckedField {
                name: name.into(),
                ty,
                readonly: false,
            };
            let nominal = |id| CheckedType::Nominal(NominalId(id));
            let mut add = |kind, source| {
                let id = NominalId(u32::try_from(types.nominals.len()).unwrap());
                types.source_nominal_instances.push(source);
                types.prelude_types.push(None);
                types.push_nominal(CheckedNominal {
                    id,
                    name: "Node".into(),
                    kind,
                    linear: false,
                    nocopy: true,
                    result_list: false,
                });
            };
            add(cell(CellContent::owned(CheckedType::Bool)), None);
            add(cell(CellContent::frozen(CheckedType::Bool)), None);
            add(cell(CellContent::frozen(CheckedType::Bool)), None);
            // The worklist reaches the back edge first, then the cell
            // release difference, then the scalar that can rule out both.
            for (root, payload, tail) in [
                (3, 0, CheckedType::Bool),
                (5, 1, CheckedType::Bool),
                (7, 1, CheckedType::Unit),
                (9, 2, CheckedType::Bool),
            ] {
                add(
                    CheckedNominalKind::Struct {
                        fields: vec![
                            field("tail", tail),
                            field("payload", nominal(payload)),
                            field("next", nominal(root + 1)),
                        ],
                    },
                    Some((0, GenericSubstitution::default())),
                );
                add(cell(CellContent::owned(nominal(root))), None);
            }
            // Three members that differ from each other only in releases:
            // the last has two physical matches and none that shares both.
            for (left, right) in [(0, 0), (1, 0), (1, 1)] {
                add(
                    CheckedNominalKind::Struct {
                        fields: vec![field("left", nominal(left)), field("right", nominal(right))],
                    },
                    Some((1, GenericSubstitution::default())),
                );
            }
            let (lowering, physical) = types.nominal_aliases().ok().expect("complete graphs");
            assert_eq!(
                lowering,
                [0, 1, 1, 3, 4, 5, 6, 7, 8, 5, 6, 11, 12, 13].map(NominalId)
            );
            assert_eq!(
                physical,
                [0, 0, 0, 3, 4, 3, 4, 7, 8, 3, 4, 11, 11, 11].map(NominalId)
            );
            for (index, current) in types.nominals.iter().enumerate() {
                let mut first = current.id;
                let mut exact = current.id;
                for other in types.nominals[..index].iter().rev() {
                    let relation = types
                        .nominal_family(current.id, other.id)
                        .ok()
                        .expect("pair");
                    if relation != Family::Different {
                        first = other.id;
                    }
                    if relation == Family::Both {
                        exact = other.id;
                    }
                }
                assert_eq!((physical[index], lowering[index]), (first, exact));
            }
        },
    );
}
