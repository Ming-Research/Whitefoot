//! Function-kind parameters and hygienic named argument groups [FN-2..FN-6].
//! These identities exist only during checking and monomorphization.

pub(super) mod contracts;
pub(super) mod supplied;

use crate::semantic::check::CheckContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::model::{CheckedEffectStep, CheckedStatePath};
use super::super::model::FunctionId;
use super::generics::{
    GenericArgument, GenericParameter, GenericParameterKey, GenericSubstitution,
};
use super::{CheckStop, Checker, FunctionSignature, FunctionTemplate};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct FunctionReferenceId(u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum FunctionArgument {
    Parameter(GenericParameterKey),
    Source {
        reference: FunctionReferenceId,
        concrete: bool,
    },
}

impl FunctionArgument {
    pub(super) fn is_concrete(self) -> bool {
        matches!(self, Self::Source { concrete: true, .. })
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct FunctionReference {
    pub(super) declaration: DeclarationId,
    pub(super) substitution: GenericSubstitution,
}

#[derive(Clone)]
pub(super) struct FormalGroup {
    pub(super) parameters: Vec<GenericParameter>,
    pub(super) members: Vec<(DeclarationId, NodeId, String)>,
}

#[derive(Clone)]
pub(super) struct ActualGroup {
    pub(super) node: NodeId,
    pub(super) formal: DeclarationId,
    pub(super) application: NodeId,
    pub(super) regions: Vec<DeclarationId>,
    pub(super) bindings: Vec<NodeId>,
}

/// Diagnostic provenance only: equal arguments share a minimum source node,
/// independently of the substitution's separately attached region axis.
#[derive(Default)]
struct BindingSites {
    by_arguments: HashMap<GenericSubstitution, HashMap<GenericParameterKey, NodeId>>,
}

impl BindingSites {
    fn record(
        &mut self,
        substitution: &GenericSubstitution,
        sources: &[(GenericParameterKey, NodeId)],
    ) {
        if sources.is_empty() {
            return;
        }
        let arguments = substitution.clone().with_regions(Vec::new());
        let sites = self.by_arguments.entry(arguments).or_default();
        for &(key, source) in sources {
            sites
                .entry(key)
                .and_modify(|known| {
                    if source.index() < known.index() {
                        *known = source;
                    }
                })
                .or_insert(source);
        }
    }

    fn get(
        &self,
        fallback: NodeId,
        key: GenericParameterKey,
        substitution: &GenericSubstitution,
    ) -> NodeId {
        let arguments = substitution.clone().with_regions(Vec::new());
        self.by_arguments
            .get(&arguments)
            .and_then(|sites| sites.get(&key))
            .copied()
            .unwrap_or(fallback)
    }
}

#[derive(Default)]
pub(super) struct BehaviorInventory {
    pub(super) formals: HashMap<DeclarationId, FormalGroup>,
    pub(super) actuals: HashMap<DeclarationId, ActualGroup>,
    references: RefCell<Vec<FunctionReference>>,
    /// The text that stands for each function reference with arguments of its
    /// own in an identity. References share the ones they name, so writing
    /// each one out wherever it is named could double the text at each level.
    pub(super) identities: RefCell<HashMap<FunctionReferenceId, String>>,
    /// How each function reference is written in the name of a type or an
    /// instance over it, once every function it names has an instance.
    pub(super) spellings: RefCell<HashMap<FunctionReferenceId, String>>,
    /// How many functions with arguments were written without an instance.
    pub(super) unnamed: std::cell::Cell<usize>,
    /// The arguments each binding group gives, the same wherever it is named.
    expanded: HashMap<DeclarationId, Vec<GenericArgument>>,
    binding_sites: RefCell<BindingSites>,
    /// [TYPE-9, FN-2] the parameter selected by each exchange in its
    /// canonical symbolic body. Equal concrete arguments must retain their
    /// distinct parameter identities when a placement refusal is attributed.
    pub(super) exchange_parameters: HashMap<NodeId, DeclarationId>,
    pub(super) declaration_arguments: Vec<FunctionArgument>,
}

#[derive(Clone, Copy)]
pub(super) enum WrittenArgument {
    Source(NodeId),
    Expanded {
        source: NodeId,
        value: GenericArgument,
    },
}

impl WrittenArgument {
    pub(super) fn source(self) -> NodeId {
        match self {
            Self::Source(node) | Self::Expanded { source: node, .. } => node,
        }
    }
}

impl<'unit> Checker<'_, 'unit> {
    pub(super) fn formal_signature(
        &mut self,
        check_context: &CheckContext<'_>,
        key: GenericParameterKey,
        context: &GenericSubstitution,
        id: FunctionId,
    ) -> Result<FunctionSignature, CheckStop> {
        let template = self.types.declarations.formal_template(key)?;
        let substitution = self
            .types
            .formal_substitution(check_context, key, context)?;
        let mut signature =
            self.build_function_signature(check_context, &template, substitution, id)?;
        signature.formal_parameter = Some(key);
        Ok(signature)
    }

    pub(super) fn ensure_formal_nominals(
        &mut self,
        check_context: &CheckContext<'_>,
        key: GenericParameterKey,
        context: &GenericSubstitution,
    ) -> Result<(), CheckStop> {
        let template = self.types.declarations.formal_template(key)?;
        let substitution = self
            .types
            .formal_substitution(check_context, key, context)?;
        self.ensure_nominals_in_function(check_context, template.node, &substitution)
    }

    pub(super) fn symbolic_behavior_signature(
        &mut self,
        check_context: &CheckContext<'_>,
        declaration: DeclarationId,
    ) -> Result<FunctionSignature, CheckStop> {
        let key = GenericParameterKey::Source(declaration);
        let context = self.types.symbolic_formal_context(check_context, key)?;
        self.ensure_formal_nominals(check_context, key, &context)?;
        self.formal_signature(check_context, key, &context, FunctionId(u32::MAX))
    }

    pub(super) fn validate_formal_declarations(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let checkpoint = self.types.view.clone();
        let members = self
            .types
            .declarations
            .resolved
            .declarations()
            .iter()
            .filter(|declaration| declaration.role() == DeclarationRole::FunctionParameter)
            .map(|declaration| declaration.id())
            .collect::<Vec<_>>();
        for member in members {
            // Formation is required even without a binding group or a member call.
            // The transient signature supplies no executable function or
            // contract theorem to the concrete inventory.
            let signature = self.symbolic_behavior_signature(check_context, member)?;
            self.check_formal_contract_formation(check_context, &signature)?;
        }
        // A formal may name both concrete types and types containing its
        // owner's symbolic parameters. Only the concrete types belong to
        // the executable inventory after the transient signatures expire.
        self.retain_concrete_nominals_since(check_context, checkpoint)
    }

    pub(super) fn materialize_actual_groups(
        &mut self,
        check_context: &CheckContext<'_>,
        tolerate_source_failure: bool,
    ) -> Result<(), CheckStop> {
        let mut groups = self
            .types
            .behavior
            .actuals
            .values()
            .cloned()
            .collect::<Vec<_>>();
        groups.sort_by_key(|group| group.node.index());
        for group in groups {
            let result = (|| {
                let context = Checker::actual_declaration_context(&group)?;
                self.ensure_nominals_in_node(check_context, group.application, &context)?;
                let formal = self
                    .types
                    .behavior
                    .formals
                    .get(&group.formal)
                    .cloned()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let substitution = self.generic_substitution(
                    check_context,
                    group.application,
                    &formal.parameters,
                    &context,
                    SemanticRule::Fn3,
                    0,
                )?;
                for ((_, node, _), binding) in formal.members.iter().zip(&group.bindings) {
                    self.ensure_nominals_in_function(check_context, *node, &substitution)?;
                    self.ensure_nominals_in_node(check_context, *binding, &context)?;
                    let argument =
                        self.parse_function_binding(check_context, *binding, &context)?;
                    self.materialize_function_argument(check_context, argument)?;
                    if !self
                        .types
                        .behavior
                        .declaration_arguments
                        .contains(&argument)
                    {
                        self.types.behavior.declaration_arguments.push(argument);
                    }
                }
                Ok(())
            })();
            match result {
                Err(
                    CheckStop::Issue(_)
                    | CheckStop::Unsupported(_)
                    | CheckStop::PostconditionPrerequisiteUnavailable,
                ) if tolerate_source_failure => {}
                result => result?,
            }
        }
        Ok(())
    }

    fn actual_declaration_context(group: &ActualGroup) -> Result<GenericSubstitution, CheckStop> {
        Ok(GenericSubstitution::default().with_regions(
            group
                .regions
                .iter()
                .map(|region| (*region, *region))
                .collect(),
        ))
    }

    pub(super) fn materialize_function_argument(
        &mut self,
        check_context: &CheckContext<'_>,
        argument: FunctionArgument,
    ) -> Result<FunctionId, CheckStop> {
        match argument {
            FunctionArgument::Source { reference, .. } => {
                let value = self.types.function_reference(reference)?;
                self.types.activate_substitution(&value.substitution)?;
                let template = *self
                    .types
                    .templates_by_declaration
                    .get(&value.declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                // A forwarded actual retains its own prelude parameter
                // identities and written targs, independently of the formal
                // signature used to judge a later bound call [TYPE-9, FN-2].
                for (key, argument) in value.substitution.entries() {
                    if let (GenericParameterKey::Source(parameter), GenericArgument::Type(ty)) =
                        (key, argument)
                    {
                        let source = self.types.behavior_binding_site(
                            self.types.function_templates[template].node,
                            *key,
                            &value.substitution,
                        )?;
                        self.check_type_parameter_placement(
                            source,
                            *parameter,
                            *ty,
                            &GenericSubstitution::default(),
                        )?;
                    }
                }
                let snapshot_site = if self.is_snapshot_export(value.declaration)? {
                    let (key, _) = value.substitution.entries().first()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    Some(self.types.behavior_binding_site(
                        self.types.function_templates[template].node,
                        *key,
                        &value.substitution,
                    )?)
                } else {
                    None
                };
                let id = self.instantiate_function_signature(check_context, template, value.substitution)?;
                if let Some(site) = snapshot_site {
                    let selected = self.types.signatures.get(id.0 as usize)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    self.qualify_snapshot_selection(site, selected.declaration, &selected.substitution)?;
                }
                Ok(id)
            }
            FunctionArgument::Parameter(key) => {
                let context = self.types.symbolic_formal_context(check_context, key)?;
                let template = self.types.declarations.formal_template(key)?;
                let substitution = self
                    .types
                    .formal_substitution(check_context, key, &context)?;
                if let Some(id) =
                    self.types
                        .function_instance(template.declaration, &substitution, Some(key))
                {
                    self.types.activate_function(id)?;
                    return Ok(id);
                }
                self.ensure_nominals_in_function(check_context, template.node, &substitution)?;
                let id = FunctionId(
                    u32::try_from(self.types.signatures.len())
                        .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
                );
                let signature = self.formal_signature(check_context, key, &context, id)?;
                self.types.retain_signature(signature)
            }
        }
    }

    /// The function that `argument` supplies; `mismatch` is the rule and the
    /// site of an argument of another kind.
    pub(super) fn parse_function_argument(
        &mut self,
        check_context: &CheckContext<'_>,
        argument: NodeId,
        mismatch: (SemanticRule, NodeId),
        caller: &GenericSubstitution,
    ) -> Result<FunctionArgument, CheckStop> {
        let Some(reference) = self
            .types
            .declarations
            .tree
            .first_child_with(argument, Production::FunctionArg)?
        else {
            return self.types.declarations.behavior_mismatch(
                mismatch.0,
                mismatch.1,
                "a function argument writes `fn` and an explicit source function",
            );
        };
        self.parse_function_binding(check_context, reference, caller)
    }

    fn parse_function_binding(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        caller: &GenericSubstitution,
    ) -> Result<FunctionArgument, CheckStop> {
        #[cfg(test)]
        counted::add(|counts| counts.expansions += 1);
        // The draft states what a function argument or a binding entry may
        // supply in [FN-3], and keeps [FN-2] for the arguments of a call.
        let argument_rule = self
            .types
            .declarations
            .cited(SemanticRule::Fn2, SemanticRule::Fn3);
        let callee = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::Callee)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if let Some(application) = self.types.declarations.tree.callee_application(callee)? {
            if self.types.declarations.tree.argument_list(node)?.is_some() {
                return self.types.declarations.behavior_mismatch(
                    argument_rule,
                    node,
                    "a group member has an already instantiated signature",
                );
            }
            let member = self
                .types
                .declarations
                .deferred_use_at(callee, crate::DeferredUseRole::FunctionMember)?
                .spelling();
            return self.group_member_argument(check_context, application, member, caller);
        }
        let usage = self.types.declarations.use_at(
            check_context,
            callee,
            LexicalUseRole::FunctionBinding,
        )?;
        match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::FunctionParameter,
            } => {
                if self.types.declarations.tree.argument_list(node)?.is_some() {
                    return self.types.declarations.behavior_mismatch(
                        argument_rule,
                        node,
                        "a function parameter has an already instantiated signature",
                    );
                }
                caller
                    .function_argument(GenericParameterKey::Source(declaration))
                    .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
            }
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Function,
            } => {
                let written = self
                    .types
                    .declarations
                    .resolved
                    .declaration(declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let source = self
                    .types
                    .declarations
                    .tree
                    .node_with_path(written.origin().node())
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let parameters = self.types.parse_generic_parameters(check_context, source)?;
                if parameters.is_empty()
                    && self.types.declarations.rule_set() == crate::RuleSet::Draft
                    && self.types.declarations.tree.argument_list(node)?.is_some()
                {
                    return self.types.declarations.behavior_mismatch(
                        argument_rule,
                        node,
                        "a function without generic parameters takes no written arguments, a list that expands to none included",
                    );
                }
                let substitution = self.generic_substitution(
                    check_context,
                    node,
                    &parameters,
                    caller,
                    argument_rule,
                    0,
                )?;
                if self.is_snapshot_export(declaration)? {
                    self.ensure_nominals_in_function(check_context, source, &substitution)?;
                    self.qualify_snapshot_selection(node, declaration, &substitution)?;
                }
                self.types
                    .intern_function_reference(declaration, &substitution)
            }
            _ => self.types.declarations.behavior_mismatch(
                SemanticRule::Fn4,
                node,
                "a behavior argument names a source function or function parameter",
            ),
        }
    }

    pub(super) fn group_member_argument(
        &mut self,
        check_context: &CheckContext<'_>,
        application: NodeId,
        member: &str,
        caller: &GenericSubstitution,
    ) -> Result<FunctionArgument, CheckStop> {
        let usage = self.types.declarations.use_at(
            check_context,
            application,
            LexicalUseRole::FormalGroup,
        )?;
        if let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::Binding,
        } = usage.target()
        {
            let actual = self
                .types
                .behavior
                .actuals
                .get(&declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let formal = self
                .types
                .behavior
                .formals
                .get(&actual.formal)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let Some(index) = formal
                .members
                .iter()
                .position(|(_, _, name)| name == member)
            else {
                return self.types.declarations.behavior_mismatch(
                    SemanticRule::Fn3,
                    application,
                    "the binding group's interface declares the selected member",
                );
            };
            let parameter_count = formal.parameters.len();
            let values =
                self.expand_actual_arguments(check_context, application, declaration, caller)?;
            return match values.get(parameter_count + index) {
                Some(GenericArgument::Function(argument)) => Ok(*argument),
                _ => Err(SemanticCompilerFailure::InvalidResolution.into()),
            };
        }
        let formal = self
            .types
            .declarations
            .application_formal(check_context, application)?;
        let selected = self
            .types
            .enclosing_group(check_context, application, formal)?;
        let group = self
            .types
            .behavior
            .formals
            .get(&formal)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let Some((declaration, _, _)) = group.members.iter().find(|(_, _, name)| name == member)
        else {
            return self.types.declarations.behavior_mismatch(
                SemanticRule::Fn3,
                application,
                "the interface declares the selected member",
            );
        };
        caller
            .function_argument(GenericParameterKey::Member {
                application: selected,
                member: *declaration,
            })
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }

    pub(super) fn expand_written_arguments(
        &mut self,
        check_context: &CheckContext<'_>,
        arguments: &[NodeId],
        caller: &GenericSubstitution,
    ) -> Result<Vec<WrittenArgument>, CheckStop> {
        let mut expanded = Vec::new();
        for argument in arguments {
            let Some(ty) = self
                .types
                .declarations
                .tree
                .first_child_with(*argument, Production::Type)?
            else {
                expanded.push(WrittenArgument::Source(*argument));
                continue;
            };
            if !self.types.declarations.tree.names_nominal(ty)? {
                expanded.push(WrittenArgument::Source(*argument));
                continue;
            };
            let usage = self
                .types
                .declarations
                .use_at(check_context, ty, LexicalUseRole::Type)?;
            let mut member_sources = match usage.target() {
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Binding,
                } => self
                    .types
                    .behavior
                    .actuals
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .bindings
                    .clone()
                    .into_iter(),
                _ => Vec::new().into_iter(),
            };
            let values = match usage.target() {
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Binding,
                } => self.expand_actual_arguments(check_context, ty, declaration, caller)?,
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Interface,
                } => {
                    let application = self.types.enclosing_group(check_context, ty, declaration)?;
                    let mut values = Vec::new();
                    for parameter in self
                        .types
                        .expand_formal_parameters(check_context, application)?
                    {
                        let value = match parameter {
                            GenericParameter::Type { declaration, .. } => GenericArgument::Type(
                                caller
                                    .type_argument(declaration)
                                    .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                            ),
                            GenericParameter::Const { declaration, .. } => GenericArgument::Const(
                                caller
                                    .const_argument(declaration)
                                    .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                            ),
                            GenericParameter::Function { key, .. } => GenericArgument::Function(
                                caller
                                    .function_argument(key)
                                    .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                            ),
                        };
                        values.push(value);
                    }
                    values
                }
                _ => {
                    expanded.push(WrittenArgument::Source(*argument));
                    continue;
                }
            };
            expanded.extend(values.into_iter().map(|value| {
                let source = if matches!(value, GenericArgument::Function(_)) {
                    member_sources.next().unwrap_or(*argument)
                } else {
                    *argument
                };
                WrittenArgument::Expanded { source, value }
            }));
        }
        Ok(expanded)
    }

    fn expand_actual_arguments(
        &mut self,
        check_context: &CheckContext<'_>,
        use_node: NodeId,
        declaration: DeclarationId,
        caller: &GenericSubstitution,
    ) -> Result<Vec<GenericArgument>, CheckStop> {
        let group = self
            .types
            .behavior
            .actuals
            .get(&declaration)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let written = match self.types.declarations.tree.argument_list(use_node)? {
            Some(list) => self
                .types
                .declarations
                .tree
                .children_with(list, Production::Targ)?,
            None => Vec::new(),
        };
        if !written.is_empty() {
            return self.types.declarations.behavior_mismatch(
                self.types.declarations.cited(SemanticRule::Fn2, SemanticRule::Fn3),
                use_node,
                "a binding group's written application carries type, const and function arguments only",
            );
        }
        let _ = caller;
        if let Some(values) = self.types.behavior.expanded.get(&declaration) {
            // Another checking view may have formed them.
            let values = values.clone();
            self.types.activate_arguments(values.iter().copied())?;
            return Ok(values);
        }
        let context = GenericSubstitution::default();
        let formal = self
            .types
            .behavior
            .formals
            .get(&group.formal)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let header = self.generic_substitution(
            check_context,
            group.application,
            &formal.parameters,
            &context,
            SemanticRule::Fn3,
            0,
        )?;
        let mut values = header
            .entries()
            .iter()
            .map(|(_, value)| *value)
            .collect::<Vec<_>>();
        for binding in &group.bindings {
            values.push(GenericArgument::Function(self.parse_function_binding(
                check_context,
                *binding,
                &context,
            )?));
        }
        self.types.behavior.expanded.insert(declaration, values.clone());
        Ok(values)
    }

    /// Rebase the public interface onto the implementation's declaration
    /// identities. The selected function remains the direct-call target.
    pub(super) fn behavior_call_signature(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        instance: Option<super::super::model::FunctionId>,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
    ) -> Result<
        (
            FunctionSignature,
            super::super::model::CheckedEffects,
            super::super::model::CheckedCallContract,
        ),
        CheckStop,
    > {
        let bound_actual = actual.clone();
        if actual.held_parameters.iter().any(|ordinal| !formal.held_parameters.contains(ordinal)) {
            return self.types.declarations.behavior_mismatch(
                SemanticRule::Fn4,
                node,
                "the actual held requirement is a subset of the formal held requirement",
            );
        }
        if formal.parameters.len() != actual.parameters.len()
            || formal.results.len() != actual.results.len()
        {
            return self.types.declarations.behavior_mismatch(
                SemanticRule::Fn4,
                node,
                "matching parameter and result counts",
            );
        }
        // [FN-4] parameter and result counts, modes and exact types must
        // agree in order; binder spellings are not signature identity.
        for (left, right) in formal.parameters.iter().zip(&bound_actual.parameters) {
            if left.mode != right.mode || left.ty != right.ty {
                return self.types.declarations.behavior_mismatch(
                    SemanticRule::Fn4,
                    node,
                    "matching parameter modes and types",
                );
            }
        }
        for (left, right) in formal.results.iter().zip(&bound_actual.results) {
            if left.mode != right.mode || left.ty != right.ty {
                return self.types.declarations.behavior_mismatch(
                    SemanticRule::Fn4,
                    node,
                    "matching result modes and types",
                );
            }
        }
        // [FN-4] the actual's row must be a SUBSET of the formal's after
        // parameter-ordinal and path normalization, which is the refinement
        // direction: a supplied function may read and write less than the
        // interface promises and may never exceed it. A subscript names a
        // parameter too, so it is read at the same ordinal as a root.
        let renamed = |declaration: crate::DeclarationId| {
            formal
                .parameters
                .iter()
                .position(|parameter| parameter.declaration == declaration)
                .map_or(declaration, |ordinal| actual.parameters[ordinal].declaration)
        };
        let rebase = |paths: &[CheckedStatePath]| -> Result<Vec<CheckedStatePath>, CheckStop> {
            paths
                .iter()
                .map(|path| {
                    let ordinal = formal
                        .parameters
                        .iter()
                        .position(|parameter| parameter.declaration == path.root)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    Ok(CheckedStatePath {
                        root: actual.parameters[ordinal].declaration,
                        steps: path
                            .steps
                            .iter()
                            .map(|step| match *step {
                                CheckedEffectStep::Index(at) => CheckedEffectStep::Index(renamed(at)),
                                CheckedEffectStep::Page(at) => CheckedEffectStep::Page(renamed(at)),
                                CheckedEffectStep::Range { start, end } => CheckedEffectStep::Range {
                                    start: renamed(start),
                                    end: renamed(end),
                                },
                                step => step,
                            })
                            .collect(),
                    })
                })
                .collect()
        };
        let mut boundary = formal.declared_effects.clone();
        boundary.reads = rebase(&boundary.reads)?;
        boundary.writes = rebase(&boundary.writes)?;
        // [STOR-8] allocation has no source effect entry and therefore is
        // not an FN-4 refinement dimension. It remains compiler metadata:
        // retained analyses index the selected actual, so preserve that
        // actual's allocation fact rather than inferring purity from the
        // interface's path row.
        boundary.allocates = actual.declared_effects.allocates;
        // [EFF-1] writes subsumes reads at or below the same path. FN-4
        // checks this one-way coverage; the actual's own EFF-2 check still
        // requires every write it declares to be exhibited by its body.
        let reads_covered = actual.declared_effects.reads.iter().all(|path| {
            boundary
                .reads
                .iter()
                .chain(&boundary.writes)
                .any(|prefix| super::effect_set::effect_path_covers(prefix, path))
        });
        let writes_covered = actual.declared_effects.writes.iter().all(|path| {
            boundary
                .writes
                .iter()
                .any(|prefix| super::effect_set::effect_path_covers(prefix, path))
        });
        if !reads_covered || !writes_covered {
            return self.types.declarations.behavior_mismatch(
                SemanticRule::Fn4,
                node,
                "the formal row covers actual reads with reads or writes and actual writes with writes",
            );
        }
        // [FN-4, WAIT-1] a waiting actual may stand only where the formal
        // waits: a body that calls a formal which does not wait may itself
        // not wait, and the actual's calls would then wait outside a waiting
        // function. A formal that waits admits an actual that does not.
        if bound_actual.waits && !formal.waits {
            return self.types.declarations.behavior_mismatch(
                SemanticRule::Fn4,
                node,
                "a formal that waits, because the supplied function waits",
            );
        }
        let row: [&[CheckedStatePath]; 2] = [&boundary.reads, &boundary.writes];
        let contract = if self.types.declarations.rule_set() == crate::RuleSet::Draft {
            let bound = supplied::Bound::of(formal, actual)?;
            match self.types.bound_contracts.get(&bound) {
                Some(judged) => judged.clone(),
                None => {
                    // [FN-4] what the function's contract reads is judged
                    // before what it states [REL-6].
                    self.check_supplied_contract_reads(check_context, node, formal, actual, row)?;
                    let judged = self.check_behavior_contracts(check_context, node, instance, formal, &bound_actual)?;
                    self.types.bound_contracts.insert(bound, judged.clone());
                    judged
                }
            }
        } else {
            let contract =
                self.check_behavior_contracts(check_context, node, instance, formal, &bound_actual)?;
            if self.keeps_contracts() {
                self.types.bound_contracts.insert(supplied::Bound::of(formal, actual)?, contract.clone());
            }
            self.check_supplied_contract_reads(check_context, node, formal, actual, row)?;
            contract
        };
        // [FN-5] the immediate call judgment stays wholly in the formal
        // parameter namespace, including its row roots. Keep a second copy of
        // the same row rebased onto the actual parameter declarations only
        // for retained analyses that index the executable callee by its
        // FunctionId. Mixing either namespace makes a valid row look
        // unresolved and can omit its overlap checks.
        let mut effective = formal.clone();
        effective.id = actual.id;
        effective.name = actual.name.clone();
        effective.symbol = actual.symbol.clone();
        effective.declared_effects.allocates = actual.declared_effects.allocates;
        Ok((
            effective,
            super::super::model::CheckedEffects {
                reads: boundary.reads,
                writes: boundary.writes,
                allocates: boundary.allocates,
            },
            contract,
        ))
    }

    pub(super) fn check_behavior_bindings(
        &mut self,
        check_context: &CheckContext<'_>,
    ) -> Result<(), CheckStop> {
        let mut groups = self
            .types
            .behavior
            .actuals
            .values()
            .cloned()
            .collect::<Vec<_>>();
        groups.sort_by_key(|group| group.node.index());
        for group in groups {
            let context = Checker::actual_declaration_context(&group)?;
            let formal = self
                .types
                .behavior
                .formals
                .get(&group.formal)
                .cloned()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let substitution = self.generic_substitution(
                check_context,
                group.application,
                &formal.parameters,
                &context,
                SemanticRule::Fn3,
                0,
            )?;
            for ((declaration, _, _), binding) in formal.members.iter().zip(&group.bindings) {
                let argument = self.parse_function_binding(check_context, *binding, &context)?;
                let target = self.types.function_argument_instance(argument)?;
                let actual = self
                    .types
                    .signatures
                    .get(target.0 as usize)
                    .cloned()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let signature = self.formal_signature(
                    check_context,
                    GenericParameterKey::Source(*declaration),
                    &substitution,
                    target,
                )?;
                let _ = self.behavior_call_signature(
                    check_context,
                    *binding,
                    None,
                    &signature,
                    &actual,
                )?;
            }
        }
        self.check_supplied_functions(check_context)
    }

    /// [FN-4, REL-6] judges each function supplied to an instance of the
    /// checking view for one of its parameters: a function parameter supplied
    /// to another template's is one, in the view of the symbolic templates.
    pub(super) fn check_supplied_functions(&mut self, check_context: &CheckContext<'_>) -> Result<(), CheckStop> {
        let mut contexts = self
            .types
            .view
            .functions
            .iter()
            .map(|id| &self.types.signatures[id.0 as usize])
            .map(|signature| (signature.node, signature.substitution.clone()))
            .collect::<Vec<_>>();
        for (template, substitution) in self
            .types
            .view
            .nominals
            .iter()
            .filter_map(|id| self.types.source_nominal_instances[id.0 as usize].as_ref())
        {
            if substitution.is_concrete(&self.types.elements) {
                contexts.push((
                    self.types.nominal_templates[*template].node,
                    substitution.clone(),
                ));
            }
        }
        for (node, substitution) in contexts {
            for (key, argument) in substitution.entries() {
                let GenericArgument::Function(argument) = argument else {
                    continue;
                };
                let target = self.types.function_argument_instance(*argument)?;
                let actual = self
                    .types
                    .signatures
                    .get(target.0 as usize)
                    .cloned()
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let formal = self.formal_signature(check_context, *key, &substitution, target)?;
                let source = self
                    .types
                    .behavior_binding_site(node, *key, &substitution)?;
                let _ =
                    self.behavior_call_signature(check_context, source, None, &formal, &actual)?;
            }
        }
        Ok(())
    }
}

impl<'unit> TypeContext<'unit> {
    /// Generic argument diagnostic provenance is not part of function or nominal instance
    /// identity. The retained substitution names the binding directly; an
    /// independently attached region vector is not an argument of a
    /// formal and does not select its binding site. Type arguments share these
    /// records so placement refusals point to the argument that supplied them.
    pub(super) fn record_behavior_binding_sites(
        &self,
        substitution: &GenericSubstitution,
        sources: &[(GenericParameterKey, NodeId)],
    ) -> Result<(), CheckStop> {
        self.behavior
            .binding_sites
            .borrow_mut()
            .record(substitution, sources);
        Ok(())
    }
    pub(super) fn behavior_binding_site(
        &self,
        fallback: NodeId,
        key: GenericParameterKey,
        substitution: &GenericSubstitution,
    ) -> Result<NodeId, CheckStop> {
        Ok(self
            .behavior
            .binding_sites
            .borrow()
            .get(fallback, key, substitution))
    }
    pub(super) fn function_argument_instance(
        &self,
        argument: FunctionArgument,
    ) -> Result<FunctionId, CheckStop> {
        match argument {
            FunctionArgument::Source { reference, .. } => self
                .function_reference_instance(reference)?
                .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into()),
            FunctionArgument::Parameter(key) => self
                .signatures
                .iter()
                .find(|signature| signature.formal_parameter == Some(key))
                .map(|signature| signature.id)
                .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into()),
        }
    }
    pub(super) fn function_reference_instance(
        &self,
        id: FunctionReferenceId,
    ) -> Result<Option<FunctionId>, CheckStop> {
        let value = self.function_reference(id)?;
        for id in self
            .functions_by_declaration
            .get(&value.declaration)
            .into_iter()
            .flatten()
        {
            let signature = self
                .signatures
                .get(id.0 as usize)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if signature.substitution == value.substitution {
                return Ok(Some(*id));
            }
        }
        Ok(None)
    }
    pub(super) fn intern_function_reference(
        &self,
        declaration: DeclarationId,
        substitution: &GenericSubstitution,
    ) -> Result<FunctionArgument, CheckStop> {
        let concrete = substitution.is_concrete(&self.elements);
        let substitution = substitution.clone();
        let value = FunctionReference {
            declaration,
            substitution,
        };
        self.intern_function_reference_value(value, concrete)
    }
    fn intern_function_reference_value(
        &self,
        value: FunctionReference,
        concrete: bool,
    ) -> Result<FunctionArgument, CheckStop> {
        let mut references = self.behavior.references.borrow_mut();
        let index = references
            .iter()
            .position(|candidate| *candidate == value)
            .unwrap_or_else(|| {
                let index = references.len();
                references.push(value);
                index
            });
        let reference = FunctionReferenceId(
            u32::try_from(index).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
        );
        Ok(FunctionArgument::Source {
            reference,
            concrete,
        })
    }
    pub(super) fn function_reference(
        &self,
        id: FunctionReferenceId,
    ) -> Result<FunctionReference, CheckStop> {
        self.behavior
            .references
            .borrow()
            .get(id.0 as usize)
            .cloned()
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }
    fn formal_substitution(
        &self,
        check_context: &CheckContext<'_>,
        key: GenericParameterKey,
        context: &GenericSubstitution,
    ) -> Result<GenericSubstitution, CheckStop> {
        let GenericParameterKey::Member { application, .. } = key else {
            return Ok(context.clone());
        };
        let formal = self
            .declarations
            .application_formal(check_context, application)?;
        let group = self
            .behavior
            .formals
            .get(&formal)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let parameters = self.expand_formal_parameters(check_context, application)?;
        let mut values = Vec::new();
        for (formal, written) in group.parameters.iter().zip(&parameters) {
            let value = match written {
                GenericParameter::Type { declaration, .. } => GenericArgument::Type(
                    context
                        .type_argument(*declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                ),
                GenericParameter::Const { declaration, .. } => GenericArgument::Const(
                    context
                        .const_argument(*declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                ),
                GenericParameter::Function { .. } => {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                }
            };
            values.push((formal.key(), value));
        }
        Ok(GenericSubstitution::from_bindings(values)?
            .with_regions(context.region_arguments().to_vec()))
    }
    fn symbolic_formal_context(
        &self,
        check_context: &CheckContext<'_>,
        key: GenericParameterKey,
    ) -> Result<GenericSubstitution, CheckStop> {
        let mut owner = match key {
            GenericParameterKey::Member { application, .. } => application,
            GenericParameterKey::Source(_) => self.declarations.formal_source(key)?.1,
        };
        loop {
            if matches!(
                self.declarations.tree.production(owner)?,
                Production::FnDecl
                    | Production::StructDecl
                    | Production::EnumDecl
                    | Production::InterfaceDecl
            ) {
                break;
            }
            owner = self
                .declarations
                .tree
                .parent(owner)?
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        }
        Checker::symbolic_generic_substitution(
            &self.parse_generic_parameters(check_context, owner)?,
        )
    }
    pub(super) fn behavior_call_key(
        &self,
        check_context: &CheckContext<'_>,
        call: NodeId,
    ) -> Result<Option<GenericParameterKey>, CheckStop> {
        let callee = self
            .declarations
            .tree
            .first_child_with(call, Production::Callee)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if let Some(application) = self.declarations.tree.callee_application(callee)? {
            if self.declarations.tree.is_constructor_call(call)? {
                return Ok(None);
            }
            let formal = self
                .declarations
                .application_formal(check_context, application)?;
            let selected = self.enclosing_group(check_context, application, formal)?;
            let member = self
                .declarations
                .deferred_use_at(callee, crate::DeferredUseRole::FunctionMember)?
                .spelling();
            let group = self
                .behavior
                .formals
                .get(&formal)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let Some((declaration, _, _)) =
                group.members.iter().find(|(_, _, name)| name == member)
            else {
                return self.declarations.behavior_mismatch(
                    SemanticRule::Fn3,
                    callee,
                    "the group declares the selected member",
                );
            };
            return Ok(Some(GenericParameterKey::Member {
                application: selected,
                member: *declaration,
            }));
        }
        Ok(self
            .declarations
            .resolved
            .lexical_uses_at(callee)
            .find_map(|usage| {
                if usage.role() != LexicalUseRole::IdentifierCallee {
                    return None;
                }
                match usage.target() {
                    ResolvedTarget::Source {
                        declaration,
                        class: DeclarationClass::FunctionParameter,
                    } => Some(GenericParameterKey::Source(declaration)),
                    _ => None,
                }
            }))
    }
    pub(super) fn collect_behavior_groups(
        &mut self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        for phase in [Production::InterfaceDecl, Production::BindingDecl] {
            for node in items.iter().copied() {
                if self.declarations.tree.production(node)? != phase {
                    continue;
                }
                match self.declarations.tree.production(node)? {
                    Production::InterfaceDecl => {
                        let declaration = self
                            .declarations
                            .declaration_at(node, DeclarationRole::Interface)?
                            .id();
                        if let Some(generics) = self
                            .declarations
                            .tree
                            .first_child_with(node, Production::Generics)?
                        {
                            for parameter in self
                                .declarations
                                .tree
                                .children_with(generics, Production::Gparam)?
                            {
                                if self
                                    .declarations
                                    .tree
                                    .group_application(parameter)?
                                    .is_some()
                                    || self
                                        .declarations
                                        .tree
                                        .first_child_with(parameter, Production::FnSig)?
                                        .is_some()
                                {
                                    return self.declarations.behavior_mismatch(SemanticRule::Fn3, parameter, "an interface header contains only flat type and const parameters");
                                }
                            }
                        }
                        let parameters = self.parse_generic_parameters(check_context, node)?;
                        if parameters
                            .iter()
                            .any(|parameter| matches!(parameter, GenericParameter::Function { .. }))
                        {
                            return self.declarations.behavior_mismatch(
                                SemanticRule::Fn3,
                                node,
                                "an interface header contains only flat type and const parameters",
                            );
                        }
                        let mut members = Vec::new();
                        let mut names = HashSet::new();
                        for signature in self
                            .declarations
                            .tree
                            .children_with(node, Production::FnSig)?
                        {
                            let member = self
                                .declarations
                                .declaration_at(signature, DeclarationRole::FunctionParameter)?;
                            if !names.insert(member.spelling().to_owned()) {
                                return self.declarations.behavior_mismatch(
                                    SemanticRule::Fn3,
                                    signature,
                                    "each interface member name occurs once",
                                );
                            }
                            members.push((member.id(), signature, member.spelling().to_owned()));
                        }
                        self.behavior.formals.insert(
                            declaration,
                            FormalGroup {
                                parameters,
                                members,
                            },
                        );
                    }
                    Production::BindingDecl => {
                        let declaration = self
                            .declarations
                            .declaration_at(node, DeclarationRole::Binding)?
                            .id();
                        let application = self
                            .declarations
                            .tree
                            .group_application(node)?
                            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
                        let usage = self.declarations.use_at(
                            check_context,
                            application,
                            LexicalUseRole::FormalGroup,
                        )?;
                        let ResolvedTarget::Source {
                            declaration: formal,
                            class: DeclarationClass::Interface,
                        } = usage.target()
                        else {
                            return self.declarations.behavior_mismatch(
                                SemanticRule::Fn3,
                                application,
                                "a binding group names an interface declaration",
                            );
                        };
                        let group = self
                            .behavior
                            .formals
                            .get(&formal)
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                        let bindings = self
                            .declarations
                            .tree
                            .children_with(node, Production::FnBind)?;
                        if bindings.len() != group.members.len() {
                            return self.declarations.behavior_mismatch(SemanticRule::Fn3, node, "a binding group binds every interface member exactly once in declared order");
                        }
                        for (binding, (_, _, name)) in bindings.iter().zip(&group.members) {
                            if self
                                .declarations
                                .deferred_use_at(*binding, crate::DeferredUseRole::FunctionBinding)?
                                .spelling()
                                != name
                            {
                                return self.declarations.behavior_mismatch(
                                    SemanticRule::Fn3,
                                    *binding,
                                    "binding member names follow the interface's declared order",
                                );
                            }
                        }
                        // [FORM-3, GRAM-2] no declaration carries a region
                        // parameter in v0.60, so a binding group captures
                        // none.
                        let regions = Vec::new();
                        self.behavior.actuals.insert(
                            declaration,
                            ActualGroup {
                                node,
                                formal,
                                application,
                                regions,
                                bindings,
                            },
                        );
                    }
                    _ => {}
                }
            }
        }
        self.reject_actual_group_cycles()
    }
    /// Abbreviations must close before instance discovery. A reference in a
    /// member binding's type/function arguments is just as much an expansion
    /// edge as a reference in the binding group's header.
    fn reject_actual_group_cycles(&self) -> Result<(), CheckStop> {
        let mut groups = self.behavior.actuals.iter().collect::<Vec<_>>();
        groups.sort_by_key(|(_, group)| group.node.index());
        let mut edges = vec![Vec::new(); groups.len()];
        for (source, (_, group)) in groups.iter().enumerate() {
            let prefix = self.declarations.tree.path(group.node)?.components();
            for usage in self.declarations.resolved.lexical_uses_under(prefix) {
                let ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Binding,
                } = usage.target()
                else {
                    continue;
                };
                if let Some(target) = groups
                    .iter()
                    .position(|(candidate, _)| **candidate == declaration)
                    && !edges[source].contains(&target)
                {
                    edges[source].push(target);
                }
            }
        }
        for start in 0..groups.len() {
            let mut pending = std::collections::VecDeque::from([(start, vec![start])]);
            let mut visited = vec![false; groups.len()];
            while let Some((source, path)) = pending.pop_front() {
                if visited[source] {
                    continue;
                }
                visited[source] = true;
                for target in &edges[source] {
                    let mut path = path.clone();
                    path.push(*target);
                    if *target == start {
                        let names = path
                            .iter()
                            .map(|index| {
                                self.declarations
                                    .declaration_at(groups[*index].1.node, DeclarationRole::Binding)
                                    .map(|declaration| declaration.spelling().to_owned())
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        return self.declarations.behavior_mismatch(
                            SemanticRule::Fn3,
                            groups[source].1.node,
                            &format!("acyclic binding expansion; cycle: {}", names.join(" -> ")),
                        );
                    }
                    pending.push_back((*target, path));
                }
            }
        }
        Ok(())
    }
    pub(super) fn expand_formal_parameters(
        &self,
        check_context: &CheckContext<'_>,
        application: NodeId,
    ) -> Result<Vec<GenericParameter>, CheckStop> {
        let usage =
            self.declarations
                .use_at(check_context, application, LexicalUseRole::FormalGroup)?;
        let ResolvedTarget::Source {
            declaration,
            class: DeclarationClass::Interface,
        } = usage.target()
        else {
            return self.declarations.behavior_mismatch(
                SemanticRule::Fn3,
                application,
                "a parameter group names an interface declaration",
            );
        };
        let group = self
            .behavior
            .formals
            .get(&declaration)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let arguments = match self.declarations.tree.argument_list(application)? {
            Some(list) => self
                .declarations
                .tree
                .children_with(list, Production::Targ)?,
            None => Vec::new(),
        };
        if arguments.len() != group.parameters.len() {
            return self.declarations.behavior_mismatch(
                SemanticRule::Fn3,
                application,
                "a group application writes one fresh binder per interface header parameter",
            );
        }
        let mut parameters = Vec::new();
        for (argument, parameter) in arguments.into_iter().zip(&group.parameters) {
            let expanded = match parameter {
                GenericParameter::Type { bound, .. } => {
                    let ty = self
                        .declarations
                        .tree
                        .first_child_with(argument, Production::Type)?;
                    let declaration = match ty {
                        Some(ty) if self.declarations.tree.children(ty)?.is_empty() => self
                            .declarations
                            .optional_declaration_at(ty, DeclarationRole::GenericType)?,
                        _ => None,
                    };
                    let Some(declaration) = declaration else {
                        return self.declarations.behavior_mismatch(
                            SemanticRule::Fn3,
                            argument,
                            "a type group parameter is one fresh TYPEID binder",
                        );
                    };
                    GenericParameter::Type {
                        declaration: declaration.id(),
                        bound: *bound,
                    }
                }
                GenericParameter::Const { ty, .. } => {
                    let value = self
                        .declarations
                        .tree
                        .first_child_with(argument, Production::Const)?;
                    let declaration = match value {
                        Some(value) if self.declarations.tree.is_single_token(value) => self
                            .declarations
                            .optional_declaration_at(value, DeclarationRole::ConstGeneric)?,
                        _ => None,
                    };
                    let Some(declaration) = declaration else {
                        return self.declarations.behavior_mismatch(
                            SemanticRule::Fn3,
                            argument,
                            "a const group parameter is one fresh IDENT binder",
                        );
                    };
                    GenericParameter::Const {
                        declaration: declaration.id(),
                        ty: *ty,
                    }
                }
                GenericParameter::Function { .. } => {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                }
            };
            parameters.push(expanded);
        }
        for (member, signature, _) in &group.members {
            parameters.push(GenericParameter::Function {
                key: GenericParameterKey::Member {
                    application,
                    member: *member,
                },
                signature: *signature,
            });
        }
        Ok(parameters)
    }
    /// Select by the written application, never by equal substituted types.
    pub(super) fn enclosing_group(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        formal: DeclarationId,
    ) -> Result<NodeId, CheckStop> {
        if self.declarations.tree.production(node)? == Production::Type
            && self.declarations.tree.argument_list(node)?.is_none()
            && self
                .behavior
                .formals
                .get(&formal)
                .is_some_and(|group| !group.parameters.is_empty())
        {
            return self.declarations.behavior_mismatch(
                self.declarations.cited(SemanticRule::Fn2, SemanticRule::Fn3),
                node,
                "a forwarded group writes its complete type and const application",
            );
        }
        let mut owner = node;
        loop {
            if matches!(
                self.declarations.tree.production(owner)?,
                Production::FnDecl | Production::StructDecl | Production::EnumDecl
            ) {
                break;
            }
            let Some(parent) = self.declarations.tree.parent(owner)? else {
                return self.declarations.behavior_mismatch(
                    SemanticRule::Fn3,
                    node,
                    "the interface application is in scope",
                );
            };
            owner = parent;
        }
        let mut candidates = Vec::new();
        if let Some(generics) = self
            .declarations
            .tree
            .first_child_with(owner, Production::Generics)?
        {
            for parameter in self
                .declarations
                .tree
                .children_with(generics, Production::Gparam)?
            {
                if let Some(application) = self.declarations.tree.group_application(parameter)?
                    && self
                        .declarations
                        .application_formal(check_context, application)?
                        == formal
                {
                    candidates.push(application);
                }
            }
        }
        if let Some(arguments) = self.declarations.tree.argument_list(node)? {
            let written = self
                .declarations
                .tree
                .children_with(arguments, Production::Targ)?;
            let mut keys = Vec::new();
            for argument in written {
                let Some(key) = self
                    .declarations
                    .forwarded_binder(check_context, argument)?
                else {
                    return self.declarations.unforwarded_group_application(node);
                };
                keys.push(key);
            }
            let mut selected = Vec::new();
            for candidate in candidates {
                let parameters = self.expand_formal_parameters(check_context, candidate)?;
                let candidate_keys = parameters
                    .iter()
                    .filter(|parameter| !matches!(parameter, GenericParameter::Function { .. }))
                    .map(|parameter| parameter.key())
                    .collect::<Vec<_>>();
                if candidate_keys == keys {
                    selected.push(candidate);
                }
            }
            if selected.is_empty() {
                return self.declarations.unforwarded_group_application(node);
            }
            candidates = selected;
        }
        let [selected] = candidates.as_slice() else {
            return self.declarations.behavior_mismatch(
                SemanticRule::Fn5,
                node,
                "select one in-scope group; when an interface occurs twice, write its full application",
            );
        };
        Ok(*selected)
    }
    /// Written provenance for the expanded type axis [FORM-8]. Forwarded
    /// type parameters remain opaque even after concrete substitution; a
    /// group abbreviation does not make their hidden regions inferable.
    pub(super) fn behavior_type_sources(
        &self,
        check_context: &CheckContext<'_>,
        ty: NodeId,
    ) -> Result<Vec<NodeId>, CheckStop> {
        self.behavior_type_sources_inner(check_context, ty, &mut Vec::new())
    }
    fn behavior_type_sources_inner(
        &self,
        check_context: &CheckContext<'_>,
        ty: NodeId,
        visiting: &mut Vec<DeclarationId>,
    ) -> Result<Vec<NodeId>, CheckStop> {
        if !self.declarations.tree.names_nominal(ty)? {
            return Ok(vec![ty]);
        }
        let application = match self
            .declarations
            .use_at(check_context, ty, LexicalUseRole::Type)?
            .target()
        {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Binding,
            } => {
                if visiting.contains(&declaration) {
                    return self.declarations.behavior_mismatch(
                        SemanticRule::Fn3,
                        ty,
                        "binding group expansion is acyclic",
                    );
                }
                visiting.push(declaration);
                self.behavior
                    .actuals
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?
                    .application
            }
            ResolvedTarget::Source {
                class: DeclarationClass::Interface,
                ..
            } => ty,
            _ => return Ok(vec![ty]),
        };
        let mut sources = Vec::new();
        if let Some(targs) = self.declarations.tree.argument_list(application)? {
            for argument in self
                .declarations
                .tree
                .children_with(targs, Production::Targ)?
            {
                if let Some(source) = self
                    .declarations
                    .tree
                    .first_child_with(argument, Production::Type)?
                {
                    let mut branch = visiting.clone();
                    sources.extend(self.behavior_type_sources_inner(
                        check_context,
                        source,
                        &mut branch,
                    )?);
                }
            }
        }
        Ok(sources)
    }
}

impl<'unit> DeclarationInventory<'unit> {
    fn formal_source(
        &self,
        key: GenericParameterKey,
    ) -> Result<(DeclarationId, NodeId), CheckStop> {
        let declaration = match key {
            GenericParameterKey::Source(declaration)
            | GenericParameterKey::Member {
                member: declaration,
                ..
            } => declaration,
        };
        let record = self
            .resolved
            .declarations()
            .iter()
            .find(|candidate| {
                candidate.id() == declaration
                    && candidate.role() == DeclarationRole::FunctionParameter
            })
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let node = self
            .tree
            .node_with_path(record.origin().node())
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok((declaration, node))
    }
    fn formal_template(&self, key: GenericParameterKey) -> Result<FunctionTemplate, CheckStop> {
        let (declaration, node) = self.formal_source(key)?;
        Ok(FunctionTemplate {
            declaration,
            node,
            name: self.declaration_spelling(declaration)?,
            generic_parameters: Vec::new(),
        })
    }
    pub(super) fn behavior_mismatch<T>(
        &self,
        rule: SemanticRule,
        node: NodeId,
        requirement: &str,
    ) -> Result<T, CheckStop> {
        // [FN-4] a binding mismatch carries its repair [DIAG-1]; FN-2's
        // argument-kind refusals keep the plain two-sided payload.
        let kind = if rule == SemanticRule::Fn4 {
            SemanticIssueKind::BehaviorArgumentMismatch {
                expected: requirement.to_owned(),
                mechanical_fix: "supply a function whose signature, row and contract meet the formal interface, or weaken the formal interface to what the supplied function declares",
            }
        } else {
            SemanticIssueKind::type_mismatch(requirement, "a nonmatching behavior argument")
        };
        self.issue_node(rule, node, kind)
    }
    /// The binder one written argument of a forwarding interface application
    /// names [FN-3]: a type binder written as a bare TYPEID, or a const binder
    /// written as one IDENT. Every other written form names no binder and
    /// yields `None` before any lookup assumes a name: a literal or a
    /// primitive type records no lexical use to look up.
    fn forwarded_binder(
        &self,
        check_context: &CheckContext<'_>,
        argument: NodeId,
    ) -> Result<Option<GenericParameterKey>, CheckStop> {
        if let Some(ty) = self.tree.first_child_with(argument, Production::Type)? {
            if self.tree.argument_list(ty)?.is_some() || !self.tree.names_nominal(ty)? {
                return Ok(None);
            }
            let usage = self.use_at(check_context, ty, LexicalUseRole::Type)?;
            return Ok(match usage.target() {
                ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::GenericType,
                } => Some(GenericParameterKey::Source(declaration)),
                _ => None,
            });
        }
        let Some(value) = self.tree.first_child_with(argument, Production::Const)? else {
            return Ok(None);
        };
        if !self.tree.is_single_token(value) {
            return Ok(None);
        }
        let uses = self.uses_at_ordered(check_context, value, LexicalUseRole::Const)?;
        let [usage] = uses.as_slice() else {
            return Ok(None);
        };
        Ok(match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::ConstGeneric,
            } => Some(GenericParameterKey::Source(declaration)),
            _ => None,
        })
    }
    /// [FN-3] an interface application in an argument list forwards, in
    /// order, the binders one in-scope introduction of its interface
    /// declares; concrete arguments arrive only through a named binding.
    fn unforwarded_group_application<T>(&self, application: NodeId) -> Result<T, CheckStop> {
        self.issue_node(
            SemanticRule::Fn3,
            application,
            SemanticIssueKind::UnforwardedGroupApplication {
                mechanical_fix: "to forward a group in scope, write in order the binders its `interface` introduction declares; to supply concrete arguments, declare a `binding` for this interface application and write the binding's name in place of the application",
            },
        )
    }
    fn application_formal(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<DeclarationId, CheckStop> {
        let usage = if matches!(
            self.tree.production(node)?,
            Production::PackUse | Production::TypePath
        ) {
            self.use_at(check_context, node, LexicalUseRole::FormalGroup)?
        } else {
            self.use_at(check_context, node, LexicalUseRole::TypeArgument)?
        };
        match usage.target() {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::Interface,
            } => Ok(declaration),
            _ => self.behavior_mismatch(
                SemanticRule::Fn3,
                node,
                "a forwarded group names an interface declaration",
            ),
        }
    }
}

/// The work of forming instances over nested function arguments on this
/// thread, which a compiler test reads.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    #[derive(Clone, Copy, Debug, Default)]
    pub(crate) struct Counts {
        /// The function bindings expanded.
        pub(crate) expansions: usize,
        /// The bytes of text the identities of substitutions took.
        pub(crate) identity_bytes: usize,
    }

    thread_local! {
        static COUNTS: Cell<Counts> = const { Cell::new(Counts { expansions: 0, identity_bytes: 0 }) };
    }

    pub(crate) fn add(change: impl FnOnce(&mut Counts)) {
        let mut counts = COUNTS.get();
        change(&mut counts);
        COUNTS.set(counts);
    }

    pub(crate) fn take() -> Counts {
        COUNTS.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic::model::{CheckedConst, CheckedType};

    #[test]
    fn binding_sites_keep_the_minimum_node_across_registration_order_and_regions() {
        let declaration = |index| DeclarationId::from_index(index).unwrap();
        let node = |index| NodeId::from_index(index).unwrap();
        let ty = GenericParameterKey::Source(declaration(0));
        let function = GenericParameterKey::Member {
            application: node(1),
            member: declaration(1),
        };
        let count = GenericParameterKey::Source(declaration(2));
        let bindings = vec![
            (ty, GenericArgument::Type(CheckedType::Bool)),
            (
                function,
                GenericArgument::Function(FunctionArgument::Source {
                    reference: FunctionReferenceId(0),
                    concrete: true,
                }),
            ),
            (count, GenericArgument::Const(CheckedConst::Value(3))),
        ];
        let arguments = GenericSubstitution::from_bindings(bindings.clone()).unwrap();
        let first_region = arguments
            .clone()
            .with_regions(vec![(declaration(3), declaration(4))]);
        let second_region = arguments
            .clone()
            .with_regions(vec![(declaration(3), declaration(5))]);
        // These source-node pairs model two calls with the same type/function
        // arguments; attached regions do not distinguish their provenance.
        let first_call = [(ty, node(20)), (function, node(21))];
        let second_call = [(function, node(81)), (ty, node(80))];
        let calls = [(&first_region, first_call), (&second_region, second_call)];
        for order in [[0, 1, 0, 1], [1, 0, 1, 0]] {
            let mut sites = BindingSites::default();
            sites.record(&arguments, &[]);
            assert!(sites.by_arguments.is_empty());
            for index in order {
                let (substitution, sources) = &calls[index];
                sites.record(substitution, sources);
            }
            for substitution in [&arguments, &first_region, &second_region] {
                assert_eq!(sites.get(node(99), ty, substitution), node(20));
                assert_eq!(sites.get(node(99), function, substitution), node(21));
                assert_eq!(sites.get(node(99), count, substitution), node(99));
            }
            assert_eq!(sites.by_arguments.len(), 1);
            // Equality remains that of the entire ordered binding vector.
            // A different const argument or order must not share provenance.
            let mut other = bindings.clone();
            other[2].1 = GenericArgument::Const(CheckedConst::Value(4));
            let other = GenericSubstitution::from_bindings(other).unwrap();
            assert_eq!(sites.get(node(99), ty, &other), node(99));
            sites.record(&other, &[(ty, node(10))]);
            assert_eq!(sites.get(node(99), ty, &other), node(10));
            assert_eq!(sites.get(node(99), ty, &arguments), node(20));
            let reversed =
                GenericSubstitution::from_bindings(bindings.iter().copied().rev().collect())
                    .unwrap();
            assert_eq!(sites.get(node(99), ty, &reversed), node(99));
            let another_member = GenericParameterKey::Member {
                application: node(2),
                member: declaration(1),
            };
            assert_eq!(sites.get(node(99), another_member, &arguments), node(99));
        }
    }
}
