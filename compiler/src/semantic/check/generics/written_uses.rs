//! The applications a unit's declarations write [FN-6], before any instance
//! is materialized: the one walk that FN-6's cycle judgment and the
//! expansion limit read. It never expands a type expression or evaluates a
//! const argument.

use std::collections::HashMap;
use std::rc::Rc;

use super::{CheckStop, GenericParameter, GenericParameterKey};
use crate::semantic::check::{CheckContext, TypeContext};
use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticRule,
};

/// One source function or nominal, or one PRE-1 declaration.
pub(super) struct Template {
    pub(super) node: NodeId,
    /// The interface record's declaration of a function whose definition is
    /// `node` [MOD-7].
    pub(super) interface: Option<NodeId>,
    pub(super) name: String,
    pub(super) parameters: Vec<(GenericParameterKey, ParameterKind)>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ParameterKind {
    Type,
    Const,
    Function,
}

#[derive(Clone)]
pub(super) enum Argument {
    Forward {
        key: GenericParameterKey,
        node: NodeId,
    },
    Function {
        declaration: DeclarationId,
        application: NodeId,
    },
    Constructed(NodeId),
}

impl Argument {
    pub(super) fn node(&self) -> NodeId {
        match self {
            Self::Forward { node, .. } | Self::Constructed(node) => *node,
            Self::Function { application, .. } => *application,
        }
    }
}

/// The names one writing of a declaration gives its writer's parameters,
/// each with the parameter's position. A function's interface declaration
/// and its definition name them apart, and a group member's signature names
/// them by the group's own binders.
#[derive(Default)]
pub(super) struct Names(HashMap<GenericParameterKey, usize>);

impl Names {
    fn new(keys: impl IntoIterator<Item = GenericParameterKey>) -> Self {
        Self(
            keys.into_iter()
                .enumerate()
                .map(|(at, key)| (key, at))
                .collect(),
        )
    }

    pub(super) fn of(template: &Template) -> Self {
        Self::new(template.parameters.iter().map(|(key, _)| *key))
    }

    /// The position of the writer's parameter `key` names.
    pub(super) fn position(&self, key: GenericParameterKey) -> Option<usize> {
        self.0.get(&key).copied()
    }
}

/// Where a writer writes an application.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Place {
    /// In its declaration.
    Own,
    /// In a member's signature of a group it introduces [FN-3].
    Member,
}

/// One written application of a template by a template's declaration.
pub(super) struct WrittenUse {
    pub(super) writer: usize,
    pub(super) target: usize,
    pub(super) node: NodeId,
    pub(super) arguments: Vec<Argument>,
    pub(super) names: Rc<Names>,
    pub(super) place: Place,
    /// Whether the writing declaration is the interface record's of a
    /// defined function, which repeats what its definition writes [MOD-7].
    pub(super) repeats: bool,
}

pub(super) struct WrittenUses {
    pub(super) templates: Vec<Template>,
    /// In the order of the uses' source nodes.
    pub(super) uses: Vec<WrittenUse>,
    /// Each argument a written application supplies for a function
    /// parameter, wherever it is written.
    pub(super) supplied: Vec<(GenericParameterKey, Argument)>,
    pub(super) by_declaration: HashMap<DeclarationId, usize>,
}

/// One declaration as the writer of the applications in one item.
#[derive(Clone)]
struct Writer {
    template: usize,
    names: Rc<Names>,
    place: Place,
    repeats: bool,
}

impl<'unit> TypeContext<'unit> {
    /// The ordinal of the top-level item that holds `node`.
    fn item_ordinal(&self, node: NodeId) -> Result<u32, CheckStop> {
        self.declarations
            .tree
            .path(node)?
            .components()
            .first()
            .copied()
            .ok_or_else(|| SemanticCompilerFailure::InvalidCanonicalTree.into())
    }

    /// Adds the declaration at `node` as the writer of its own item, and as
    /// one of the members' signatures of each group it introduces.
    fn add_writers(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        writer: Writer,
        writers: &mut HashMap<u32, Vec<Writer>>,
    ) -> Result<(), CheckStop> {
        let tree = &self.declarations.tree;
        if let Some(generics) = tree.first_child_with(node, Production::Generics)? {
            for parameter in tree.children_with(generics, Production::Gparam)? {
                let Some(application) = tree.group_application(parameter)? else {
                    continue;
                };
                let introduced = self.expand_formal_parameters(check_context, application)?;
                let ResolvedTarget::Source { declaration, .. } = self
                    .declarations
                    .use_at(check_context, application, LexicalUseRole::FormalGroup)?
                    .target()
                else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                let group = self
                    .behavior
                    .formals
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                // Each header binder is the writer's parameter that the
                // application's binder at that position declares. A group's
                // members cannot be named in one another's signatures.
                let mut names = Names::default();
                for (binder, introduced) in group.parameters.iter().zip(&introduced) {
                    if let Some(position) = writer.names.position(introduced.key()) {
                        names.0.insert(binder.key(), position);
                    }
                }
                let item = self
                    .declarations
                    .resolved
                    .declaration(declaration)
                    .and_then(|record| record.origin().node().components().first().copied())
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                writers.entry(item).or_default().push(Writer {
                    names: Rc::new(names),
                    place: Place::Member,
                    ..writer.clone()
                });
            }
        }
        writers
            .entry(self.item_ordinal(node)?)
            .or_default()
            .push(writer);
        Ok(())
    }

    /// Every explicit use supplies an instantiation edge, including a
    /// function mentioned only as an argument or a type in a signature.
    /// With `with_interfaces`, the interface declaration of a function with a
    /// definition writes its uses too, each marked as a repeat.
    pub(super) fn written_uses(
        &self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
        with_interfaces: bool,
    ) -> Result<WrittenUses, CheckStop> {
        let mut templates = Vec::new();
        let mut by_declaration = HashMap::new();
        let mut by_item = HashMap::new();
        for node in items {
            let role = match self.declarations.tree.production(*node)? {
                Production::FnDecl | Production::FnSig => DeclarationRole::Function,
                Production::StructDecl => DeclarationRole::Struct,
                Production::EnumDecl => DeclarationRole::Enum,
                _ => continue,
            };
            let declaration = self.declarations.declaration_at(*node, role)?;
            by_declaration.insert(declaration.id(), templates.len());
            by_item.insert(self.item_ordinal(*node)?, templates.len());
            templates.push(Template {
                node: *node,
                interface: None,
                name: declaration.spelling().into(),
                parameters: self.finite_parameters(check_context, *node)?,
            });
        }
        let mut writers = HashMap::<u32, Vec<Writer>>::new();
        for (index, template) in templates.iter().enumerate() {
            let writer = Writer {
                template: index,
                names: Rc::new(Names::of(template)),
                place: Place::Own,
                repeats: false,
            };
            self.add_writers(check_context, template.node, writer, &mut writers)?;
        }
        let interfaces = self.declarations.resolved.interface_functions();
        for function in interfaces.iter().filter(|_| with_interfaces) {
            let Some(index) = function
                .definition()
                .and_then(|definition| by_declaration.get(&definition).copied())
            else {
                continue;
            };
            let node = self
                .declarations
                .resolved
                .declaration(function.declaration())
                .and_then(|record| {
                    self.declarations
                        .tree
                        .node_with_path(record.origin().node())
                })
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            templates[index].interface = Some(node);
            // Which header differs from its definition is [MOD-7]'s to say.
            let parameters = self.finite_parameters(check_context, node)?;
            let writer = Writer {
                template: index,
                names: Rc::new(Names::new(parameters.into_iter().map(|(key, _)| key))),
                place: Place::Own,
                repeats: true,
            };
            self.add_writers(check_context, node, writer, &mut writers)?;
        }

        let mut uses = Vec::new();
        let mut supplied = Vec::new();
        for usage in self.declarations.resolved.lexical_uses() {
            let ResolvedTarget::Source { declaration, class } = usage.target() else {
                continue;
            };
            if !matches!(
                class,
                DeclarationClass::Function
                    | DeclarationClass::NominalType
                    | DeclarationClass::StructConstructor
                    | DeclarationClass::EnumVariant
            ) {
                continue;
            }
            let record = self
                .declarations
                .resolved
                .declaration(declaration)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            // A variant's declaration lies in its enum's item.
            let target = by_declaration
                .get(&declaration)
                .or_else(|| by_item.get(record.origin().node().components().first()?))
                .copied()
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let mut application = self
                .declarations
                .tree
                .node_with_path(usage.origin().node())
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            if self.declarations.tree.production(application)? == Production::Callee {
                application = self
                    .declarations
                    .tree
                    .parent(application)?
                    .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            }
            let writers = usage
                .origin()
                .node()
                .components()
                .first()
                .and_then(|item| writers.get(item))
                .map_or(&[][..], Vec::as_slice);
            let mut pending = vec![(target, application)];
            let mut seen = Vec::new();
            while let Some((target, application)) = pending.pop() {
                if seen.contains(&(target, application)) {
                    continue;
                }
                seen.push((target, application));
                let arguments =
                    self.finite_arguments(check_context, application, &mut Vec::new())?;
                for ((key, kind), argument) in templates[target].parameters.iter().zip(&arguments) {
                    if *kind == ParameterKind::Function {
                        supplied.push((*key, argument.clone()));
                    }
                }
                for argument in &arguments {
                    if let Argument::Function {
                        declaration,
                        application,
                    } = argument
                    {
                        pending.push((
                            *by_declaration
                                .get(declaration)
                                .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                            *application,
                        ));
                    }
                }
                for writer in writers {
                    uses.push(WrittenUse {
                        writer: writer.template,
                        target,
                        node: application,
                        arguments: arguments.clone(),
                        names: Rc::clone(&writer.names),
                        place: writer.place,
                        repeats: writer.repeats,
                    });
                }
            }
        }
        Ok(WrittenUses {
            templates,
            uses,
            supplied,
            by_declaration,
        })
    }

    /// Finiteness uses only written kinds and identities. Validating an
    /// unrelated const parameter's integer domain here would preempt FN-9's
    /// selector-admission ordering. Ordinary template formation still checks
    /// every bound and domain before a program can be accepted.
    pub(super) fn finite_parameters(
        &self,
        check_context: &CheckContext<'_>,
        declaration: NodeId,
    ) -> Result<Vec<(GenericParameterKey, ParameterKind)>, CheckStop> {
        let Some(generics) = self
            .declarations
            .tree
            .first_child_with(declaration, Production::Generics)?
        else {
            return Ok(Vec::new());
        };
        let mut parameters = Vec::new();
        for node in self
            .declarations
            .tree
            .children_with(generics, Production::Gparam)?
        {
            if let Some(signature) = self
                .declarations
                .tree
                .first_child_with(node, Production::FnSig)?
            {
                parameters.push((
                    GenericParameterKey::Source(
                        self.declarations
                            .declaration_at(signature, DeclarationRole::FunctionParameter)?
                            .id(),
                    ),
                    ParameterKind::Function,
                ));
            } else if let Some(application) = self.declarations.tree.group_application(node)? {
                parameters.extend(
                    self.expand_formal_parameters(check_context, application)?
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.key(),
                                match parameter {
                                    GenericParameter::Type { .. } => ParameterKind::Type,
                                    GenericParameter::Const { .. } => ParameterKind::Const,
                                    GenericParameter::Function { .. } => ParameterKind::Function,
                                },
                            )
                        }),
                );
            } else if self
                .declarations
                .tree
                .has_fixed(node, crate::FixedTerminal::Const)?
            {
                parameters.push((
                    GenericParameterKey::Source(
                        self.declarations
                            .declaration_at(node, DeclarationRole::ConstGeneric)?
                            .id(),
                    ),
                    ParameterKind::Const,
                ));
            } else {
                parameters.push((
                    GenericParameterKey::Source(
                        self.declarations
                            .declaration_at(node, DeclarationRole::GenericType)?
                            .id(),
                    ),
                    ParameterKind::Type,
                ));
            }
        }
        Ok(parameters)
    }

    pub(super) fn finite_arguments(
        &self,
        check_context: &CheckContext<'_>,
        application: NodeId,
        visiting: &mut Vec<DeclarationId>,
    ) -> Result<Vec<Argument>, CheckStop> {
        let mut result = Vec::new();
        if let Some(list) = self.declarations.tree.argument_list(application)? {
            for argument in self
                .declarations
                .tree
                .children_with(list, Production::Targ)?
            {
                if let Some(ty) = self
                    .declarations
                    .tree
                    .first_child_with(argument, Production::Type)?
                {
                    if self.declarations.tree.names_nominal(ty)? {
                        match self
                            .declarations
                            .use_at(check_context, ty, LexicalUseRole::Type)?
                            .target()
                        {
                            ResolvedTarget::Source {
                                declaration,
                                class: DeclarationClass::GenericType,
                            } if self.declarations.tree.children(ty)?.is_empty() => {
                                result.push(Argument::Forward {
                                    key: GenericParameterKey::Source(declaration),
                                    node: ty,
                                });
                                continue;
                            }
                            ResolvedTarget::Source {
                                declaration,
                                class: DeclarationClass::Interface,
                            } => {
                                let selected =
                                    self.enclosing_group(check_context, ty, declaration)?;
                                result.extend(
                                    self.expand_formal_parameters(check_context, selected)?
                                        .iter()
                                        .map(|parameter| Argument::Forward {
                                            key: parameter.key(),
                                            node: ty,
                                        }),
                                );
                                continue;
                            }
                            ResolvedTarget::Source {
                                declaration,
                                class: DeclarationClass::Binding,
                            } => {
                                if visiting.contains(&declaration) {
                                    let mut names = visiting
                                        .iter()
                                        .map(|declaration| {
                                            self.declarations.declaration_spelling(*declaration)
                                        })
                                        .collect::<Result<Vec<_>, _>>()?;
                                    names
                                        .push(self.declarations.declaration_spelling(declaration)?);
                                    return self.declarations.behavior_mismatch(
                                        SemanticRule::Fn3,
                                        ty,
                                        &format!(
                                            "acyclic binding groups; cycle {}",
                                            names.join(" -> ")
                                        ),
                                    );
                                }
                                visiting.push(declaration);
                                let group = self
                                    .behavior
                                    .actuals
                                    .get(&declaration)
                                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                                result.extend(self.finite_arguments(
                                    check_context,
                                    group.application,
                                    visiting,
                                )?);
                                for binding in &group.bindings {
                                    result.push(
                                        self.finite_function_argument(check_context, *binding)?,
                                    );
                                }
                                visiting.pop();
                                continue;
                            }
                            _ => {}
                        }
                    }
                    result.push(Argument::Constructed(ty));
                } else if let Some(value) = self
                    .declarations
                    .tree
                    .first_child_with(argument, Production::Const)?
                {
                    if self.declarations.tree.is_single_token(value)
                        && !self.declarations.tree.direct_identifiers(value)?.is_empty()
                        && let ResolvedTarget::Source {
                            declaration,
                            class: DeclarationClass::ConstGeneric,
                        } = self
                            .declarations
                            .use_at(check_context, value, LexicalUseRole::Const)?
                            .target()
                    {
                        result.push(Argument::Forward {
                            key: GenericParameterKey::Source(declaration),
                            node: value,
                        });
                        continue;
                    }
                    result.push(Argument::Constructed(value));
                } else if let Some(function) = self
                    .declarations
                    .tree
                    .first_child_with(argument, Production::FunctionArg)?
                {
                    result.push(self.finite_function_argument(check_context, function)?);
                }
                // Region arguments are alpha-bound, not instantiation keys.
            }
        }
        Ok(result)
    }

    fn finite_function_argument(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
    ) -> Result<Argument, CheckStop> {
        let mut node = node;
        loop {
            let callee = self
                .declarations
                .tree
                .first_child_with(node, Production::Callee)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            if let Some(application) = self.declarations.tree.callee_application(callee)? {
                if self.declarations.tree.argument_list(node)?.is_some() {
                    return self.declarations.behavior_mismatch(
                        self.declarations.cited(SemanticRule::Fn2, SemanticRule::Fn3),
                        node,
                        "a group member has an already instantiated signature",
                    );
                }
                let target = self
                    .declarations
                    .use_at(check_context, application, LexicalUseRole::FormalGroup)?
                    .target();
                let name = self
                    .declarations
                    .deferred_use_at(callee, crate::DeferredUseRole::FunctionMember)?
                    .spelling();
                if let ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Binding,
                } = target
                {
                    let actual = self
                        .behavior
                        .actuals
                        .get(&declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let formal = self
                        .behavior
                        .formals
                        .get(&actual.formal)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let Some(ordinal) = formal
                        .members
                        .iter()
                        .position(|(_, _, member)| member == name)
                    else {
                        return self.declarations.behavior_mismatch(
                            SemanticRule::Fn3,
                            callee,
                            "the group declares the selected member",
                        );
                    };
                    // FN-3 already refused binding-abbreviation cycles. Follow the finite
                    // alias chain without losing the original function's explicit
                    // application: it contributes both target-flow and argument
                    // construction edges to this graph.
                    node = actual.bindings[ordinal];
                    continue;
                }
                let ResolvedTarget::Source {
                    declaration,
                    class: DeclarationClass::Interface,
                } = target
                else {
                    return Ok(Argument::Constructed(node));
                };
                let selected = self.enclosing_group(check_context, application, declaration)?;
                let group = self
                    .behavior
                    .formals
                    .get(&declaration)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let Some((member, _, _)) =
                    group.members.iter().find(|(_, _, member)| member == name)
                else {
                    return Ok(Argument::Constructed(node));
                };
                return Ok(Argument::Forward {
                    key: GenericParameterKey::Member {
                        application: selected,
                        member: *member,
                    },
                    node,
                });
            }
            return Ok(
                match self
                    .declarations
                    .use_at(check_context, callee, LexicalUseRole::FunctionBinding)?
                    .target()
                {
                    ResolvedTarget::Source {
                        declaration,
                        class: DeclarationClass::Function,
                    } => Argument::Function {
                        declaration,
                        application: node,
                    },
                    ResolvedTarget::Source {
                        declaration,
                        class: DeclarationClass::FunctionParameter,
                    } if self.declarations.tree.argument_list(node)?.is_none() => {
                        Argument::Forward {
                            key: GenericParameterKey::Source(declaration),
                            node,
                        }
                    }
                    _ => Argument::Constructed(node),
                },
            );
        }
    }
}
