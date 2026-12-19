//! Expand only resolved, written arguments. This runs before either
//! declaration or instance inventory can supply a substituted vector.
use super::{Argument, CheckContext, CheckStop, DeclarationClass, DeclarationId, DeclarationRole, Dependency,
            GenericParameterKey, LexicalUseRole, NodeId, ParameterKind, Production, ResolvedTarget,
            Template, TypeContext};
use crate::semantic::check::expansion::{self, Head, Names, integer_max,
                                        model::{ConstError, Graph, Id, Key, Origin, Term}};
use crate::semantic::model::{CheckedValue, FloatType, IntegerType};
use crate::syntax::terminal::TerminalPredicate;
use crate::{BuiltinPreludeId, FixedTerminal};
use std::collections::{BTreeSet, HashMap};

type Parameters = [(GenericParameterKey, ParameterKind)];

struct Reader<'a, 'unit> {
    cx: &'a TypeContext<'unit>,
    templates: &'a [Template],
    by_declaration: HashMap<DeclarationId, usize>,
    constants: HashMap<DeclarationId, (IntegerType, u64)>,
    names: Names,
    graph: Graph,
    errors: Vec<ConstError>,
}

impl<'a> Reader<'a, '_> {
    fn parameters(&self, declaration: DeclarationId) -> &'a Parameters {
        let templates = self.templates;
        self.by_declaration.get(&declaration).map_or(&[][..], |&index| templates[index].parameters.as_slice())
    }

    fn position(&mut self, node: NodeId) -> Result<(), CheckStop> {
        let coordinate = self.cx.declarations.tree.coordinate(node)?;
        let bundle = self.cx.declarations.resolved.syntax().classified_bundle().source_bundle();
        let file = bundle.file(coordinate.source()).unwrap();
        self.names.positions.entry(node.index()).or_insert_with(||
            (file.logical_path().as_str().to_owned(), coordinate.start().value()));
        Ok(())
    }

    // The target's expanded parameters type each const literal.
    fn arguments(&mut self, scope: &CheckContext<'_>, node: NodeId, parameters: &Parameters)
        -> Result<Vec<Id>, CheckStop>
    {
        let mut result = Vec::new();
        for (index, arg) in self.cx.finite_arguments(scope, node, &mut Vec::new())?.into_iter().enumerate() {
            result.push(match arg {
                Argument::Forward { key, .. } => self.names.parameter(&mut self.graph.terms, key),
                Argument::Function { declaration, application } => {
                    // A function written in this argument list is a supply
                    // site of its own. A binding's member is written elsewhere.
                    self.names.supplies.entry(application.index()).or_default().insert((node.index(), index));
                    let kinds = self.parameters(declaration);
                    let args = self.arguments(scope, application, kinds)?;
                    self.graph.terms.intern(Term::Function(Key { target: declaration.index(), args }))
                }
                Argument::Constructed(child) => match self.cx.declarations.tree.production(child)? {
                    Production::Type => self.ty(scope, child)?,
                    Production::Const => {
                        let ty = match parameters.get(index).copied() {
                            Some((GenericParameterKey::Source(declaration), ParameterKind::Const)) => {
                                self.names.const_types.get(&declaration).copied()
                            }
                            // TYPE-9 constant capacities are u64. Storage
                            // shapes have no source template parameter row.
                            None if index == 1 && parameters.is_empty()
                                && self.cx.declarations.tree.production(node)? == Production::Type =>
                                Some(IntegerType::U64),
                            _ => None,
                        };
                        match ty {
                            Some(ty) => self.constant(scope, child, ty)?,
                            None => self.names.opaque(&mut self.graph.terms, "written const"),
                        }
                    }
                    _ => self.names.opaque(&mut self.graph.terms, "written argument"),
                },
            });
        }
        Ok(result)
    }

    // CONST-1's one operation over two terms, read from the written tokens.
    fn constant(&mut self, scope: &CheckContext<'_>, node: NodeId, ty: IntegerType) -> Result<Id, CheckStop> {
        let declarations = self.cx.declarations;
        let tree = &declarations.tree;
        let identifiers = tree.direct_identifiers(node)?;
        let mut terminals = tree.direct_tokens_matching(node, &[TerminalPredicate::Digits])?;
        terminals.extend(identifiers.iter().copied());
        terminals.sort_unstable();
        let uses = declarations.uses_at_ordered(scope, node, LexicalUseRole::Const)?;
        let tag = self.names.tag(Head::Integer(ty));
        let max = integer_max(ty);
        let mut operands = Vec::new();
        let mut literal = None;
        for terminal in &terminals {
            operands.push(match identifiers.iter().position(|entry| entry == terminal) {
                None => {
                    let digits = std::str::from_utf8(tree.token_bytes(*terminal)?).unwrap();
                    let value: u64 = digits.parse().unwrap();
                    literal = Some(value);
                    self.graph.terms.intern(Term::Value(tag, value))
                }
                Some(ordinal) => match uses[ordinal].target() {
                    ResolvedTarget::Source { declaration, class: DeclarationClass::ConstGeneric } => {
                        self.names.parameter(&mut self.graph.terms, GenericParameterKey::Source(declaration))
                    }
                    ResolvedTarget::Source { declaration, class: DeclarationClass::NamedConst } => {
                        let Some(&(declared, bits)) = self.constants.get(&declaration) else {
                            return Ok(self.names.opaque(&mut self.graph.terms, "const initializer"));
                        };
                        if declared != ty || bits > max {
                            return Ok(self.names.opaque(&mut self.graph.terms, "const domain"));
                        }
                        self.graph.terms.intern(Term::Value(tag, bits))
                    }
                    _ => return Ok(self.names.opaque(&mut self.graph.terms, "const name")),
                },
            });
        }
        let Some(operator) = tree.first_child_with(node, Production::InfixOp)? else {
            let [value] = operands[..] else { return Ok(self.names.opaque(&mut self.graph.terms, "const form")) };
            if let Some(n) = literal && n > max {
                self.errors.push(ConstError { site: node.index(), value: Some(n) });
            }
            return Ok(value);
        };
        let [left, right] = operands[..] else { return Ok(self.names.opaque(&mut self.graph.terms, "const form")) };
        let token = tree.direct_token_indices(operator)?[0];
        let op = char::from(tree.token_bytes(token)?[0]);
        Ok(match self.graph.terms.operation(tag, max, op, left, right, node.index()) {
            Ok(id) => id,
            Err(error) => {
                self.errors.push(error);
                self.graph.terms.intern(Term::Value(tag, u64::MAX))
            }
        })
    }

    fn ty(&mut self, scope: &CheckContext<'_>, node: NodeId) -> Result<Id, CheckStop> {
        let declarations = self.cx.declarations;
        let tree = &declarations.tree;
        let head = if tree.production(node)? != Production::Type {
            return Ok(self.names.opaque(&mut self.graph.terms, "written argument"));
        } else if let Some(integer) = declarations.integer_type(node)? {
            Head::Integer(integer)
        } else if tree.has_fixed(node, FixedTerminal::Unit)? {
            Head::Unit
        } else if tree.has_fixed(node, FixedTerminal::F32)? {
            Head::Float(FloatType::F32)
        } else if tree.has_fixed(node, FixedTerminal::F64)? {
            Head::Float(FloatType::F64)
        } else {
            match declarations.use_at(scope, node, LexicalUseRole::Type)?.target() {
                ResolvedTarget::Source { declaration, class: DeclarationClass::NominalType } => {
                    Head::Nominal(declaration)
                }
                ResolvedTarget::Container(id) => match crate::container_nominal(id).map(|item| item.shape) {
                    Some(crate::ContainerShape::Box) => Head::Box,
                    Some(shape) => Head::Storage(shape),
                    None => return Ok(self.names.opaque(&mut self.graph.terms, "storage declaration")),
                },
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::OPTION => Head::Option,
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::RESULT => Head::Result,
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::BOOL => Head::Bool,
                _ => return Ok(self.names.opaque(&mut self.graph.terms, "written type")),
            }
        };
        let kinds: &Parameters = match head {
            Head::Nominal(declaration) => self.parameters(declaration),
            _ => &[],
        };
        let args = self.arguments(scope, node, kinds)?;
        Ok(self.names.intern(&mut self.graph.terms, head, args))
    }

    // FN-6's binder test, for the observer's origin resets.
    fn closed(&mut self, scope: &CheckContext<'_>, caller: &Template, site: NodeId) -> Result<(), CheckStop> {
        let mut closed = true;
        for arg in self.cx.finite_arguments(scope, site, &mut Vec::new())? {
            closed &= self.cx.closed_cycle_argument(scope, caller, &arg)?;
        }
        if closed {
            self.names.closed.insert(site.index());
        }
        Ok(())
    }
}

pub(super) fn capture(cx: &TypeContext<'_>, scope: &CheckContext<'_>, templates: &[Template],
                      edges: &[Vec<Dependency>]) -> Result<(), CheckStop> {
    let tree = &cx.declarations.tree;
    // CONST-2 primitive initializers are literals or other named constants.
    // Read them from the source in dependency order. At this point the
    // checker has neither a constant table nor an inventory of instances.
    let mut constants = HashMap::new();
    for node in cx.declarations.constant_order(&cx.declarations.item_declarations()?)? {
        let Some(ty) = tree.first_child_with(node, Production::Type)? else { continue };
        if cx.declarations.integer_type(ty)?.is_none() {
            continue;
        }
        let Some(value) = tree.first_child_with(node, Production::Cvalue)? else { continue };
        let id = cx.declarations.declaration_at(node, DeclarationRole::NamedConst)?.id();
        if let Some(literal) = tree.direct_token_with(value, TerminalPredicate::Literal)? {
            if let CheckedValue::Integer { ty, bits } = cx.declarations.parse_literal(value, literal)? {
                constants.insert(id, (ty, bits));
            }
        } else if tree.direct_token_with(value, TerminalPredicate::Identifier)?.is_some()
            && let ResolvedTarget::Source { declaration, class: DeclarationClass::NamedConst } =
                cx.declarations.use_at(scope, value, LexicalUseRole::ConstValue)?.target()
            && let Some(&previous) = constants.get(&declaration)
        {
            constants.insert(id, previous);
        }
    }
    let mut reader = Reader {
        cx, templates, constants,
        by_declaration: templates.iter().enumerate().map(|(index, t)| (t.declaration, index)).collect(),
        names: Names::default(),
        graph: Graph::new(cx.declarations.resolved.declarations().len()),
        errors: Vec::new(),
    };
    // The checker forms each template's parameters after this graph, so read
    // a const parameter's type where it is written.
    for template in templates {
        let Some(generics) = tree.first_child_with(template.node, Production::Generics)? else { continue };
        for node in tree.children_with(generics, Production::Gparam)? {
            if !tree.has_fixed(node, FixedTerminal::Const)? {
                continue;
            }
            let declaration = cx.declarations.declaration_at(node, DeclarationRole::ConstGeneric)?.id();
            if let Some(ty) = tree.first_child_with(node, Production::Type)?
                && let Some(integer) = cx.declarations.integer_type(ty)?
            {
                reader.names.const_types.insert(declaration, integer);
            }
        }
    }
    let mut symbolic = Vec::new();
    for template in templates {
        let target = template.declaration.index();
        let mut args = vec![];
        for (slot, &(parameter, _)) in template.parameters.iter().enumerate() {
            reader.names.parameters.insert(parameter, (target, slot));
            args.push(reader.graph.terms.param(target, slot));
        }
        reader.names.functions.insert(target, template.name.clone());
        let callable = matches!(tree.production(template.node)?, Production::FnDecl | Production::FnSig);
        if callable {
            reader.names.callables.insert(target);
        }
        // A nominal's own declaration roots its field requests, as a function's
        // roots its calls.
        if args.is_empty() {
            reader.graph.root(Origin::Ordinary(target), Key { target, args });
        } else if callable {
            symbolic.push(Key { target, args });
        } else {
            // Both selector preparation and ordinary nominal validation
            // form the canonical nominal and check its fields.
            reader.graph.root(Origin::Symbolic(target), Key { target, args });
        }
    }
    // A binding group's member is materialized where the binding is written.
    let mut groups: Vec<_> = cx.behavior.actuals.values().collect();
    groups.sort_by_key(|group| group.node.index());
    for group in groups {
        for &binding in &group.bindings {
            let Argument::Function { declaration, application } = cx.finite_function_argument(scope, binding)?
            else {
                *reader.names.unmodeled.entry("binding".into()).or_default() += 1;
                continue;
            };
            let kinds = reader.parameters(declaration);
            let args = reader.arguments(scope, application, kinds)?;
            reader.position(binding)?;
            reader.names.bindings.insert(binding.index());
            reader.graph.root(Origin::Site(binding.index()), Key { target: declaration.index(), args });
        }
    }
    let mut sites = BTreeSet::new();
    for (caller, outgoing) in templates.iter().zip(edges) {
        let in_nominal = matches!(tree.production(caller.node)?, Production::StructDecl | Production::EnumDecl);
        let mut start = 0;
        while start < outgoing.len() {
            let mut node = outgoing[start].node;
            let group: Vec<&Dependency> = outgoing[start..].iter().take_while(|edge| edge.node == node).collect();
            start += group.len();
            // The lexical uses of the owner and member of an enum
            // constructor both denote the same application at the Call.
            if tree.production(node)? == Production::PackUse {
                let mut parent = tree.parent(node)?;
                while let Some(ancestor) = parent {
                    if tree.production(ancestor)? == Production::Call {
                        if tree.is_constructor_call(ancestor)? {
                            node = ancestor;
                        }
                        break;
                    }
                    parent = tree.parent(ancestor)?;
                }
            }
            let site = node.index();
            let production = tree.production(node)?;
            let postcondition =
                production == Production::Call && cx.declarations.call_is_inside_postcondition(node)?;
            let nominal = matches!(tree.production(templates[group[0].target].node)?,
                                   Production::StructDecl | Production::EnumDecl);
            // A destructuring let names the type of the consumed value.
            // It neither supplies new type arguments nor requests an instance.
            if nominal && production == Production::LetStmt {
                continue;
            }
            let unmodeled = match production {
                Production::Call if postcondition => Some("postcondition".to_owned()),
                Production::Call | Production::FunctionArg | Production::FnBind => None,
                _ if nominal => None,
                _ => Some(format!("other use {production:?}")),
            };
            if let Some(kind) = unmodeled {
                *reader.names.unmodeled.entry(kind).or_default() += group.len();
                continue;
            }
            if production == Production::Call && let Some(key) = cx.behavior_call_key(scope, node)? {
                let Some(slot) = caller.parameters.iter().position(|(held, _)| *held == key) else {
                    *reader.names.unmodeled.entry("bound slot".into()).or_default() += 1;
                    continue;
                };
                let possible = group.iter().map(|edge| templates[edge.target].declaration.index()).collect();
                reader.position(node)?;
                reader.names.kinds.insert(site, "bound");
                reader.graph.bound(caller.declaration.index(), site, slot, possible);
                continue;
            }
            for edge in group {
                let template = &templates[edge.target];
                let target = template.declaration.index();
                // An ordinary call adds no instance, and an operand-directed
                // operation writes no arguments. A supplied function is always
                // a request, even with no parameters.
                // A constructor written as a call is a nominal use.
                if !nominal && production == Production::Call && template.parameters.is_empty() {
                    continue;
                }
                if !nominal && production == Production::Call && tree.argument_list(node)?.is_none() {
                    reader.position(node)?;
                    reader.names.operands.insert(site, (caller.declaration.index(), target, template.parameters.len()));
                    reader.names.kinds.insert(site, "operand");
                    sites.insert((caller.declaration, site, target));
                    continue;
                }
                // A nongeneric nominal has its one instance. A constructor that
                // writes no arguments takes them from its operands.
                if nominal && template.parameters.is_empty() {
                    continue;
                }
                let args = reader.arguments(scope, node, &template.parameters)?;
                if args.len() != template.parameters.len() {
                    let kind = if nominal { "nominal arity" } else { "arity" };
                    *reader.names.unmodeled.entry(format!("{kind} {}", template.name)).or_default() += 1;
                    continue;
                }
                if !sites.insert((caller.declaration, site, target)) {
                    continue;
                }
                reader.closed(scope, caller, node)?;
                reader.position(node)?;
                // A field's type is requested by the nominal it is written in.
                let kind = match production {
                    _ if nominal && in_nominal => "field",
                    _ if nominal => "nominal",
                    Production::Call => "call",
                    _ => "supply",
                };
                if nominal {
                    reader.names.owners.insert(site, caller.declaration.index());
                    if !in_nominal && !caller.parameters.is_empty() {
                        let mut child = node;
                        while let Some(parent) = tree.parent(child)? {
                            if parent == caller.node {
                                if matches!(tree.production(child)?, Production::ParamList | Production::ResultBinding) {
                                    let owner = caller.declaration.index();
                                    let formals = (0..caller.parameters.len())
                                        .map(|i| reader.graph.terms.param(owner, i)).collect();
                                    reader.names.headers.entry(owner).or_default().push((
                                        Key { target: owner, args: formals }, site, Key { target, args: args.clone() }
                                    ));
                                }
                                break;
                            }
                            child = parent;
                        }
                    }
                }
                reader.names.kinds.insert(site, kind);
                reader.graph.apply(caller.declaration.index(), site, Key { target, args });
            }
        }
    }
    expansion::written(reader.graph, reader.names, sites.len(), symbolic, reader.errors);
    Ok(())
}
