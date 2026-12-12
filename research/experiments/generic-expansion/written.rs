//! Expand only resolved, written arguments. This runs before either
//! declaration or instance inventory can supply a substituted vector.
use super::{Argument, CheckContext, CheckStop, DeclarationClass, Dependency, LexicalUseRole,
            NodeId, Production, ResolvedTarget, Template, TypeContext};
use crate::semantic::check::expansion::{self, Head, Names, model::{Graph, Id, Key, Origin}};
use crate::semantic::model::FloatType;
use crate::{BuiltinPreludeId, FixedTerminal};
use std::collections::BTreeSet;

struct Reader<'a, 'unit> {
    cx: &'a TypeContext<'unit>,
    names: Names,
    graph: Graph,
}

impl Reader<'_, '_> {
    fn arguments(&mut self, scope: &CheckContext<'_>, node: NodeId) -> Result<Vec<Id>, CheckStop> {
        self.cx.finite_arguments(scope, node, &mut Vec::new())?.into_iter().map(|arg| {
            match arg {
                Argument::Forward { key, .. } => {
                    let (owner, slot) = self.names.parameters[&key];
                    Ok(self.graph.terms.param(owner, slot))
                }
                Argument::Constructed(child) => self.ty(scope, child),
                Argument::Function { .. } => panic!("unmodeled function argument at {node:?}"),
            }
        }).collect()
    }

    fn ty(&mut self, scope: &CheckContext<'_>, node: NodeId) -> Result<Id, CheckStop> {
        let declarations = self.cx.declarations;
        let tree = &declarations.tree;
        assert_eq!(tree.production(node)?, Production::Type, "unmodeled argument at {node:?}");
        let head = if let Some(integer) = declarations.integer_type(node)? {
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
                ResolvedTarget::Container(id) if crate::container_nominal(id)
                    .is_some_and(|item| item.shape == crate::ContainerShape::Box) => Head::Box,
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::OPTION => Head::Option,
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::RESULT => Head::Result,
                ResolvedTarget::Prelude(id) if id == BuiltinPreludeId::BOOL => Head::Bool,
                _ => panic!("unmodeled type at {node:?}"),
            }
        };
        let args = self.arguments(scope, node)?;
        Ok(self.names.intern(&mut self.graph.terms, head, args))
    }
}

pub(super) fn capture(cx: &TypeContext<'_>, scope: &CheckContext<'_>, templates: &[Template],
                      edges: &[Vec<Dependency>]) -> Result<(), CheckStop> {
    let tree = &cx.declarations.tree;
    let mut reader = Reader {
        cx, names: Names::default(), graph: Graph::new(cx.declarations.resolved.declarations().len()),
    };
    let mut symbolic = Vec::new();
    for template in templates {
        let target = template.declaration.index();
        let mut args = vec![];
        for (slot, &(parameter, _)) in template.parameters.iter().enumerate() {
            reader.names.parameters.insert(parameter, (target, slot));
            args.push(reader.graph.terms.param(target, slot));
        }
        if matches!(tree.production(template.node)?, Production::FnDecl | Production::FnSig) {
            reader.names.functions.insert(target, template.name.clone());
            if args.is_empty() {
                reader.graph.root(Origin::Ordinary(target), Key { target, args });
            } else {
                symbolic.push(Key { target, args });
            }
        }
    }
    let mut sites = BTreeSet::new();
    for (caller, outgoing) in templates.iter().zip(edges) {
        for edge in outgoing {
            let template = &templates[edge.target];
            if template.parameters.is_empty() || tree.production(edge.node)? != Production::Call
                || cx.declarations.call_is_inside_postcondition(edge.node)?
            {
                continue;
            }
            assert!(cx.behavior_call_key(scope, edge.node)?.is_none(), "bound call in direct trace");
            let target = template.declaration.index();
            let site = edge.node.index();
            if !sites.insert((caller.declaration, site, target)) {
                continue;
            }
            let args = reader.arguments(scope, edge.node)?;
            assert_eq!(args.len(), template.parameters.len(), "incomplete written call at {site}");
            // The observer uses FN-6's lexical binder test for origin resets.
            // Graph::apply computes closure separately from the term graph.
            let mut closed = true;
            for arg in cx.finite_arguments(scope, edge.node, &mut Vec::new())? {
                closed &= cx.closed_cycle_argument(scope, caller, &arg)?;
            }
            if closed {
                reader.names.closed.insert(site);
            }
            reader.graph.apply(caller.declaration.index(), site, Key { target, args });
        }
    }
    expansion::written(reader.graph, reader.names, sites.len(), symbolic);
    Ok(())
}
