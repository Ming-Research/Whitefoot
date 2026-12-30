//! FN-6's finite written dependency graph, before any nominal or function
//! instance is materialized. Function-target flow is a finite set closure;
//! it never expands a type expression or evaluates a const argument.

use crate::semantic::check::CheckContext;
use crate::semantic::check::TypeContext;
use crate::semantic::check::repairs::instantiation_cycle_repair;
use std::collections::{HashMap, VecDeque};

use super::written_uses::{Argument, Names, ParameterKind, Place, Template, WrittenUses};
use super::{CheckStop, GenericParameterKey};
use crate::syntax::NodeId;
use crate::{
    DeclarationClass, Production, ResolvedTarget, SemanticCompilerFailure, SemanticIssueKind,
    SemanticRule,
};

struct Dependency {
    target: usize,
    node: NodeId,
    place: Place,
    changed_argument: Option<NodeId>,
}

fn dependency_path(start: usize, finish: usize, edges: &[Vec<Dependency>]) -> Option<Vec<usize>> {
    let mut previous = vec![None; edges.len()];
    let mut seen = vec![false; edges.len()];
    let mut pending = VecDeque::from([start]);
    seen[start] = true;
    while let Some(node) = pending.pop_front() {
        if node == finish {
            let mut path = vec![node];
            let mut cursor = node;
            while let Some(parent) = previous[cursor] {
                path.push(parent);
                cursor = parent;
            }
            path.reverse();
            return Some(path);
        }
        for edge in &edges[node] {
            if !seen[edge.target] {
                seen[edge.target] = true;
                previous[edge.target] = Some(node);
                pending.push_back(edge.target);
            }
        }
    }
    None
}

impl<'unit> TypeContext<'unit> {
    pub(super) fn reject_instantiation_cycles(
        &self,
        check_context: &CheckContext<'_>,
        written: &WrittenUses,
    ) -> Result<(), CheckStop> {
        let templates = &written.templates;
        let by_declaration = &written.by_declaration;
        let mut edges = (0..templates.len())
            .map(|_| Vec::new())
            .collect::<Vec<Vec<Dependency>>>();
        for usage in &written.uses {
            if usage.repeats {
                continue;
            }
            edges[usage.writer].push(Dependency {
                target: usage.target,
                node: usage.node,
                place: usage.place,
                changed_argument: self.changed_cycle_argument(
                    check_context,
                    (&templates[usage.writer], &usage.names),
                    &templates[usage.target],
                    &usage.arguments,
                )?,
            });
        }
        let keys = templates
            .iter()
            .flat_map(|template| &template.parameters)
            .filter_map(|(key, kind)| (*kind == ParameterKind::Function).then_some(*key))
            .collect::<Vec<_>>();
        let key_indices = keys
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect::<HashMap<_, _>>();
        let mut flows = Vec::<(usize, &Argument)>::new();
        for (key, argument) in &written.supplied {
            flows.push((
                *key_indices
                    .get(key)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                argument,
            ));
        }

        // Retain each written binding's application as well as its target:
        // a bound call supplies that application's expanded argument vector.
        // The closure contains only finitely many written applications and
        // never substitutes or constructs a new term.
        let mut targets = vec![Vec::<(usize, NodeId)>::new(); keys.len()];
        loop {
            let mut changed = false;
            for (destination, argument) in &flows {
                let source = match argument {
                    Argument::Forward { key, .. } => {
                        key_indices.get(key).map(|index| targets[*index].clone())
                    }
                    Argument::Function {
                        declaration,
                        application,
                    } => Some(vec![(
                        *by_declaration
                            .get(declaration)
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                        *application,
                    )]),
                    Argument::Constructed(_) => None,
                };
                if let Some(source) = source {
                    for incoming in source {
                        if !targets[*destination].contains(&incoming) {
                            targets[*destination].push(incoming);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (caller, template) in templates.iter().enumerate() {
            let names = Names::of(template);
            for call in self
                .declarations
                .tree
                .descendants_with(template.node, Production::Call)?
            {
                if let Some(key) = self.behavior_call_key(check_context, call)? {
                    let index = *key_indices
                        .get(&key)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    for (target, application) in &targets[index] {
                        let arguments =
                            self.finite_arguments(check_context, *application, &mut Vec::new())?;
                        edges[caller].push(Dependency {
                            target: *target,
                            node: call,
                            place: Place::Own,
                            changed_argument: self.changed_cycle_argument(
                                check_context,
                                (template, &names),
                                &templates[*target],
                                &arguments,
                            )?,
                        });
                    }
                }
            }
            edges[caller].sort_by_key(|edge| (edge.place, edge.node.index(), edge.target));
        }
        for (caller, outgoing) in edges.iter().enumerate() {
            for edge in outgoing {
                let Some(argument) = edge.changed_argument else {
                    continue;
                };
                if let Some(back) = dependency_path(edge.target, caller, &edges) {
                    let mut cycle = vec![templates[caller].name.clone()];
                    cycle.extend(back.into_iter().map(|index| templates[index].name.clone()));
                    return self.declarations.issue_node(
                        SemanticRule::Fn6,
                        edge.node,
                        SemanticIssueKind::PolymorphicRecursion {
                            cycle: cycle.join(" -> "),
                            changed_argument: self.declarations.tree.source_spelling(argument)?,
                            mechanical_fix: instantiation_cycle_repair(),
                        },
                    );
                }
            }
        }
        Ok(())
    }

    fn changed_cycle_argument(
        &self,
        check_context: &CheckContext<'_>,
        (caller, names): (&Template, &Names),
        target: &Template,
        arguments: &[Argument],
    ) -> Result<Option<NodeId>, CheckStop> {
        for (position, argument) in arguments.iter().enumerate() {
            let forwarded = caller
                .parameters
                .get(position)
                .zip(target.parameters.get(position))
                .is_some_and(|(caller, target)| {
                    caller.1 == target.1
                        && matches!(argument, Argument::Forward { key, .. } if names.position(*key) == Some(position))
                });
            if !forwarded && !self.closed_argument(check_context, names, argument)? {
                return Ok(Some(argument.node()));
            }
        }
        Ok(None)
    }

    fn closed_argument(
        &self,
        check_context: &CheckContext<'_>,
        names: &Names,
        argument: &Argument,
    ) -> Result<bool, CheckStop> {
        let is_parameter = |key| names.position(key).is_some();
        if let Argument::Forward { key, .. } = argument {
            return Ok(!is_parameter(*key));
        }
        // Read identities at every depth, including const expressions and
        // nested function specializations. No type or const is evaluated.
        let path = self.declarations.tree.path(argument.node())?.components();
        for usage in self.declarations.resolved.lexical_uses_under(path) {
            let ResolvedTarget::Source { declaration, class } = usage.target() else {
                continue;
            };
            if matches!(
                class,
                DeclarationClass::GenericType
                    | DeclarationClass::ConstGeneric
                    | DeclarationClass::FunctionParameter
            ) && is_parameter(GenericParameterKey::Source(declaration))
            {
                return Ok(false);
            }
            if class == DeclarationClass::Interface {
                let node = self
                    .declarations
                    .tree
                    .node_with_path(usage.origin().node())
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                let selected = self.enclosing_group(check_context, node, declaration)?;
                if self
                    .expand_formal_parameters(check_context, selected)?
                    .iter()
                    .any(|parameter| is_parameter(parameter.key()))
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}
