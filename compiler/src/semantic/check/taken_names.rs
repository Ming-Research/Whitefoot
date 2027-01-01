//! The names a contract restated into a function may not take [MOD-7,
//! TYPE-6], by the resolver's records. Only the repair that offers such a
//! restatement reads them, so they are indexed when a rejection first asks
//! and once for the whole check.

use std::collections::{BTreeMap, HashMap};
use std::ops::Bound;

use crate::semantic::analysis_form::Taken;
use crate::semantic::model::CheckedFunction;
use crate::semantic::tree::TreeView;
use crate::{
    DeclarationClass, DeclarationId, DeclarationRole, ModuleId, NodePath, Production,
    ResolvedSyntaxUnit, SourceId,
};

pub(super) struct TakenNames {
    /// The interface declaration of each definition that has one [MOD-7].
    interfaces: HashMap<DeclarationId, DeclarationId>,
    /// Each `define`, `const` generic, range clause name and invariant name,
    /// by the node that declares it, so that a function item's are the ones
    /// below its path; the flag is set for the two kinds of invariant name.
    declared: BTreeMap<Vec<u32>, Vec<(bool, String)>>,
    /// Each variable a range clause binds, by the node that declares it.
    bound: BTreeMap<Vec<u32>, Vec<String>>,
    /// The binders of each declaration's routes [REL-3].
    routes: HashMap<NodePath, Vec<String>>,
    /// The top-level values of each module [TYPE-6]: a named constant, seen
    /// by its whole module, and an alias of a constant or a module, seen by
    /// the one file named here [MOD-4].
    modules: HashMap<ModuleId, Vec<(Option<SourceId>, String)>>,
}

impl TakenNames {
    pub(super) fn collect(resolved: &ResolvedSyntaxUnit, tree: &TreeView<'_>) -> Self {
        #[cfg(test)]
        crate::semantic::kernel::tallies::add(crate::semantic::kernel::tallies::Tally::NameIndex);
        let interfaces = resolved
            .interface_functions()
            .iter()
            .filter_map(|function| Some((function.definition()?, function.declaration())))
            .collect();
        let mut declared: BTreeMap<Vec<u32>, Vec<(bool, String)>> = BTreeMap::new();
        let mut modules: HashMap<ModuleId, Vec<_>> = HashMap::new();
        let mut bound: BTreeMap<Vec<u32>, Vec<String>> = BTreeMap::new();
        for record in resolved.declarations() {
            let spelling = record.spelling();
            // An alias takes its target's classes, so this leaves out an
            // alias of a function, which is no value.
            let value = record.classes().iter().any(|class| {
                matches!(
                    class,
                    DeclarationClass::NamedConst | DeclarationClass::Module
                )
            });
            if value
                && spelling.starts_with(|first: char| first.is_ascii_lowercase())
                && let Some(module) = record.module()
            {
                let alias = record.role() == DeclarationRole::Alias;
                let file = alias.then(|| record.origin().coordinate().source());
                modules
                    .entry(module)
                    .or_default()
                    .push((file, spelling.to_owned()));
            }
            let node = record.origin().node();
            if record.role() == DeclarationRole::RangeBinder {
                bound
                    .entry(node.components().to_vec())
                    .or_default()
                    .push(spelling.to_owned());
            }
            let invariant = match record.role() {
                DeclarationRole::Invariant | DeclarationRole::RangeFact => true,
                DeclarationRole::ConstGeneric => false,
                // A `let` of the body is not visible in the contract.
                DeclarationRole::Let
                    if tree.node_with_path(node).is_some_and(|node| {
                        matches!(tree.production(node), Ok(Production::ContractDefine))
                    }) =>
                {
                    false
                }
                _ => continue,
            };
            declared
                .entry(node.components().to_vec())
                .or_default()
                .push((invariant, spelling.to_owned()));
        }
        let mut routes: HashMap<NodePath, Vec<String>> = HashMap::new();
        for clause in resolved.postconditions() {
            let binders = clause.fields.iter();
            routes
                .entry(clause.function.clone())
                .or_default()
                .extend(binders.map(|field| field.candidate.spelling.clone()));
        }
        Self {
            interfaces,
            declared,
            bound,
            routes,
            modules,
        }
    }

    /// What a contract restated into `function` may not take: what its
    /// definition and, where an interface declares it too, that declaration
    /// declare and see.
    pub(super) fn of(
        &self,
        resolved: &ResolvedSyntaxUnit,
        tree: &TreeView<'_>,
        function: &CheckedFunction,
    ) -> Taken {
        let definition = function.declaration;
        let records = [Some(definition), self.interfaces.get(&definition).copied()]
            .into_iter()
            .flatten()
            .filter_map(|id| resolved.declaration(id))
            .map(|record| record.origin())
            .collect::<Vec<_>>();
        let mut taken = Taken::default();
        for origin in &records {
            let item = origin.node().components();
            for (invariant, name) in below(&self.declared, item) {
                let names = if *invariant {
                    &mut taken.invariants
                } else {
                    &mut taken.values
                };
                names.push(name.clone());
            }
            // A body's loop invariants bind variables where no definition is
            // visible [REL-3]; the contract's clauses bind them beside one.
            let contract = tree
                .node_with_path(origin.node())
                .and_then(|node| {
                    tree.first_child_with(node, Production::ContractBlock)
                        .ok()?
                })
                .and_then(|block| tree.path(block).ok());
            if let Some(contract) = contract {
                let names = below(&self.bound, contract.components());
                taken.clause_variables.extend(names.cloned());
            }
            let binders = self.routes.get(origin.node()).into_iter().flatten();
            taken.result_names.extend(binders.cloned());
        }
        let results = records
            .first()
            .and_then(|origin| tree.node_with_path(origin.node()))
            .and_then(|node| tree.children_with(node, Production::ResultBinding).ok())
            .unwrap_or_default();
        for binding in results {
            if let Ok(written) = tree.source_spelling(binding)
                && let Some((name, _)) = written.split_once(':')
            {
                taken.result_names.push(name.trim().to_owned());
            }
        }
        let seen = self.modules.get(&function.module).into_iter().flatten();
        taken.module_values.extend(
            seen.filter(|(file, _)| {
                file.is_none_or(|file| {
                    records
                        .iter()
                        .any(|origin| origin.coordinate().source() == file)
                })
            })
            .map(|(_, name)| name.clone()),
        );
        taken
    }
}

/// The names declared at nodes at or below `path`.
fn below<'a, T>(
    names: &'a BTreeMap<Vec<u32>, Vec<T>>,
    path: &'a [u32],
) -> impl Iterator<Item = &'a T> {
    names
        .range::<[u32], _>((Bound::Included(path), Bound::Unbounded))
        .take_while(move |(node, _)| node.starts_with(path))
        .flat_map(|(_, names)| names)
}
