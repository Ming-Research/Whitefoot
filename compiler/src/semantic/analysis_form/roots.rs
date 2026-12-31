//! Roots and places: which root a binding names, which roots an access may
//! reach, and the binding types a root's type comes from.

use std::collections::HashSet;

use super::super::model::{
    BindingId, CheckedFunction, CheckedSetTarget, CheckedStatement, CheckedType,
};
use super::super::places::{PlaceStep, Places};
use super::super::{CheckedPlaceRoot, CheckedResolvedPlace, SemanticCompilerFailure};
use super::Builder;
use crate::ir::{IrNodeId, IrPlace, IrPlaceId, IrRoot, IrRootId, IrRootKey, IrStep, IrValueId};

/// A place being formed: its base root, its steps so far and every root the
/// access may reach.
#[derive(Clone)]
pub(super) struct Parts {
    pub(super) base: IrRootId,
    pub(super) steps: Vec<IrStep>,
    pub(super) possible: Vec<IrRootId>,
}

impl Parts {
    pub(super) fn with(mut self, step: IrStep) -> Self {
        self.steps.push(step);
        self
    }
}

/// The checked type of every binding the function introduces, by binding id:
/// a parameter's, a `let`'s value, a destructured or propagated binder's, a
/// value initializer's result, a match binder's, a counted binder's, an
/// atomic target's referent, and a `set` that declares its binding.
pub(super) fn binding_types(function: &CheckedFunction) -> Vec<Option<CheckedType>> {
    let mut types = vec![None; function.reference_origins.len()];
    let mut record = |binding: BindingId, ty: CheckedType| {
        let index = binding.0 as usize;
        if types.len() <= index {
            types.resize(index + 1, None);
        }
        types[index] = Some(ty);
    };
    for parameter in &function.parameters {
        record(parameter.binding, parameter.ty);
    }
    let mut pending: Vec<&[CheckedStatement]> = function.body.as_deref().into_iter().collect();
    while let Some(statements) = pending.pop() {
        for statement in statements {
            match statement {
                CheckedStatement::Let { binding, value, .. } => record(*binding, value.ty()),
                CheckedStatement::DestructuringLet { bindings, .. } => {
                    for (binding, ty, _) in bindings {
                        record(*binding, *ty);
                    }
                }
                CheckedStatement::PropagateLet {
                    binding, ok_type, ..
                } => record(*binding, *ok_type),
                CheckedStatement::Set {
                    target: CheckedSetTarget::Place(place),
                    ..
                } if place.declares && place.fields.is_empty() => record(place.binding, place.ty),
                CheckedStatement::Match { arms, .. } => {
                    for arm in arms {
                        for binder in &arm.binders {
                            record(binder.binding, binder.ty);
                        }
                        pending.push(&arm.body);
                    }
                }
                CheckedStatement::ValueMatchLet {
                    binding,
                    result_type,
                    arms,
                    ..
                } => {
                    record(*binding, *result_type);
                    for arm in arms {
                        for binder in &arm.binders {
                            record(binder.binding, binder.ty);
                        }
                        pending.push(&arm.body);
                    }
                }
                CheckedStatement::Loop { body, .. } => pending.push(body),
                CheckedStatement::CountedRange {
                    binder,
                    lower,
                    body,
                    ..
                } => {
                    record(*binder, lower.ty());
                    pending.push(body);
                }
                CheckedStatement::Atomic { targets, body, .. } => {
                    for target in targets {
                        record(target.binding, target.state);
                    }
                    pending.push(body);
                }
                CheckedStatement::Set { .. }
                | CheckedStatement::Evaluate { .. }
                | CheckedStatement::DropExpression { .. }
                | CheckedStatement::Proof(_)
                | CheckedStatement::Return { .. }
                | CheckedStatement::Give { .. }
                | CheckedStatement::Break { .. }
                | CheckedStatement::Continue { .. } => {}
            }
        }
    }
    types
}

/// Adds to `rebound` every reference variable `statements` may give another
/// path: each one a `set` names, and each one an atomic statement holds
/// [REF-1, SHARE-2].
pub(super) fn rebound_bindings(statements: &[CheckedStatement], rebound: &mut HashSet<BindingId>) {
    for statement in statements {
        match statement {
            CheckedStatement::Set {
                target: CheckedSetTarget::Place(place),
                ..
            } => {
                rebound.insert(place.binding);
            }
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    rebound_bindings(&arm.body, rebound);
                }
            }
            CheckedStatement::Loop { body, .. } | CheckedStatement::CountedRange { body, .. } => {
                rebound_bindings(body, rebound);
            }
            CheckedStatement::Atomic { targets, body, .. } => {
                rebound.extend(targets.iter().map(|target| target.binding));
                rebound_bindings(body, rebound);
            }
            CheckedStatement::Let { .. }
            | CheckedStatement::DestructuringLet { .. }
            | CheckedStatement::PropagateLet { .. }
            | CheckedStatement::Set { .. }
            | CheckedStatement::Evaluate { .. }
            | CheckedStatement::DropExpression { .. }
            | CheckedStatement::Proof(_)
            | CheckedStatement::Return { .. }
            | CheckedStatement::Give { .. }
            | CheckedStatement::Break { .. }
            | CheckedStatement::Continue { .. } => {}
        }
    }
}

impl Builder<'_> {
    /// Notes the type of a binding no statement declares.
    pub(super) fn name_binding_type(&mut self, binding: BindingId, ty: CheckedType) {
        let index = binding.0 as usize;
        if self.binding_types.len() <= index {
            self.binding_types.resize(index + 1, None);
        }
        self.binding_types[index] = Some(ty);
    }

    /// Whether `binding` is a reference variable: the checker published the
    /// paths it names [`CheckedFunction::reference_origins`].
    pub(super) fn is_holder(&self, binding: BindingId) -> bool {
        self.function
            .reference_origins
            .get(binding.0 as usize)
            .is_some_and(|origins| !origins.is_empty())
    }

    /// The root `key` names, interned on first use with its checked type.
    pub(super) fn root(&mut self, key: IrRootKey) -> Result<IrRootId, SemanticCompilerFailure> {
        if let Some(root) = self.root_ids.get(&key) {
            return Ok(*root);
        }
        let ty = match key {
            IrRootKey::Holder(binding) | IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)) => {
                self.binding_types
                    .get(binding.0 as usize)
                    .copied()
                    .flatten()
                    .ok_or(self.failure)?
            }
            IrRootKey::Storage(CheckedPlaceRoot::Constant(constant)) => {
                let constants = self.inputs.constants;
                constants
                    .get(constant.0 as usize)
                    .filter(|checked| checked.id == constant)
                    .or_else(|| constants.iter().find(|checked| checked.id == constant))
                    .ok_or(self.failure)?
                    .ty
            }
        };
        let ty = self.checked_type(ty)?;
        let root = IrRootId::from_index(self.tables.roots.len()).ok_or(self.failure)?;
        self.tables.roots.push(IrRoot {
            key,
            ty,
            node: None,
        });
        self.root_ids.insert(key, root);
        Ok(root)
    }

    /// Notes the node that introduced `root`, once.
    pub(super) fn introduce(&mut self, root: IrRootId, node: IrNodeId) {
        let root = &mut self.tables.roots[root.index()];
        if root.node.is_none() {
            root.node = Some(node);
        }
    }

    /// A fresh value of `root`'s type, to be one of its contents.
    pub(super) fn content_value(
        &mut self,
        root: IrRootId,
    ) -> Result<IrValueId, SemanticCompilerFailure> {
        let ty = self.tables.types[self.tables.roots[root.index()].ty.index()];
        self.value(ty)
    }

    /// The roots a resolved path may reach: its own root and every state root
    /// [SHARE-2] compares as it.
    fn resolved_roots(
        &mut self,
        place: &CheckedResolvedPlace,
        roots: &mut Vec<IrRootId>,
    ) -> Result<(), SemanticCompilerFailure> {
        let aliases = place
            .atomic_aliases
            .iter()
            .map(|alias| CheckedPlaceRoot::Binding(*alias));
        for root in std::iter::once(place.root).chain(aliases) {
            let root = self.root(IrRootKey::Storage(root))?;
            if !roots.contains(&root) {
                roots.push(root);
            }
        }
        Ok(())
    }

    /// Every root a reference variable may name in the function.
    pub(super) fn holder_roots(
        &mut self,
        binding: BindingId,
    ) -> Result<Vec<IrRootId>, SemanticCompilerFailure> {
        let function = self.function;
        match function.reference_origins.get(binding.0 as usize) {
            Some(places) => self.set_roots(places),
            None => Ok(Vec::new()),
        }
    }

    /// The roots of the state an atomic target's binding is given the path to:
    /// its own, and those of the statement's other targets that may name the
    /// same object [SHARE-2].
    pub(super) fn held_roots(
        &mut self,
        target: BindingId,
    ) -> Result<Vec<IrRootId>, SemanticCompilerFailure> {
        let function = self.function;
        let own = function
            .reference_origins
            .get(target.0 as usize)
            .into_iter()
            .flat_map(Places::covering)
            .find(|place| place.root == CheckedPlaceRoot::Binding(target))
            .ok_or(self.failure)?;
        self.exact_roots([&own])
    }

    /// The roots the places of one set may reach.
    pub(super) fn set_roots(
        &mut self,
        places: &Places,
    ) -> Result<Vec<IrRootId>, SemanticCompilerFailure> {
        places
            .reached_roots()
            .into_iter()
            .map(|root| self.root(IrRootKey::Storage(root)))
            .collect()
    }

    /// The places `steps` below `root` a write here may reach: below every
    /// place a reference variable names anywhere in the function [REF-1], or
    /// below the root itself.
    pub(super) fn reached(
        &self,
        root: CheckedPlaceRoot,
        steps: impl IntoIterator<Item = PlaceStep>,
    ) -> Places {
        let origins = match root {
            CheckedPlaceRoot::Binding(binding) => {
                self.function.reference_origins.get(binding.0 as usize)
            }
            CheckedPlaceRoot::Constant(_) => None,
        };
        match origins.filter(|origins| !origins.is_empty()) {
            Some(origins) => origins.below(steps),
            None => {
                let whole = CheckedResolvedPlace {
                    root,
                    path: Vec::new(),
                    atomic_aliases: Vec::new(),
                };
                self.function.place_sets.one(&whole).below(steps)
            }
        }
    }

    /// The roots of the given exact paths.
    pub(super) fn exact_roots<'p>(
        &mut self,
        places: impl IntoIterator<Item = &'p CheckedResolvedPlace>,
    ) -> Result<Vec<IrRootId>, SemanticCompilerFailure> {
        let mut roots = Vec::new();
        for place in places {
            self.resolved_roots(place, &mut roots)?;
        }
        Ok(roots)
    }

    /// The roots reference variable `binding` may name here: those of the
    /// path it holds now, where this function's flow shows them, and
    /// otherwise every origin the checker published for it.
    pub(super) fn current_roots(
        &mut self,
        binding: BindingId,
    ) -> Result<Vec<IrRootId>, SemanticCompilerFailure> {
        let holder = self.root(IrRootKey::Holder(binding))?;
        let content = self.state.get(holder.index()).copied().flatten();
        match content.and_then(|content| self.targets.get(&content)) {
            Some(roots) => Ok(roots.clone()),
            None => self.holder_roots(binding),
        }
    }

    /// The union of the roots each of `values` may name, where every one of
    /// them is a path whose roots are known.
    pub(super) fn united_targets(
        &self,
        values: impl IntoIterator<Item = Option<IrValueId>>,
    ) -> Option<Vec<IrRootId>> {
        let mut roots = Vec::new();
        for value in values {
            for root in self.targets.get(&value?)? {
                if !roots.contains(root) {
                    roots.push(*root);
                }
            }
        }
        Some(roots)
    }

    /// `to` names what `from` names, where that is known.
    pub(super) fn pass_targets(&mut self, from: IrValueId, to: IrValueId) {
        if let Some(roots) = self.targets.get(&from).cloned() {
            self.targets.insert(to, roots);
        }
    }

    /// The place a binding names: the storage of an owned binding, or the
    /// storage a reference variable's path names, whose possible roots come
    /// from the exact path at this occurrence where there is one, and
    /// otherwise from the path the variable holds here.
    pub(super) fn binding_parts(
        &mut self,
        binding: BindingId,
        exact: Option<&CheckedResolvedPlace>,
    ) -> Result<Parts, SemanticCompilerFailure> {
        if self.is_holder(binding) {
            let base = self.root(IrRootKey::Holder(binding))?;
            let possible = match exact {
                Some(exact) => self.exact_roots([exact])?,
                None => self.current_roots(binding)?,
            };
            Ok(Parts {
                base,
                steps: vec![IrStep::Referent],
                possible,
            })
        } else {
            let base = self.root(IrRootKey::Storage(CheckedPlaceRoot::Binding(binding)))?;
            Ok(Parts {
                base,
                steps: Vec::new(),
                possible: vec![base],
            })
        }
    }

    /// The path a reference variable itself holds, as a place.
    pub(super) fn holder_parts(
        &mut self,
        binding: BindingId,
    ) -> Result<Parts, SemanticCompilerFailure> {
        let base = self.root(IrRootKey::Holder(binding))?;
        Ok(Parts {
            base,
            steps: Vec::new(),
            possible: vec![base],
        })
    }

    /// The place a resolved root names.
    pub(super) fn place_root_parts(
        &mut self,
        root: CheckedPlaceRoot,
        exact: Option<&CheckedResolvedPlace>,
    ) -> Result<Parts, SemanticCompilerFailure> {
        match root {
            CheckedPlaceRoot::Binding(binding) => self.binding_parts(binding, exact),
            CheckedPlaceRoot::Constant(_) => {
                let base = self.root(IrRootKey::Storage(root))?;
                Ok(Parts {
                    base,
                    steps: Vec::new(),
                    possible: vec![base],
                })
            }
        }
    }

    pub(super) fn place(&mut self, parts: Parts) -> Result<IrPlaceId, SemanticCompilerFailure> {
        let place = IrPlaceId::from_index(self.tables.places.len()).ok_or(self.failure)?;
        self.tables.places.push(IrPlace {
            base: parts.base,
            steps: parts.steps,
            possible_roots: parts.possible,
        });
        Ok(place)
    }
}
