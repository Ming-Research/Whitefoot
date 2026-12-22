//! The footprint of each statement by itself, nested statements left to
//! their own entries, as the active permission forms it [PAR-1], for the
//! compiler's tests to compare with the new checker's access list.
//!
//! The permission judges only some statement forms and refuses the others
//! before it forms a footprint. Here every statement has one, formed by the
//! same collectors, so that a place an access list leaves out shows at the
//! statement that touches it whatever the permission says of its form.

use super::{
    Access, CheckedFunction, CheckedStatement, Footprint, PermissionSignature, PlaceMap, PlaceRoot, PlaceStep,
    Program, ResolvedPlace, collect_match_dispatch_reads, push_nested_blocks, set_target_place,
};
use crate::NodePath;
use crate::semantic::model::{BindingId, CheckedExpression};

/// One statement's own accesses.
#[derive(Clone, Debug)]
pub(crate) struct OwnFootprint {
    /// The statement's node, and its written condition's where it has one.
    pub(crate) nodes: Vec<NodePath>,
    /// The accesses, or `None` where the active checker does not resolve one.
    pub(crate) accesses: Option<Vec<OwnAccess>>,
}

/// One access of a statement.
#[derive(Clone, Debug)]
pub(crate) struct OwnAccess {
    pub(crate) written: bool,
    /// The root, and each root [SHARE-2] compares as it.
    pub(crate) roots: Vec<PlaceRoot>,
    /// Whether the place is a reference variable itself, the path it holds,
    /// rather than storage a path can be rooted at. A rebound parameter
    /// names both by its binding.
    pub(crate) held: Held,
    pub(crate) path: Vec<PlaceStep>,
}

/// What a binding used as an access's root names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Held {
    Storage,
    Holder,
    Either,
}

/// Every statement's own footprint in `function`, at any depth.
pub(crate) fn own_footprints(function: &CheckedFunction, signatures: &[PermissionSignature]) -> Vec<OwnFootprint> {
    let places = PlaceMap::for_function(function);
    let program = Program::new(&[], signatures);
    let mut footprints = Vec::new();
    let mut blocks = vec![function.body.as_deref().unwrap_or_default()];
    while let Some(block) = blocks.pop() {
        for statement in block {
            footprints.push(own_footprint(&program, &places, statement));
            push_nested_blocks(statement, &mut blocks);
        }
    }
    footprints
}

fn own_footprint(program: &Program<'_>, places: &PlaceMap, statement: &CheckedStatement) -> OwnFootprint {
    let node = statement.statement_path();
    let mut nodes = vec![node.clone()];
    let mut footprint = Footprint::default();
    let value = |footprint: &mut Footprint, value: &CheckedExpression| {
        footprint.absorb(&program.value_footprint(places, value, node));
    };
    match statement {
        CheckedStatement::Let { binding, value: written, .. } => {
            value(&mut footprint, written);
            define(&mut footprint, *binding, node);
        }
        CheckedStatement::DestructuringLet { bindings, value: written, .. } => {
            value(&mut footprint, written);
            for (binding, _, _) in bindings {
                define(&mut footprint, *binding, node);
            }
        }
        CheckedStatement::PropagateLet { binding, scrutinee, .. } => {
            value(&mut footprint, scrutinee);
            define(&mut footprint, *binding, node);
        }
        CheckedStatement::Set { target, value: written, .. } => {
            value(&mut footprint, written);
            set_target_place(places, target, node, &mut footprint);
        }
        CheckedStatement::Evaluate { value: written, .. }
        | CheckedStatement::DropExpression { value: written, .. }
        | CheckedStatement::Return { value: written, .. }
        | CheckedStatement::Give { value: written, .. } => value(&mut footprint, written),
        CheckedStatement::Match { condition, scrutinee, .. }
        | CheckedStatement::ValueMatchLet { condition, scrutinee, .. } => {
            nodes.extend(condition.clone());
            value(&mut footprint, scrutinee);
            collect_match_dispatch_reads(places, scrutinee, node, &mut footprint);
        }
        CheckedStatement::CountedRange { lower, upper, .. } => {
            value(&mut footprint, lower);
            value(&mut footprint, upper);
        }
        CheckedStatement::Atomic { targets, guard, .. } => {
            for expression in targets.iter().flat_map(|target| target.expressions()).chain(guard.as_deref()) {
                value(&mut footprint, expression);
            }
        }
        CheckedStatement::Proof(_)
        | CheckedStatement::Loop { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. } => {}
    }
    let accesses = footprint.unresolved.is_none().then(|| {
        let read = footprint.reads.iter().chain(&footprint.operand_reads).map(|access| (false, access));
        let written = footprint.writes.iter().map(|access| (true, access));
        read.chain(written)
            .map(|(written, access)| own_access(places, written, &access.place))
            .collect()
    });
    OwnFootprint { nodes, accesses }
}

/// A binding a statement defines is a write path [PAR-1].
fn define(footprint: &mut Footprint, binding: BindingId, node: &NodePath) {
    footprint.writes.push(Access {
        place: ResolvedPlace::binding(binding),
        argument: node.clone(),
    });
}

fn own_access(places: &PlaceMap, written: bool, place: &ResolvedPlace) -> OwnAccess {
    let held = match place.root {
        PlaceRoot::Binding(binding) if places.reference_holder(binding).is_some() => {
            // An incoming parameter's entry storage, and an atomic
            // statement's state, are named by the reference's own binding.
            let own = ResolvedPlace::binding(binding);
            let names_itself = places
                .summary(binding)
                .is_some_and(|summary| summary.reference_paths.iter().any(|path| path.root == own.root));
            if names_itself { Held::Either } else { Held::Holder }
        }
        PlaceRoot::Binding(_) | PlaceRoot::Constant(_) => Held::Storage,
    };
    OwnAccess {
        written,
        roots: std::iter::once(place.root)
            .chain(place.atomic_aliases.iter().copied().map(PlaceRoot::Binding))
            .collect(),
        held,
        path: place.path.clone(),
    }
}
