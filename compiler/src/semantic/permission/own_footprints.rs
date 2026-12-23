//! The footprint of each statement by itself, nested statements left to
//! their own entries, as the active permission forms it [PAR-1], for the
//! compiler's tests to compare with the new checker's access list.
//!
//! The permission judges only some statement forms and refuses the others
//! before it forms a footprint. Here every statement has one, formed by the
//! same collectors, so that a place an access list leaves out shows at the
//! statement that touches it whatever the permission says of its form.
//!
//! Two kinds of access the active collectors form are left out, since the
//! draft counts neither: the read of a referent an operand only names
//! (`leave_out_named`), and the write of the referents a rebound reference
//! variable names (`leave_out_rebound`).
//!
//! The active collectors reach a shared map's entry, or its set of entries,
//! by a subscript below the root of its atomic target's binding. In the new
//! checker that root is the entry or the set itself, so the subscript is left
//! out of the path (`own_access`).

use super::{
    Access, CheckedFunction, CheckedStatement, Footprint, PermissionSignature, PlaceMap, PlaceRoot, PlaceStep,
    Program, ResolvedPlace, collect_match_dispatch_reads, push_nested_blocks, set_target_place, visit_read_bindings,
};
use crate::NodePath;
use crate::semantic::model::{BindingId, CheckedExpression, CheckedSetTarget, expression_children};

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
    /// The reference variable of several places the access may go through,
    /// with the steps below what the variable names.
    pub(crate) through: Option<(BindingId, Vec<PlaceStep>)>,
    /// The reference variable of several places whose key set the access may
    /// read [SHARE-2].
    pub(crate) key_set_of: Option<BindingId>,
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
        let mut own = program.value_footprint(places, value, node);
        leave_out_named(places, value, false, &mut own);
        footprint.absorb(&own);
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
            let before = footprint.writes.len();
            set_target_place(places, target, node, &mut footprint);
            leave_out_rebound(places, target, before, &mut footprint);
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
            for expression in targets.iter().flat_map(|target| target.expressions()) {
                footprint.absorb(&program.value_footprint(places, expression, node));
            }
            if let Some(guard) = guard {
                value(&mut footprint, guard);
            }
        }
        CheckedStatement::Proof(_)
        | CheckedStatement::Loop { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. } => {}
    }
    let named = several(places, statement);
    let accesses = footprint.unresolved.is_none().then(|| {
        let read = footprint.reads.iter().chain(&footprint.operand_reads).map(|access| (false, access));
        let written = footprint.writes.iter().map(|access| (true, access));
        read.chain(written)
            .map(|(written, access)| own_access(places, &named, written, &access.place))
            .collect()
    });
    OwnFootprint { nodes, accesses }
}

/// Takes out of `footprint` one read of each place a reference `expression`
/// names whole has: the active collectors add it for the operand, and naming
/// a referent reads none of it [REF-1]. `key` says that `expression` is a subscript, which only
/// a shared map takes a reference for.
fn leave_out_named(places: &PlaceMap, expression: &CheckedExpression, key: bool, footprint: &mut Footprint) {
    if let CheckedExpression::Binding { binding, .. } = expression
        && places.is_reference(*binding)
        && !key
    {
        for place in places.resolve(PlaceRoot::Binding(*binding), &[]) {
            if let Some(found) = footprint.operand_reads.iter().position(|access| access.place == place) {
                footprint.operand_reads.remove(found);
            }
        }
    }
    let selects = matches!(
        expression,
        CheckedExpression::BorrowAddressed { .. }
            | CheckedExpression::ReadStorage { .. }
            | CheckedExpression::ContainerMeasure { .. }
    );
    for child in expression_children(expression) {
        leave_out_named(places, child, selects, footprint);
    }
}

/// Takes out of `footprint`, whose writes from `first` on are those of
/// `target`, the writes of a rebound reference variable's referents. The
/// active collectors form them beside the variable's own write, which is the
/// first and stays; rebinding a name writes no storage [REF-1].
fn leave_out_rebound(places: &PlaceMap, target: &CheckedSetTarget, first: usize, footprint: &mut Footprint) {
    if let CheckedSetTarget::Place(target) = target
        && target.fields.is_empty()
        && places.reference_holder(target.binding).is_some()
    {
        footprint.writes.truncate(first + 1);
    }
}

/// The reference variables `statement` itself names that name several places
/// in the function.
fn several(places: &PlaceMap, statement: &CheckedStatement) -> Vec<BindingId> {
    let mut named = Vec::new();
    let mut note = |binding: BindingId| {
        if places
            .summary(binding)
            .is_some_and(|summary| summary.reference_paths.len() > 1)
        {
            named.push(binding);
        }
    };
    match statement {
        CheckedStatement::Set { target, value, .. } => {
            visit_read_bindings(value, &mut note);
            match target {
                CheckedSetTarget::Place(target) => note(target.binding),
                CheckedSetTarget::RangeIndex(target) => {
                    note(target.root.binding);
                    for read in target.offsets() {
                        visit_read_bindings(read, &mut note);
                    }
                }
                CheckedSetTarget::Storage(target) => {
                    target.binding().into_iter().for_each(&mut note);
                    for read in target.offsets() {
                        visit_read_bindings(read, &mut note);
                    }
                }
            }
        }
        CheckedStatement::Let { value, .. }
        | CheckedStatement::DestructuringLet { value, .. }
        | CheckedStatement::PropagateLet { scrutinee: value, .. }
        | CheckedStatement::Evaluate { value, .. }
        | CheckedStatement::DropExpression { value, .. }
        | CheckedStatement::Return { value, .. }
        | CheckedStatement::Give { value, .. }
        | CheckedStatement::Match { scrutinee: value, .. }
        | CheckedStatement::ValueMatchLet { scrutinee: value, .. } => visit_read_bindings(value, &mut note),
        CheckedStatement::CountedRange { lower, upper, .. } => {
            visit_read_bindings(lower, &mut note);
            visit_read_bindings(upper, &mut note);
        }
        CheckedStatement::Atomic { targets, guard, .. } => {
            for expression in targets.iter().flat_map(|target| target.expressions()).chain(guard.as_deref()) {
                visit_read_bindings(expression, &mut note);
            }
        }
        CheckedStatement::Proof(_)
        | CheckedStatement::Loop { .. }
        | CheckedStatement::Break { .. }
        | CheckedStatement::Continue { .. } => {}
    }
    named
}

/// A binding a statement defines is a write path [PAR-1].
fn define(footprint: &mut Footprint, binding: BindingId, node: &NodePath) {
    footprint.writes.push(Access {
        place: ResolvedPlace::binding(binding),
        argument: node.clone(),
    });
}

fn own_access(places: &PlaceMap, named: &[BindingId], written: bool, place: &ResolvedPlace) -> OwnAccess {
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
    let through = named.iter().find_map(|binding| {
        places.summary(*binding)?.reference_paths.iter().find_map(|path| {
            let below = place.path.strip_prefix(path.path.as_slice())?;
            (path.root == place.root).then(|| (*binding, below.to_vec()))
        })
    });
    let key_set_of = named
        .iter()
        .copied()
        .find(|binding| !written && places.reference_key_sets(*binding).contains(place));
    OwnAccess {
        written,
        roots: std::iter::once(place.root)
            .chain(place.atomic_aliases.iter().copied().map(PlaceRoot::Binding))
            .collect(),
        held,
        path: match (place.root, place.path.as_slice()) {
            (PlaceRoot::Binding(binding), [PlaceStep::Index(_) | PlaceStep::Entries(_), below @ ..])
                if places.summary(binding).is_some_and(|summary| summary.indexed_atomic) =>
            {
                below.to_vec()
            }
            (_, path) => path.to_vec(),
        },
        through,
        key_set_of,
    }
}
