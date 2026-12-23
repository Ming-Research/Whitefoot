//! An atomic statement's targets [SHARE-2], and the `set` that rebinds a
//! reference variable in a block [REF-1], which both an atomic block's exit
//! and a rebound parameter's exit relation read.
use super::{BindingId, CheckedExpression, CheckedSetTarget, CheckedStatement, CheckedType};
use crate::NodePath;

/// One target of an atomic statement, in written order [SHARE-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedTarget {
    pub(crate) lock_order: Vec<String>,
    pub(crate) node_path: NodePath,
    /// Source presentation for the non-normative lowering lock ledger.
    pub(crate) ledger_name: String,
    pub(crate) ledger_state: String,
    pub(crate) binding: BindingId,
    pub(crate) handle: Box<CheckedExpression>,
    /// [SHARE-1] whether the handle place keeps the object live until the
    /// statement completes, because neither its guard nor its block may
    /// write, move or release that place and no other context reaches it,
    /// so the statement counts no handle of its own.
    pub(crate) kept_by_place: bool,
    pub(crate) state: CheckedType,
    pub(crate) kind: CheckedTargetKind,
    pub(crate) referent: CheckedType,
    pub(crate) reads: bool,
    /// Conservative permission to replace a map entry variant.
    pub(crate) inserts: bool,
    pub(crate) invariants: Vec<super::super::goal::CheckedCallRequirement>,
    /// [TYPE-11] under the draft's rules [`crate::RuleSet::Draft`], the
    /// first `set` of the block, in source order, that rebinds the binding.
    /// After it no place names the state [ENT-2], so each of the state's
    /// affine type invariants is unproved at every edge that leaves the
    /// block. Always `None` under the active rules.
    pub(crate) rebound: Option<NodePath>,
    /// [SHARE-3] under the draft's rules, what the statement does with the
    /// parts of the state its locks cover apart. Always `None` under the
    /// active rules.
    pub(crate) parts: Option<Box<CheckedStateParts>>,
}

/// What an atomic statement does with the maps its state holds at paths of
/// struct fields and with the rest of the state [SHARE-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedStateParts {
    /// The spelling of each such map's field path, in declaration order, for
    /// the lock ledger; empty for a state that is a map.
    pub(crate) maps: Vec<String>,
    /// Every place the guard and block may write, in no order.
    pub(crate) writes: Vec<CheckedStateWrite>,
    /// The byte-range references declared before the statement that name the
    /// same bytes throughout it: no path of the guard or block, one that
    /// leaves the statement included, rebinds the reference or may write,
    /// move or release what it names.
    pub(crate) keys: Vec<BindingId>,
    /// Whether the statement's checking uses an invariant, which may name a
    /// part its code never reaches: one of the state's type, or one of a loop
    /// or stated alone in the block.
    pub(crate) invariants: bool,
}

/// One place a statement may write, below its state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedStateWrite {
    /// The struct fields it starts with.
    pub(crate) fields: Vec<u32>,
    /// Whether nothing follows them.
    pub(crate) whole: bool,
    /// Whether it lies below an enum's payload, so that it changes no
    /// variant of a map's entry.
    pub(crate) inside_payload: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedTargetKind {
    Object,
    MapWhole,
    MapEntry(Box<CheckedExpression>),
    MapSet(Box<CheckedExpression>),
}

impl CheckedTarget {
    pub(crate) fn expressions(&self) -> Vec<&CheckedExpression> {
        let mut result = vec![self.handle.as_ref()];
        if let CheckedTargetKind::MapEntry(index) | CheckedTargetKind::MapSet(index) = &self.kind {
            result.push(index);
        }
        result
    }

    pub(crate) fn expressions_mut(&mut self) -> Vec<&mut CheckedExpression> {
        let mut result = vec![self.handle.as_mut()];
        if let CheckedTargetKind::MapEntry(index) | CheckedTargetKind::MapSet(index) =
            &mut self.kind
        {
            result.push(index.as_mut());
        }
        result
    }
}

/// The first `set` among `statements`, in source order and nested blocks
/// included, that rebinds the reference variable `binding` [REF-1]: a
/// whole-place `set` of a reference variable rebinds it.
pub(crate) fn first_rebinding(
    statements: &[CheckedStatement],
    binding: BindingId,
) -> Option<&NodePath> {
    statements.iter().find_map(|statement| match statement {
        CheckedStatement::Set {
            node_path,
            target: CheckedSetTarget::Place(place),
            ..
        } => (place.binding == binding && place.fields.is_empty()).then_some(node_path),
        CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => arms
            .iter()
            .find_map(|arm| first_rebinding(&arm.body, binding)),
        CheckedStatement::Loop { body, .. }
        | CheckedStatement::CountedRange { body, .. }
        | CheckedStatement::Atomic { body, .. } => first_rebinding(body, binding),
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
        | CheckedStatement::Continue { .. } => None,
    })
}
