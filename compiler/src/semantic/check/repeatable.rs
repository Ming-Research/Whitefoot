//! What a repeatable function's body may do [REP-1], and which callee makes a
//! call unrepeatable, which an atomic statement's guard asks too [SHARE-2].

use std::cell::Cell;
use std::collections::HashMap;

use super::super::model::{
    CheckedDrop, CheckedExpression, CheckedNominalKind, CheckedOwnedTakeCleanup, CheckedShared,
    CheckedStatement, CheckedType, expression_children,
};
use super::super::places::{PlaceStep, Places};
use super::control::SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD;
use super::references::SelectedType;
use super::{CheckContext, CheckStop, Checker, FunctionSignature, LocalBinding, TypeContext};
use crate::syntax::NodeId;
use crate::{DeclarationId, NodePath, SemanticCompilerFailure, SemanticIssueKind, SemanticRule};

const REP1_USE_THE_CELL_IN_THE_BLOCK: &str = "take the cell out of the repeatable function and read or claim it in the atomic statement's block, keeping what a guard waits on in the state of a shared object";
const REP1_TAKE_THE_HOST_VALUE_BEFORE: &str = "call the host function before the statement whose guard needs the value, and pass the value to the repeatable function";
const REP1_KEEP_EXISTING_STORAGE: &str = "read data that already exists, or do this in a function that does not declare `repeatable`, outside the guard, and pass the result to this one";
const REP1_MARK_THE_CALLEE: &str = "declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage";
const SHARE2_UPDATE_IN_THE_BLOCK: &str = "make the update in the block, and have the guard read the state itself or call a repeatable function whose row writes nothing";
const SHARE2_MARK_THE_CALLEE: &str = "declare `repeatable` after the callee's effect row, when its body calls only repeatable functions and makes, moves out of and releases no storage; or move the call into the atomic block and test its result there if the statement need not wait for it";

/// Why a repeatable function cannot call a function without the declaration,
/// read from the callee's declaration alone.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Unrepeatable {
    /// It reads, claims or makes a decision cell [SHARE-3].
    DecisionCell,
    /// It takes a clock of the host [PRE-2].
    Clock,
    /// Any other function a host module declares [PRE-2].
    Host,
    /// A prelude function that makes, releases or relocates storage, an object
    /// or a handle, or takes an input of the execution [PRE-1].
    Storage,
    /// A function the program declares, which may lack the word alone.
    Declared,
}

/// The call of a guard whose callee is not repeatable. Every such callee is a
/// function the program declares or a formal of one: a guard is a `Bool`
/// [OP-5], and no prelude or host function without the word gives one.
pub(super) struct UnrepeatableCall {
    pub(super) node: NodeId,
    callee: String,
}

impl UnrepeatableCall {
    /// The refusal [SHARE-2], its repair chosen by whether the call `writes` a
    /// path or consumes an argument.
    pub(super) fn issue(self, writes: bool) -> SemanticIssueKind {
        let ready = if writes {
            SHARE2_UPDATE_IN_THE_BLOCK
        } else {
            SHARE2_MARK_THE_CALLEE
        };
        SemanticIssueKind::AtomicGuardNotRepeatable {
            callee: self.callee,
            mechanical_fix: format!(
                "{ready}; or, to wait for a time, {SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD}"
            ),
        }
    }
}

/// What a written place read from its root down selects, and whether that is,
/// or may be, a whole entry of a map or the entries a key set selects.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Written {
    /// Where the steps so far say what they select.
    selected: Option<SelectedType>,
    entry: bool,
    /// Whether the last step selected a key set's entries, which an index
    /// step selects one of.
    entries: bool,
}

impl Checker<'_, '_> {
    /// Judges a call whose callee does not declare `repeatable`: a repeatable
    /// function's body holds none [REP-1], and a guard's is kept for the
    /// guard's own judgment [SHARE-2].
    pub(super) fn check_unrepeatable_call(
        &mut self,
        node: NodeId,
        callee: &FunctionSignature,
        function: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        if !function.repeatable && !self.body.checking_guard {
            return Ok(());
        }
        let name = self.types.render_called_function(callee, node)?;
        if !function.repeatable {
            self.body.unrepeatable_guard_call = Some(UnrepeatableCall { node, callee: name });
            return Ok(());
        }
        self.types.not_repeatable(
            node,
            format!("a call of `{name}`, which does not declare `repeatable`"),
            match self.types.unrepeatable(callee)? {
                Unrepeatable::DecisionCell => REP1_USE_THE_CELL_IN_THE_BLOCK,
                Unrepeatable::Clock => SHARE2_WAIT_FOR_THE_TIME_OUTSIDE_THE_GUARD,
                Unrepeatable::Host => REP1_TAKE_THE_HOST_VALUE_BEFORE,
                Unrepeatable::Storage => REP1_KEEP_EXISTING_STORAGE,
                Unrepeatable::Declared => REP1_MARK_THE_CALLEE,
            },
        )
    }

    /// Judges the `places` a statement or call of `function` writes at `node`:
    /// writing a whole entry of a keyed collection makes or gives back the
    /// storage held for it, which a repeatable function does not [REP-1].
    pub(super) fn check_repeatable_write(
        &self,
        function: &FunctionSignature,
        node: NodeId,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        if function.repeatable && self.types.writes_an_entry(places, bindings)? {
            return self.types.not_repeatable(
                node,
                "a write of a map's entry, which may make or release the storage held for it"
                    .to_owned(),
                REP1_KEEP_EXISTING_STORAGE,
            );
        }
        Ok(())
    }
}

impl TypeContext<'_> {
    fn not_repeatable(
        &self,
        node: NodeId,
        operation: String,
        mechanical_fix: &'static str,
    ) -> Result<(), CheckStop> {
        self.declarations.issue_node(
            SemanticRule::Rep1,
            node,
            SemanticIssueKind::NotRepeatable {
                operation,
                mechanical_fix,
            },
        )
    }

    fn unrepeatable(&self, callee: &FunctionSignature) -> Result<Unrepeatable, CheckStop> {
        let boundary = || {
            callee
                .parameters
                .iter()
                .map(|parameter| parameter.ty)
                .chain(callee.results.iter().map(|result| result.ty))
        };
        if self.declarations.tree.is_prelude_node(callee.node)? {
            for ty in boundary() {
                if let CheckedType::Nominal(id) = ty
                    && self.is_decision_cell(id)?
                {
                    return Ok(Unrepeatable::DecisionCell);
                }
            }
            return Ok(Unrepeatable::Storage);
        }
        let host = self
            .declarations
            .declaration_home(callee.declaration)
            .is_some_and(|(package, module)| {
                *package == crate::PackageKey::Standard && crate::library::is_host_module(module)
            });
        if !host {
            return Ok(Unrepeatable::Declared);
        }
        for ty in boundary() {
            if let CheckedType::Nominal(id) = ty
                && self.is_clock(id)?
            {
                return Ok(Unrepeatable::Clock);
            }
        }
        Ok(Unrepeatable::Host)
    }

    /// Whether one of `places` is, or may be, a whole entry of a map or the
    /// entries a key set selects.
    fn writes_an_entry(
        &self,
        places: &Places,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<bool, CheckStop> {
        let failed = Cell::new(None);
        let read = |reading: Result<Written, CheckStop>| {
            reading.unwrap_or_else(|stop| {
                failed.set(Some(stop));
                Written {
                    selected: None,
                    entry: true,
                    entries: false,
                }
            })
        };
        let found = places
            .first_ending(
                &|root| {
                    read(
                        self.selected_at_root(root, bindings)
                            .map(|selected| Written {
                                selected,
                                entry: false,
                                entries: false,
                            }),
                    )
                },
                &|above, step| read(self.written_below(above, step)),
                &|written| written.entry,
            )
            .is_some();
        failed.into_inner().map_or(Ok(found), Err)
    }

    fn written_below(&self, above: Written, step: PlaceStep) -> Result<Written, CheckStop> {
        let below = |selected, entry, entries| {
            Ok(Written {
                selected,
                entry,
                entries,
            })
        };
        let one = |ty| Some(SelectedType { ty, range: false });
        let selected = above.selected;
        if above.entries && matches!(step, PlaceStep::Index(_)) {
            return below(selected, true, false);
        }
        if matches!(step, PlaceStep::Entries(_)) || self.selects_entry(selected, step)? {
            let entry = match selected {
                Some(SelectedType {
                    ty: CheckedType::Entries { element },
                    ..
                }) => one(self.element_type(element)?),
                Some(SelectedType {
                    ty: CheckedType::Nominal(map),
                    ..
                }) => match self.nominal(map)?.kind {
                    CheckedNominalKind::Shared {
                        shape: CheckedShared::Map { entry },
                        ..
                    } => one(entry),
                    _ => None,
                },
                _ => None,
            };
            return below(entry, true, matches!(step, PlaceStep::Entries(_)));
        }
        let entry = matches!(step, PlaceStep::Descendant(_))
            && match selected {
                Some(selected) => self.holds_a_map(selected.ty)?,
                None => true,
            };
        let selected = match (selected, step) {
            (Some(selected), _) => self.selected_below(selected, step)?,
            (None, PlaceStep::Descendant(target)) => Some(SelectedType {
                ty: target.ty,
                range: target.range,
            }),
            (None, _) => None,
        };
        below(selected, entry, false)
    }

    /// Whether `ty` is a map or the entries of one, or holds a map.
    fn holds_a_map(&self, ty: CheckedType) -> Result<bool, CheckStop> {
        Ok(self
            .first_part(ty, false, |types, ty| {
                Ok(match ty {
                    CheckedType::Entries { .. } => true,
                    CheckedType::Nominal(id) => matches!(
                        types.nominal(id)?.kind,
                        CheckedNominalKind::Shared {
                            shape: CheckedShared::Map { .. },
                            ..
                        }
                    ),
                    _ => false,
                })
            })?
            .is_some())
    }

    /// [REP-1, STOR-3] Judges every release `statements`, the body of a
    /// repeatable function, derives: one that does work frees storage or ends
    /// a handle, and so does a move out of a box.
    pub(super) fn check_repeatable_releases(
        &self,
        check_context: &CheckContext<'_>,
        statements: &[CheckedStatement],
    ) -> Result<(), CheckStop> {
        for statement in statements {
            let at = statement.statement_path();
            let edge = |drops: &[CheckedDrop]| {
                self.reject_releases(check_context, at, drops.iter().map(|drop| drop.ty))
            };
            match statement {
                CheckedStatement::Let { value, .. } | CheckedStatement::Evaluate { value, .. } => {
                    self.reject_expression_releases(check_context, at, value)?;
                }
                CheckedStatement::DestructuringLet { value, covered, .. } => {
                    self.reject_expression_releases(check_context, at, value)?;
                    self.reject_releases(check_context, at, covered.iter().map(|drop| drop.ty))?;
                }
                CheckedStatement::DropExpression { value, drops, .. } => {
                    self.reject_expression_releases(check_context, at, value)?;
                    self.reject_releases(check_context, at, drops.iter().map(|drop| drop.ty))?;
                }
                CheckedStatement::PropagateLet {
                    scrutinee,
                    error_drops,
                    ..
                } => {
                    self.reject_expression_releases(check_context, at, scrutinee)?;
                    edge(error_drops)?;
                }
                CheckedStatement::Set {
                    target,
                    value,
                    displaces_live_value,
                    ..
                } => {
                    self.reject_expression_releases(check_context, at, value)?;
                    let displaced = displaces_live_value.then(|| target.ty());
                    self.reject_releases(check_context, at, displaced.into_iter())?;
                }
                CheckedStatement::Proof(_) => {}
                CheckedStatement::Return { value, drops, .. }
                | CheckedStatement::Give { value, drops, .. } => {
                    self.reject_expression_releases(check_context, at, value)?;
                    edge(drops)?;
                }
                CheckedStatement::Match {
                    scrutinee, arms, ..
                }
                | CheckedStatement::ValueMatchLet {
                    scrutinee, arms, ..
                } => {
                    self.reject_expression_releases(check_context, at, scrutinee)?;
                    for arm in arms {
                        let covered = arm.covered.iter().map(|drop| drop.ty);
                        self.reject_releases(check_context, at, covered)?;
                        self.check_repeatable_releases(check_context, &arm.body)?;
                        edge(&arm.fallthrough_drops)?;
                    }
                }
                CheckedStatement::Loop {
                    body,
                    backedge_drops,
                    ..
                }
                | CheckedStatement::CountedRange {
                    body,
                    backedge_drops,
                    ..
                } => {
                    self.check_repeatable_releases(check_context, body)?;
                    edge(backedge_drops)?;
                }
                CheckedStatement::Break { drops, .. }
                | CheckedStatement::Continue { drops, .. } => edge(drops)?,
                // [WAIT-1] a repeatable function does not wait, so it holds
                // no atomic statement.
                CheckedStatement::Atomic { .. } => {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                }
            }
        }
        Ok(())
    }

    fn reject_releases(
        &self,
        check_context: &CheckContext<'_>,
        at: &NodePath,
        released: impl Iterator<Item = CheckedType>,
    ) -> Result<(), CheckStop> {
        for ty in released {
            if self.has_nonempty_release(check_context, ty)? {
                return self.not_repeatable(
                    self.released_at(at)?,
                    format!(
                        "a release of `{}`, which frees storage or ends a handle",
                        self.checked_type_name(ty)?
                    ),
                    REP1_KEEP_EXISTING_STORAGE,
                );
            }
        }
        Ok(())
    }

    fn reject_expression_releases(
        &self,
        check_context: &CheckContext<'_>,
        at: &NodePath,
        expression: &CheckedExpression,
    ) -> Result<(), CheckStop> {
        match expression {
            // The path may pass through a box's content or only through an
            // enum's payload: the first frees the box's cell [WIN-3], and
            // either releases the parts it leaves behind.
            CheckedExpression::BoxTake { cleanup, .. } => {
                let opens_a_box = cleanup
                    .iter()
                    .any(|action| matches!(action, CheckedOwnedTakeCleanup::BoxShell { .. }));
                if opens_a_box {
                    return self.not_repeatable(
                        self.released_at(at)?,
                        "a move out of a box, which frees the box's storage".to_owned(),
                        REP1_KEEP_EXISTING_STORAGE,
                    );
                }
                let left = cleanup.iter().filter_map(|action| match action {
                    CheckedOwnedTakeCleanup::Drop { ty, .. } => Some(*ty),
                    CheckedOwnedTakeCleanup::BoxShell { .. } => None,
                });
                self.reject_releases(check_context, at, left)?;
            }
            CheckedExpression::Project { residual_drops, .. } => {
                let residual = residual_drops.iter().map(|drop| drop.ty);
                self.reject_releases(check_context, at, residual)?;
            }
            _ => {}
        }
        for child in expression_children(expression) {
            self.reject_expression_releases(check_context, at, child)?;
        }
        Ok(())
    }

    fn released_at(&self, at: &NodePath) -> Result<NodeId, CheckStop> {
        Ok(self
            .declarations
            .tree
            .node_with_path(at)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?)
    }
}
