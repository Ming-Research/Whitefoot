//! Overlap groups [PAR-1]: which permitted calls of a run-phase body are
//! handed out together, selected by [`Groups::select`] from the block and
//! value each group candidate's call lands in.

use std::collections::{HashMap, HashSet};

use super::Storages;
use crate::lowering::builder::LoweringContext;
use crate::semantic::{
    BindingId, CheckedExpression, CheckedFunction, CheckedStatement, FunctionOverlap, Site,
};
use crate::{IrFunction, IrOverlap, IrValueId, NodePath, OverlapLowering};

/// What the groups of a function and of the chunks outlined from it are
/// selected from, apart from each body's calls.
pub(crate) struct Groups<'a> {
    overlap: OverlapLowering,
    permissions: Option<&'a FunctionOverlap>,
    /// The group candidates: the call occurrences whose call's block and
    /// value the selection reads. A permission site whose call is not one
    /// ends a group there.
    recorded: HashSet<&'a NodePath>,
    /// The permission sites an implicit context await precedes.
    awaited: &'a HashSet<NodePath>,
    /// The bindings kept in slots, which end a group at their call.
    slots: &'a HashSet<BindingId>,
}

impl<'a> Groups<'a> {
    /// The groups of `checked`'s bodies under `overlap` and `permissions`,
    /// whose roots keep their contents as `storages` says, with `awaited` the
    /// permission sites an await precedes.
    pub(crate) fn of(
        checked: &'a CheckedFunction,
        storages: &'a Storages,
        overlap: OverlapLowering,
        permissions: Option<&'a FunctionOverlap>,
        awaited: &'a HashSet<NodePath>,
    ) -> Self {
        let mut recorded = HashSet::new();
        if let Some(body) = checked.body.as_deref() {
            record(body, &mut recorded);
        }
        Self {
            overlap,
            permissions,
            recorded,
            awaited,
            slots: storages.slots(),
        }
    }

    /// The overlap groups a body can actualize, from the permitted and eligible
    /// chains the checker recorded.
    ///
    /// The judgment is the checker's; this only narrows it to what the emitted
    /// shape can carry, and every narrowing drops members rather than adding
    /// any. A group keeps the calls within a contiguous part of a permitted
    /// chain. Non-call statements stay on the owning thread at their original
    /// instruction positions; those between group calls execute after earlier
    /// hand-outs and before the source-last call and join. A trailing non-call
    /// does not move that join. The group is kept only while
    ///
    /// - each call site lowered to exactly one recorded call definition, so a
    ///   call member whose statement lowered to something else (a `propagate`,
    ///   or a discarded result's release, for instance) ends the group;
    /// - every member's definition is in one block, so the handed-out call
    ///   and its join sit on one straight-line edge; and
    /// - no site after the first call has an implicit context await before
    ///   it. Such a site ends the group before the await and may start
    ///   another afterward: an await can suspend in the same IR block, moving
    ///   the context away from the compute offers' owning lane. Other waiting
    ///   calls are already refused by permission; and
    /// - no member but the last binds a root kept in a slot, because storing
    ///   it reads the call's value at the definition site — between the
    ///   hand-out and the join, where the value does not exist yet; and
    /// - no call member releases a place that overlaps a place a later site
    ///   borrows at entry or loads through during argument formation. These
    ///   sites include non-call statements, and the same check applies with
    ///   release and borrow reversed. These places and pair-local separation
    ///   answers come from the checker; a conflict ends the group before the
    ///   new site's argument formation, after earlier members have joined.
    ///   The new member can start another group, and disjoint written Box
    ///   references remain eligible together; and
    /// - no split in a callee of a call member or of a later site first reads
    ///   a length the other writes (`overlap::added`). The split keeps its
    ///   layer and the group ends there, as at a storage conflict.
    ///
    /// Each contiguous part retains the chain's every-ordered-pair proof.
    /// Finally, already-proved adjacent pairs recover opportunities across a
    /// greedy run boundary. A call belongs to at most one emitted group.
    ///
    /// `function` is a run-phase body of the checked function, whose source
    /// function is `symbol`; each narrowing is noted in `context`'s ledger.
    pub(crate) fn select(
        &self,
        function: &IrFunction,
        context: &LoweringContext<'_>,
        symbol: &str,
    ) -> Vec<IrOverlap> {
        if self.overlap != OverlapLowering::On {
            return Vec::new();
        }
        let Some(permissions) = self.permissions else {
            return Vec::new();
        };
        // The block and value of each recorded call, a guard function's call by the conditional
        // call it stands for, found by the call instruction's source: an index for this one
        // selection, since the checker names a permission's sites by their source paths.
        let call_results = function
            .sourced_calls()
            .into_iter()
            .filter(|(_, _, path)| self.recorded.contains(path))
            .map(|(block, result, path)| (path.clone(), (block, result)))
            .collect::<HashMap<_, _>>();
        let mut overlaps = Vec::new();
        let mut claimed = HashSet::new();
        let finish = |members: &mut Vec<(IrValueId, &Site)>,
                      claimed: &mut HashSet<IrValueId>,
                      overlaps: &mut Vec<IrOverlap>| {
            let members = std::mem::take(members);
            if members.len() >= 2 {
                let members: Vec<_> = members.into_iter().map(|(value, _)| value).collect();
                claimed.extend(members.iter().copied());
                overlaps.push(IrOverlap { members });
            }
        };
        let runs = permissions
            .runs
            .iter()
            .map(|run| run.iter().collect::<Vec<_>>());
        let pairs = permissions
            .pairs
            .iter()
            .map(|pair| pair.iter().collect::<Vec<_>>());
        for sites in runs.chain(pairs) {
            let mut members = Vec::new();
            let mut home = None;
            for site in sites {
                if self.awaited.contains(&site.statement) {
                    finish(&mut members, &mut claimed, &mut overlaps);
                    home = None;
                }
                // [PAR-1] judges every adjacent statement pair, so a run's
                // members include statements that are not calls. They add no
                // hand-out: their instructions remain in source position
                // inside the window. Keep the pending calls across them,
                // subject to the await and storage boundaries; the next call
                // still has to land in the group's block.
                let value = if let Some(call) = &site.call {
                    let Some((block, value)) = call_results.get(call).copied() else {
                        finish(&mut members, &mut claimed, &mut overlaps);
                        home = None;
                        continue;
                    };
                    if claimed.contains(&value) {
                        finish(&mut members, &mut claimed, &mut overlaps);
                        home = None;
                        continue;
                    }
                    if home.is_some_and(|previous| previous != block) {
                        finish(&mut members, &mut claimed, &mut overlaps);
                    }
                    home = Some(block);
                    Some(value)
                } else {
                    None
                };
                let conflict = members.iter().find_map(|(_, previous)| {
                    let pair = permissions.storage.iter().find(|pair| {
                        pair.first == previous.statement && pair.second == site.statement
                    });
                    match pair {
                        Some(pair) if pair.conflict.is_none() => permissions
                            .added
                            .iter()
                            .find(|pair| {
                                pair.first == previous.statement && pair.second == site.statement
                            })
                            .map(|pair| pair.refusal.ledger.clone()),
                        Some(pair) => Some(pair.ledger.clone()),
                        // Every call/later-site pair is recorded. If a
                        // new producer omits one, it cannot authorize overlap.
                        None => Some(format!(
                            "PAR actualization  {}  pair({}, {})  narrowed: unavailable pair-local storage evidence",
                            symbol, previous.callee_name, site.callee_name,
                        )),
                    }
                });
                if let Some(line) = conflict {
                    context.synthesis.borrow_mut().note_narrowing(line);
                    finish(&mut members, &mut claimed, &mut overlaps);
                }
                let Some(value) = value else {
                    continue;
                };
                let addressed = site
                    .binding
                    .is_some_and(|binding| self.slots.contains(&binding));
                members.push((value, site));
                if addressed {
                    // This member must be the group's last, so it ends it.
                    finish(&mut members, &mut claimed, &mut overlaps);
                    home = None;
                }
            }
            finish(&mut members, &mut claimed, &mut overlaps);
        }
        overlaps
    }
}

/// Records the group candidates of `statements` and of the bodies they nest:
/// a call is one when it is the whole value a `let`, a destructuring `let` or
/// an expression statement whose result needs no release evaluates, or the
/// whole scrutinee a `match` or a value-match `let` dispatches on.
fn record<'a>(statements: &'a [CheckedStatement], recorded: &mut HashSet<&'a NodePath>) {
    for statement in statements {
        match statement {
            CheckedStatement::Let {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::DestructuringLet {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::Evaluate {
                value: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::Match {
                scrutinee: CheckedExpression::UserCall { call, .. },
                ..
            }
            | CheckedStatement::ValueMatchLet {
                scrutinee: CheckedExpression::UserCall { call, .. },
                ..
            } => {
                recorded.insert(call);
            }
            _ => {}
        }
        match statement {
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    record(&arm.body, recorded);
                }
            }
            CheckedStatement::Loop { body, .. }
            | CheckedStatement::CountedRange { body, .. }
            | CheckedStatement::Atomic { body, .. } => record(body, recorded),
            _ => {}
        }
    }
}
