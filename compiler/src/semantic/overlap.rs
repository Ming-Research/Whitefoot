//! What lowering reads to overlap work [PAR-1, PAR-2]: which statements of a
//! function may be handed out together, which storage keeps two of them in
//! order, and how each permitted counted loop splits.
//!
//! This module names no checker. A checker hands in what only a proof
//! answers ([`Permitted`]): the pairs and runs that may overlap, the loops
//! whose iterations may, which writes of a loop two iterations may make to
//! one cell, and whether two ends of storage lifetimes are apart
//! ([`storage::EndsApart`]). Everything else is read off the checked body
//! here, once: the call and the name of each statement ([`Site`]), what it
//! borrows and releases ([`storage`]), and the reductions a loop carries
//! ([`split`]).

use std::collections::HashMap;

use super::model::{
    BindingId, CheckedContainerRoot, CheckedExpression, CheckedFunction, CheckedStatement,
    CheckedType, CheckedValue, FunctionId,
};
use super::places::{PlaceMap, ResolvedPlace};
use crate::NodePath;

pub(crate) mod added;
pub(in crate::semantic) mod recognize;
pub(in crate::semantic) mod split;
pub(in crate::semantic) mod storage;
#[cfg(test)]
pub(crate) mod table;

pub(crate) use added::{
    AddedConflict, AddedPair, AddedRead, AddedRefusal, KeptEnd, KeptPath, KeptStep, RefusedPair,
};
pub(crate) use recognize::{ConditionalCall, conditional_call};
pub(crate) use storage::CallStoragePair;

use added::Readers;
use recognize::{call_projection, nested_bodies};
use split::Splits;
use storage::CalleeBoundary;

/// The table lowering reads, dense by [`FunctionId`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ProgramOverlap {
    pub(crate) functions: Vec<FunctionOverlap>,
}

/// What may overlap in one concrete function, in source order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct FunctionOverlap {
    /// Adjacent statements that may overlap.
    pub(crate) pairs: Vec<[Site; 2]>,
    /// Runs of at least two adjacent statements that may all overlap.
    pub(crate) runs: Vec<Vec<Site>>,
    pub(crate) storage: Vec<CallStoragePair>,
    /// The counted loops whose iterations may overlap.
    pub(crate) loops: Vec<LoopOverlap>,
    /// The statements of a run or pair a split inside one of them keeps in
    /// order.
    pub(crate) added: Vec<RefusedPair>,
}

/// One statement that may be a member of an overlapped group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Site {
    /// The node a group names the statement by: a call-rooted match's or a
    /// conditional call's by its call, any other's own.
    pub(crate) statement: NodePath,
    /// The binding a `let` defines.
    pub(crate) binding: Option<BindingId>,
    /// The named-function call the statement can hand out. Any other
    /// statement stays on the owning thread.
    pub(crate) call: Option<NodePath>,
    /// The callee's name for a call member, or the statement's form for any
    /// other member, as the ledgers print it.
    pub(crate) callee_name: String,
}

/// One counted loop whose iterations may overlap, and how it splits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LoopOverlap {
    /// The `for_stmt` node.
    pub(crate) statement: NodePath,
    pub(crate) split: Split,
    /// As [`PermittedLoop::entered`] has them.
    pub(crate) entered: Vec<NodePath>,
    /// The reads of splits inside an iteration, and of references it forms,
    /// that another iteration may write; none where this loop does not split.
    pub(crate) added: Vec<AddedRefusal>,
}

/// How the iterations of a permitted loop are divided.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Split {
    /// The body writes no storage that outlives an iteration, so overlapping
    /// its iterations gains nothing.
    Nothing,
    /// The body writes a cell two iterations may share by no update described
    /// here. The loop is permitted and lowers in order.
    Undescribed,
    Described {
        actualization: LoopActualization,
        /// Indexed roots live through the structured join; lengths are read
        /// at entry.
        indexed: Vec<IndexedReduction>,
    },
}

#[cfg(test)]
impl Split {
    pub(crate) fn actualization(&self) -> Option<LoopActualization> {
        match self {
            Self::Described { actualization, .. } => Some(*actualization),
            Self::Nothing | Self::Undescribed => None,
        }
    }

    pub(crate) fn indexed(&self) -> &[IndexedReduction] {
        match self {
            Self::Described { indexed, .. } => indexed,
            Self::Nothing | Self::Undescribed => &[],
        }
    }
}

/// The two disjoint shapes a split loop's own value takes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LoopActualization {
    IndependentMap,
    Reduction {
        accumulator: BindingId,
        combine: LoopCombine,
    },
}

/// A checked indexed family and its scalar cell projection. The root is
/// borrowed until the split joins; private cells acquire no cleanup authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexedReduction {
    pub(crate) root: CheckedContainerRoot,
    pub(crate) fields: Vec<u32>,
    pub(crate) value_type: CheckedType,
    pub(crate) kind: IndexedFamilyKind,
    /// Every write that updates this family.
    pub(crate) updates: Vec<SharedWrite>,
    /// Calls updating this family; phase 2 uses their referent substitutions.
    pub(crate) calls: Vec<IndexedCall>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexedCall {
    pub(crate) call: NodePath,
    pub(crate) function: FunctionId,
    pub(crate) argument: usize,
    /// This family's storage path relative to the callee parameter's referent.
    pub(crate) callee_root: CheckedContainerRoot,
    /// The actual reference's resolved prefix in the caller. Appending the
    /// callee root path yields the enclosing IndexedReduction's root; its
    /// fields are the unchanged callee-to-caller cell projection.
    pub(crate) actual: ResolvedPlace,
    /// What a leaf's copy of the block keeps for the callee, below `actual`.
    pub(crate) kept: Vec<KeptPath>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum IndexedFamilyKind {
    Reduce { op: LoopCombine },
    Mark { constant: CheckedValue },
}

/// The closed set of operations an accumulator may be combined under: exactly
/// those [PAR-2] admits, named once so the judgment, the ledger, and the
/// emitted combination tree cannot hold three drifting copies of it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LoopCombine {
    AddWrap,
    AddSaturating,
    MultiplyWrap,
    BitAnd,
    BitOr,
    BitXor,
    Minimum,
    Maximum,
    And,
    Or,
    ExclusiveOr,
}

impl LoopCombine {
    /// The [OP-7] spelling the ledger prints.
    pub(crate) const fn spelling(self) -> &'static str {
        match self {
            Self::AddWrap => "+wrap",
            Self::AddSaturating => "+sat",
            Self::MultiplyWrap => "*wrap",
            Self::BitAnd => "iand",
            Self::BitOr => "ior",
            Self::BitXor => "ixor",
            Self::Minimum => "imin",
            Self::Maximum => "imax",
            Self::And => "band",
            Self::Or => "bor",
            Self::ExclusiveOr => "bxor",
        }
    }
}

/// What a checker permits in one function. A statement is named by its own
/// node or by the node its [`Site`] has.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Permitted {
    pub(crate) pairs: Vec<[NodePath; 2]>,
    pub(crate) runs: Vec<Vec<NodePath>>,
    pub(crate) storage: Vec<CallStoragePair>,
    pub(crate) loops: Vec<PermittedLoop>,
    pub(crate) added: Vec<AddedPair>,
}

/// One write of a cell that two iterations may both write: a `set`, or what a
/// call writes through one of its reference arguments. A call is no one write:
/// it may update a described array through one argument and something else
/// through another.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SharedWrite {
    /// The `set` or the call.
    pub(crate) node: NodePath,
    /// The position of the call's argument.
    pub(crate) argument: Option<usize>,
}

/// One counted loop whose iterations may overlap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PermittedLoop {
    pub(crate) statement: NodePath,
    /// The writes of a cell two iterations may both write.
    pub(crate) shared: Vec<SharedWrite>,
    /// Whether the body writes storage that is not its iteration's own.
    pub(crate) outlives: bool,
    /// The references an iteration forms, to be written through, to entries of
    /// a map another iteration may access too: selecting one to write may move
    /// the others.
    pub(crate) entered: Vec<NodePath>,
    /// The reads that splits inside an iteration would add, and those of the
    /// references it forms, that are not apart from another iteration's
    /// writes.
    pub(crate) added: Vec<AddedConflict>,
}

impl ProgramOverlap {
    /// The table for `functions`, whose callable boundaries are `boundaries`,
    /// with what a checker permits in each.
    pub(crate) fn of(
        functions: &[CheckedFunction],
        boundaries: &[CalleeBoundary],
        mut permitted: Vec<Permitted>,
    ) -> Self {
        let splits = Splits::new(functions);
        let added = permitted
            .iter_mut()
            .map(|permitted| {
                let loops = permitted
                    .loops
                    .iter_mut()
                    .map(|counted| std::mem::take(&mut counted.added))
                    .collect::<Vec<_>>();
                (loops, std::mem::take(&mut permitted.added))
            })
            .collect::<Vec<_>>();
        let mut overlaps = functions
            .iter()
            .zip(permitted)
            .map(|(function, permitted)| {
                FunctionOverlap::of(function, boundaries, &splits, permitted)
            })
            .collect::<Vec<_>>();
        // Which loops split decides which reads are made.
        let mut readers = Readers::new(functions, boundaries, &overlaps);
        let mut refused = Vec::with_capacity(added.len());
        for (index, (loops, pairs)) in added.into_iter().enumerate() {
            let loops = loops
                .into_iter()
                .zip(&overlaps[index].loops)
                .map(|(conflicts, counted)| {
                    if !matches!(counted.split, Split::Described { .. }) {
                        return Vec::new();
                    }
                    conflicts
                        .into_iter()
                        .filter_map(|conflict| {
                            readers.refusal(index, Some(&counted.statement), conflict)
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let pairs = pairs
                .into_iter()
                .filter_map(|pair| {
                    Some(RefusedPair {
                        first: pair.first,
                        second: pair.second,
                        refusal: readers.refusal(index, None, pair.conflict)?,
                    })
                })
                .collect::<Vec<_>>();
            refused.push((loops, pairs));
        }
        for (overlap, (loops, pairs)) in overlaps.iter_mut().zip(refused) {
            for (counted, added) in overlap.loops.iter_mut().zip(loops) {
                counted.added = added;
            }
            overlap.added = pairs;
        }
        Self {
            functions: overlaps,
        }
    }

    /// The table of one concrete function by its dense identity.
    pub(crate) fn function(&self, function: FunctionId) -> Option<&FunctionOverlap> {
        self.functions.get(function.0 as usize)
    }
}

impl FunctionOverlap {
    fn of<'f>(
        function: &'f CheckedFunction,
        boundaries: &[CalleeBoundary],
        splits: &Splits<'f>,
        permitted: Permitted,
    ) -> Self {
        let body = function.body.as_deref().unwrap_or_default();
        let sites = if permitted.pairs.is_empty() && permitted.runs.is_empty() {
            HashMap::new()
        } else {
            sites_by_node(body, boundaries)
        };
        let find = |node: &NodePath| sites.get(node).cloned();
        // A statement the body does not hold ends the run there: a member
        // passed over would take what it keeps apart with it.
        let runs = permitted
            .runs
            .iter()
            .flat_map(|run| {
                run.iter()
                    .map(&find)
                    .collect::<Vec<_>>()
                    .split(Option::is_none)
                    .map(|part| part.iter().flatten().cloned().collect::<Vec<_>>())
                    .filter(|part| part.len() >= 2)
                    .collect::<Vec<_>>()
            })
            .collect();
        let pairs = permitted
            .pairs
            .iter()
            .filter_map(|[first, second]| Some([find(first)?, find(second)?]))
            .collect();
        let loops = if permitted.loops.is_empty() {
            Vec::new()
        } else {
            let places = PlaceMap::for_function(function);
            let mut counted = HashMap::new();
            counted_loops(body, &mut counted);
            permitted
                .loops
                .into_iter()
                .map(|permitted| {
                    let split = match counted.get(&permitted.statement) {
                        Some(&(binder, body)) => splits.split(
                            &places,
                            binder,
                            body,
                            &permitted.shared,
                            permitted.outlives,
                        ),
                        None => Split::Undescribed,
                    };
                    LoopOverlap {
                        statement: permitted.statement,
                        split,
                        entered: permitted.entered,
                        added: Vec::new(),
                    }
                })
                .collect()
        };
        Self {
            pairs,
            runs,
            storage: permitted.storage,
            loops,
            added: Vec::new(),
        }
    }
}

/// Each counted loop of `statements`, at any depth, by its node: its binder
/// and its body.
fn counted_loops<'f>(
    statements: &'f [CheckedStatement],
    found: &mut HashMap<&'f NodePath, (BindingId, &'f [CheckedStatement])>,
) {
    for statement in statements {
        if let CheckedStatement::CountedRange {
            node_path,
            binder,
            body,
            ..
        } = statement
        {
            found.insert(node_path, (*binder, body.as_slice()));
        }
        for nested in nested_bodies(statement) {
            counted_loops(nested, found);
        }
    }
}

/// The site of each statement of `statements`, at any depth, by its own node
/// and by the node the site has.
fn sites_by_node(
    statements: &[CheckedStatement],
    boundaries: &[CalleeBoundary],
) -> HashMap<NodePath, Site> {
    let mut sites = HashMap::new();
    let mut blocks = vec![statements];
    while let Some(block) = blocks.pop() {
        for statement in block {
            let site = Site::of(statement, boundaries);
            sites.insert(statement.statement_path().clone(), site.clone());
            sites.insert(site.statement.clone(), site);
            blocks.extend(nested_bodies(statement));
        }
    }
    sites
}

impl Site {
    /// The site of `statement`, its callee named as `boundaries` do.
    pub(in crate::semantic) fn of(
        statement: &CheckedStatement,
        boundaries: &[CalleeBoundary],
    ) -> Self {
        let own = |form| (statement.statement_path(), None, None, form);
        let evaluated = |value, form| {
            let call = call_projection(value).map(|projection| projection.call);
            (
                statement.statement_path(),
                None,
                call,
                if call.is_some() {
                    "a call statement"
                } else {
                    form
                },
            )
        };
        let (node, binding, call, form) = match statement {
            CheckedStatement::Let { binding, value, .. } => {
                let (node, _, call, form) = evaluated(value, "a let statement");
                (node, Some(*binding), call, form)
            }
            CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. } => {
                evaluated(value, "an expression statement")
            }
            // Its call joins before the match dispatches.
            CheckedStatement::Match {
                scrutinee: CheckedExpression::UserCall { call, .. },
                ..
            } => (call, None, Some(call), "a call-rooted match"),
            CheckedStatement::Match { .. } => match conditional_call(statement) {
                Some(conditional) => (
                    conditional.site,
                    None,
                    Some(conditional.site),
                    "a conditional call",
                ),
                None => own("a match statement"),
            },
            CheckedStatement::Proof(_) => own("a proof statement"),
            CheckedStatement::Set { .. } => own("a set statement"),
            CheckedStatement::DestructuringLet { .. } => {
                own("a statement that binds an ordered result list")
            }
            CheckedStatement::PropagateLet { .. } => own("a propagate statement"),
            CheckedStatement::ValueMatchLet { .. } => own("a value match or value if"),
            CheckedStatement::Loop { .. } => own("a loop"),
            CheckedStatement::CountedRange { .. } => own("a for loop"),
            CheckedStatement::Atomic { .. } => own("an atomic statement"),
            CheckedStatement::Return { .. } => own("a return statement"),
            CheckedStatement::Give { .. } => own("a give statement"),
            CheckedStatement::Break { .. } | CheckedStatement::Continue { .. } => {
                own("a loop transfer")
            }
        };
        let evaluated = match statement {
            CheckedStatement::Let { value, .. }
            | CheckedStatement::Evaluate { value, .. }
            | CheckedStatement::DropExpression { value, .. }
            | CheckedStatement::Match {
                scrutinee: value, ..
            } => Some(value),
            _ => None,
        };
        Self {
            statement: node.clone(),
            binding,
            call: call.cloned(),
            callee_name: evaluated
                .and_then(call_projection)
                .and_then(|projection| boundaries.get(projection.target.0 as usize))
                .map_or_else(|| form.to_owned(), |boundary| boundary.name.clone()),
        }
    }
}
