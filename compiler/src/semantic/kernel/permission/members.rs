//! The members the permission judges, read from the analysis phase's
//! statement tree: the adjacent statements of each block [PAR-1], each
//! counted loop's iteration [PAR-2], the instructions each holds, and what
//! excludes a member from every permission [PAR-1].

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};
use std::ops::Range;

use super::super::state::{Point, State};
use super::accumulate::Uses;
use super::{Exclusion, Program};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrRegionId, IrRegionKind,
};
use crate::semantic::model::{CheckedFunction, CheckedLoopId, CheckedStatement};

/// The statement tree of one function.
pub(crate) struct Tree<'f> {
    form: &'f IrFunction,
    /// Each region's reached instructions, its own and those of the
    /// regions below it, in block order.
    below: Vec<Vec<Point>>,
    children: Vec<Vec<IrRegionId>>,
    statements: HashMap<NodePath, &'f CheckedStatement>,
    /// Where the function uses each value, once asked.
    uses: OnceCell<Uses>,
}

/// The instructions of adjacent statements, as a walk goes over them.
#[derive(Clone, Debug)]
pub(super) struct Extent {
    /// Each block with instructions of theirs or built for them, in the order
    /// a walk visits the blocks in.
    pub(super) parts: Vec<Part>,
    /// Where the last of them ends; none where it never does.
    pub(super) after: Option<Point>,
}

/// The part of one block an extent holds.
#[derive(Clone, Debug)]
pub(super) struct Part {
    pub(super) block: usize,
    pub(super) indices: Range<usize>,
    /// Whether the extent holds the block's start, and its end.
    pub(super) opens: bool,
    pub(super) closes: bool,
}

impl Extent {
    pub(super) fn blocks(&self) -> HashSet<usize> {
        self.parts.iter().map(|part| part.block).collect()
    }

    /// Whether `point` is one of theirs.
    pub(super) fn holds(&self, point: Point) -> bool {
        self.parts.iter().any(|part| {
            part.block == point.block.index()
                && part.indices.start <= point.index
                && (point.index < part.indices.end
                    || (part.closes && point.index == part.indices.end))
        })
    }
}

impl<'f> Tree<'f> {
    pub(crate) fn new(
        form: &'f IrFunction,
        function: &'f CheckedFunction,
        state: &State<'_>,
    ) -> Self {
        let regions = &form.analysis.regions;
        let mut below = vec![Vec::new(); regions.len()];
        let mut children = vec![Vec::new(); regions.len()];
        for (index, region) in regions.iter().enumerate() {
            if let (Some(parent), Some(id)) = (region.parent, IrRegionId::from_index(index)) {
                children[parent.index()].push(id);
            }
        }
        for (block, body) in form.blocks.iter().enumerate() {
            let Some(id) = u32::try_from(block).ok().map(IrBlockId) else {
                continue;
            };
            if !state.reachable(id) {
                continue;
            }
            for (index, origin) in body.origins.iter().enumerate() {
                let point = Point { block: id, index };
                let mut region = Some(origin.statement);
                while let Some(current) = region {
                    below[current.index()].push(point);
                    region = regions[current.index()].parent;
                }
            }
        }
        let mut statements = HashMap::new();
        collect(
            function.body.as_deref().unwrap_or_default(),
            &mut statements,
        );
        Self {
            form,
            below,
            children,
            statements,
            uses: OnceCell::new(),
        }
    }

    /// Each ordered pair of adjacent statements of one block, in source
    /// order.
    pub(crate) fn adjacent(&self) -> Vec<(IrRegionId, IrRegionId)> {
        let mut pairs = Vec::new();
        for (index, region) in self.form.analysis.regions.iter().enumerate() {
            let block = matches!(
                region.kind,
                IrRegionKind::Body
                    | IrRegionKind::Arm
                    | IrRegionKind::Loop(_)
                    | IrRegionKind::CountedLoop(_)
                    | IrRegionKind::Atomic
            );
            if block {
                pairs.extend(
                    self.children[index]
                        .windows(2)
                        .map(|pair| (pair[0], pair[1])),
                );
            }
        }
        pairs
    }

    /// The statement after `region` in its block.
    pub(crate) fn next(&self, region: IrRegionId) -> Option<IrRegionId> {
        let parent = self.form.analysis.regions[region.index()].parent?;
        let siblings = &self.children[parent.index()];
        let at = siblings.iter().position(|sibling| *sibling == region)?;
        siblings.get(at + 1).copied()
    }

    /// Where the statement of `region` begins; none for one with no
    /// instruction and no block.
    pub(super) fn begins(&self, region: IrRegionId) -> Option<Point> {
        let built = &self.form.analysis.regions[region.index()];
        let in_entry = self.below[region.index()]
            .iter()
            .filter(|point| point.block == built.entry);
        if let Some(first) = in_entry.min_by_key(|point| point.index) {
            return Some(*first);
        }
        (!built.blocks.is_empty()).then(|| Point {
            block: built.entry,
            index: self.form.blocks[built.entry.index()].instructions.len(),
        })
    }

    /// Every instruction of the function.
    pub(super) fn whole(&self, state: &State<'_>) -> Option<Extent> {
        let parts = state
            .order()
            .iter()
            .map(|block| Part {
                block: *block,
                indices: 0..self.form.blocks[*block].instructions.len(),
                opens: true,
                closes: true,
            })
            .collect::<Vec<_>>();
        Some(Extent { parts, after: None })
    }

    /// The instructions of the adjacent statements `members`, in order; none
    /// where the first has nothing to walk.
    pub(super) fn extent(&self, state: &State<'_>, members: &[IrRegionId]) -> Option<Extent> {
        let start = self.begins(*members.first()?)?;
        let regions = &self.form.analysis.regions;
        let built = |block: usize| {
            members.iter().any(|member| {
                regions[member.index()]
                    .blocks
                    .contains(&u32::try_from(block).unwrap_or(u32::MAX))
            })
        };
        // The last index of an instruction of theirs in each block.
        let mut last: HashMap<usize, usize> = HashMap::new();
        for point in members
            .iter()
            .flat_map(|member| &self.below[member.index()])
        {
            let index = last.entry(point.block.index()).or_insert(point.index);
            *index = (*index).max(point.index);
        }
        let (mut parts, mut after) = (Vec::new(), None);
        for block in state.order() {
            let first = *block == start.block.index();
            if !first && !built(*block) {
                continue;
            }
            let from = if first { start.index } else { 0 };
            let body = &self.form.blocks[*block];
            let to = last.get(block).map_or(from, |last| last + 1);
            // The code after them goes on in the block the last one ends in.
            let id = IrBlockId(u32::try_from(*block).ok()?);
            let successors = state.successors(id);
            let ends = to < body.instructions.len()
                || successors.is_empty()
                || successors.iter().any(|next| !built(next.index()));
            if ends {
                after = Some(Point {
                    block: id,
                    index: to,
                });
            }
            parts.push(Part {
                block: *block,
                indices: from..to,
                opens: !first,
                closes: !ends,
            });
        }
        Some(Extent { parts, after })
    }

    /// Each counted loop's region, in source order.
    pub(crate) fn counted_loops(&self) -> Vec<(IrRegionId, CheckedLoopId)> {
        self.form
            .analysis
            .regions
            .iter()
            .enumerate()
            .filter_map(|(index, region)| match region.kind {
                IrRegionKind::CountedLoop(id) => {
                    IrRegionId::from_index(index).map(|region| (region, id))
                }
                _ => None,
            })
            .collect()
    }

    /// The reached instructions of a statement, with those of the
    /// statements it holds.
    pub(crate) fn statement(&self, region: IrRegionId) -> &[Point] {
        &self.below[region.index()]
    }

    pub(super) const fn uses(&self) -> &OnceCell<Uses> {
        &self.uses
    }

    /// The reached instructions of one iteration of a counted loop: those of
    /// the statements of its body. Of another statement, those of its blocks,
    /// without its own.
    pub(crate) fn iteration(&self, region: IrRegionId) -> Vec<Point> {
        let mut points = self.children[region.index()]
            .iter()
            .flat_map(|child| self.below[child.index()].iter().copied())
            .collect::<Vec<_>>();
        points.sort_by_key(|point| (point.block.0, point.index));
        points
    }

    /// Whether `region` lies inside `outer`, another region.
    pub(crate) fn within(&self, region: IrRegionId, outer: IrRegionId) -> bool {
        let regions = &self.form.analysis.regions;
        std::iter::successors(regions[region.index()].parent, |parent| {
            regions[parent.index()].parent
        })
        .any(|parent| parent == outer)
    }

    /// The checked statement of `region`, where it is one's.
    pub(crate) fn checked(&self, region: IrRegionId) -> Option<&'f CheckedStatement> {
        self.statements.get(&self.node(region)?).copied()
    }

    /// A region's source node.
    pub(crate) fn node(&self, region: IrRegionId) -> Option<NodePath> {
        let node = self.form.analysis.regions.get(region.index())?.node?;
        self.form.analysis.nodes.get(node.index()).cloned()
    }

    /// The source node of the instruction at `point`.
    pub(crate) fn origin(&self, point: Point) -> NodePath {
        self.form.blocks[point.block.index()]
            .origins
            .get(point.index)
            .and_then(|origin| self.form.analysis.nodes.get(origin.node.index()))
            .cloned()
            .unwrap_or(NodePath {
                components: Vec::new(),
            })
    }

    /// What excludes a member, if anything [PAR-1]: an atomic statement or a
    /// waiting call in it, a call whose declared boundary reaches a one-word cell, or an
    /// edge that leaves it. `statements` are the checked statements the
    /// member is, and `own` the counted loop whose iteration it is, if it is
    /// one; a `continue` of that loop ends the iteration normally.
    pub(crate) fn exclusion(
        &self,
        program: &Program<'_>,
        function: &CheckedFunction,
        points: &[Point],
        statements: &[IrRegionId],
        own: Option<CheckedLoopId>,
    ) -> Option<Exclusion> {
        let waiting_calls = function.waiting.calls.iter().collect::<HashSet<_>>();
        let starts = function
            .waiting
            .context_starts
            .iter()
            .collect::<HashSet<_>>();
        let mut one_word = false;
        for point in points {
            let instruction = &self.form.blocks[point.block.index()].instructions[point.index];
            let origin = self.origin(*point);
            let statement = self.form.blocks[point.block.index()]
                .origins
                .get(point.index)
                .and_then(|origin| self.node(origin.statement));
            // Every atomic statement waits [SHARE-2], one without a guard too,
            // and each holds a state.
            let waits = matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { .. })
            ) || waiting_calls.contains(&origin)
                || statement
                    .as_ref()
                    .is_some_and(|statement| starts.contains(statement));
            if waits {
                return Some(Exclusion::MayWait);
            }
            if let IrInstruction::Analysis(
                IrAnalysisInstruction::Call { call, .. }
                | IrAnalysisInstruction::ContextStart { call, .. },
            ) = instruction
            {
                one_word |= program
                    .boundaries
                    .get(call.callee.0 as usize)
                    .is_none_or(|boundary| boundary.one_word);
            }
        }
        if one_word {
            return Some(Exclusion::OneWordCell);
        }
        let leaves = statements.iter().any(|region| {
            self.checked(*region)
                .is_some_and(|statement| leaves(statement, &mut Vec::new(), 0, own))
        });
        leaves.then_some(Exclusion::Leaves)
    }

    /// The regions of a counted loop's body statements.
    pub(crate) fn body(&self, region: IrRegionId) -> &[IrRegionId] {
        &self.children[region.index()]
    }
}

/// Each statement by its node, its condition's node too, at any depth.
fn collect<'f>(
    statements: &'f [CheckedStatement],
    into: &mut HashMap<NodePath, &'f CheckedStatement>,
) {
    for statement in statements {
        match statement {
            CheckedStatement::Let { node_path, .. }
            | CheckedStatement::DestructuringLet { node_path, .. }
            | CheckedStatement::PropagateLet { node_path, .. }
            | CheckedStatement::Set { node_path, .. }
            | CheckedStatement::Evaluate { node_path, .. }
            | CheckedStatement::DropExpression { node_path, .. }
            | CheckedStatement::Return { node_path, .. }
            | CheckedStatement::Give { node_path, .. }
            | CheckedStatement::Break { node_path, .. }
            | CheckedStatement::Continue { node_path, .. } => {
                into.insert(node_path.clone(), statement);
            }
            CheckedStatement::Proof(proof) => {
                into.insert(proof.node_path.clone(), statement);
            }
            CheckedStatement::Match {
                condition,
                node_path,
                arms,
                ..
            }
            | CheckedStatement::ValueMatchLet {
                condition,
                node_path,
                arms,
                ..
            } => {
                into.insert(node_path.clone(), statement);
                if let Some(condition) = condition {
                    into.insert(condition.clone(), statement);
                }
                for arm in arms {
                    collect(&arm.body, into);
                }
            }
            CheckedStatement::Loop {
                node_path, body, ..
            }
            | CheckedStatement::CountedRange {
                node_path, body, ..
            }
            | CheckedStatement::Atomic {
                node_path, body, ..
            } => {
                into.insert(node_path.clone(), statement);
                collect(body, into);
            }
        }
    }
}

/// Whether a statement has an edge that leaves it other than by its normal
/// continuation [PAR-1]: a return or a failure edge, a break or continue to
/// a loop outside it (a continue of `own` ends an iteration normally), or a
/// delivery to an initializer outside it.
fn leaves(
    statement: &CheckedStatement,
    loops: &mut Vec<CheckedLoopId>,
    initializers: usize,
    own: Option<CheckedLoopId>,
) -> bool {
    match statement {
        CheckedStatement::Return { .. } | CheckedStatement::PropagateLet { .. } => true,
        CheckedStatement::Break { target, .. } => !loops.contains(target),
        CheckedStatement::Continue { target, .. } => {
            !loops.contains(target) && own != Some(*target)
        }
        CheckedStatement::Give { .. } => initializers == 0,
        CheckedStatement::Match { arms, .. } => arms.iter().any(|arm| {
            arm.body
                .iter()
                .any(|inner| leaves(inner, loops, initializers, own))
        }),
        CheckedStatement::ValueMatchLet { arms, .. } => arms.iter().any(|arm| {
            arm.body
                .iter()
                .any(|inner| leaves(inner, loops, initializers + 1, own))
        }),
        CheckedStatement::Loop { id, body, .. }
        | CheckedStatement::CountedRange { id, body, .. } => {
            loops.push(*id);
            let leaves = body
                .iter()
                .any(|inner| leaves(inner, loops, initializers, own));
            loops.pop();
            leaves
        }
        CheckedStatement::Atomic { body, .. } => body
            .iter()
            .any(|inner| leaves(inner, loops, initializers, own)),
        CheckedStatement::Let { .. }
        | CheckedStatement::DestructuringLet { .. }
        | CheckedStatement::Set { .. }
        | CheckedStatement::Evaluate { .. }
        | CheckedStatement::DropExpression { .. }
        | CheckedStatement::Proof(_) => false,
    }
}
