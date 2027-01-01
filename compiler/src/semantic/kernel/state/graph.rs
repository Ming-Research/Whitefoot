//! The control flow of one analysis-phase function: where each value is
//! defined, the edges into each block, dominators, natural loops, and the
//! content each root holds where a block begins.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::facts::Selected;
use super::{Point, StateFailure};
use crate::ir::{
    IrAnalysisInstruction, IrEnumType, IrFunction, IrInstruction, IrParameterOf, IrRootId,
    IrTerminator, IrValueId,
};

/// Where one value is defined, by block and position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Def {
    Instruction { block: usize, index: usize },
    Parameter { block: usize, slot: usize },
}

/// One edge into a block.
#[derive(Clone, Debug)]
pub(super) struct Edge {
    pub(super) from: usize,
    /// A jump's arguments, aligned with the target's parameters; a match
    /// edge has none.
    pub(super) arguments: Vec<IrValueId>,
    /// A match edge's scrutinee and what the edge selects.
    pub(super) selects: Option<(IrValueId, Selected)>,
    /// The target dominates the edge's source: a loop's backedge.
    pub(super) back: bool,
    /// The edge's position among its source's terminator targets.
    pub(super) slot: usize,
}

#[derive(Clone)]
pub(super) struct Graph {
    pub(super) defs: Vec<Option<Def>>,
    /// The edges into each block, by source block and then terminator order.
    pub(super) incoming: Vec<Vec<Edge>>,
    /// Reachable blocks in reverse postorder.
    pub(super) order: Vec<usize>,
    rank: Vec<usize>,
    idom: Vec<Option<usize>>,
    /// The blocks of each loop header's natural loop; empty for any other
    /// block.
    pub(super) bodies: Vec<Vec<usize>>,
    /// The root each content value is a content of.
    pub(super) content_roots: HashMap<IrValueId, IrRootId>,
    /// The binder's content at each counted loop's header, a value of its own
    /// there whether or not a backedge returns to the header [STATE-5].
    pub(super) binders: HashSet<IrValueId>,
    /// The states atomic statements hold. Two targets of one statement may
    /// name one object, whose state is then two of these roots.
    pub(super) held_states: HashSet<IrRootId>,
    /// The content a root held just before a write, call, rebinding or hold
    /// gave it this one.
    pub(super) previous: HashMap<IrValueId, IrValueId>,
    /// The content of each root where each block begins, every statement
    /// completed in order.
    entry: Rc<Vec<Contents>>,
    /// The blocks of overlapped members that begin with others.
    resumed_entry: HashMap<usize, Contents>,
    /// Where an overlapped member begins in a block, in order, with the
    /// contents it begins with.
    resumed: HashMap<usize, Vec<(usize, Contents)>>,
}

/// The content of each root at a point, none for one with no content yet.
type Contents = Vec<Option<IrValueId>>;

pub(super) fn successors(terminator: &IrTerminator) -> Vec<usize> {
    match terminator {
        IrTerminator::Unreachable | IrTerminator::Return { .. } => Vec::new(),
        IrTerminator::Jump { target, .. } => vec![target.index()],
        IrTerminator::Match { targets, .. } => {
            targets.iter().map(|target| target.block.index()).collect()
        }
        IrTerminator::IntegerMatch {
            targets, default, ..
        } => targets
            .iter()
            .map(|target| target.block.index())
            .chain(default.map(|block| block.index()))
            .collect(),
    }
}

impl Graph {
    pub(super) fn new(form: &IrFunction) -> Result<Self, StateFailure> {
        let count = form.blocks.len();
        let mut defs = vec![None; form.values.len()];
        let mut define = |value: IrValueId, def: Def| -> Result<(), StateFailure> {
            let slot = defs.get_mut(value.index()).ok_or_else(|| {
                StateFailure(format!("value {} is outside the value table", value.0))
            })?;
            if slot.is_some() {
                return Err(StateFailure(format!("value {} is defined twice", value.0)));
            }
            *slot = Some(def);
            Ok(())
        };
        let mut incoming: Vec<Vec<Edge>> = vec![Vec::new(); count];
        for (block, body) in form.blocks.iter().enumerate() {
            for (slot, (value, _)) in body.parameters.iter().enumerate() {
                define(*value, Def::Parameter { block, slot })?;
            }
            for (index, instruction) in body.instructions.iter().enumerate() {
                let results = match instruction {
                    IrInstruction::Define { result, .. } => vec![*result],
                    IrInstruction::Analysis(analysis) => analysis.results(),
                    IrInstruction::IndexedMark { .. }
                    | IrInstruction::StoreSlice { .. }
                    | IrInstruction::Store { .. }
                    | IrInstruction::Drops(_) => Vec::new(),
                };
                for result in results {
                    define(result, Def::Instruction { block, index })?;
                }
            }
            let mut add = |target: usize, edge: Edge| -> Result<(), StateFailure> {
                incoming
                    .get_mut(target)
                    .ok_or_else(|| {
                        StateFailure(format!("block {block} jumps outside the function"))
                    })?
                    .push(edge);
                Ok(())
            };
            match &body.terminator {
                IrTerminator::Jump {
                    target, arguments, ..
                } => add(
                    target.index(),
                    Edge {
                        from: block,
                        arguments: arguments.clone(),
                        selects: None,
                        back: false,
                        slot: 0,
                    },
                )?,
                IrTerminator::Match {
                    scrutinee,
                    enum_type,
                    targets,
                } => {
                    for (slot, target) in targets.iter().enumerate() {
                        let tag = match enum_type {
                            IrEnumType::Bool => super::truth_tag(target.tag == 1),
                            IrEnumType::Nominal(_) | IrEnumType::Source(_) => target.tag,
                        };
                        add(
                            target.block.index(),
                            Edge {
                                from: block,
                                arguments: Vec::new(),
                                selects: Some((*scrutinee, Selected::Tag(tag))),
                                back: false,
                                slot,
                            },
                        )?;
                    }
                }
                IrTerminator::IntegerMatch {
                    scrutinee,
                    targets,
                    default,
                } => {
                    for (slot, target) in targets.iter().enumerate() {
                        add(
                            target.block.index(),
                            Edge {
                                from: block,
                                arguments: Vec::new(),
                                selects: Some((*scrutinee, Selected::Integer(target.value))),
                                back: false,
                                slot,
                            },
                        )?;
                    }
                    if let Some(default) = default {
                        let others = targets.iter().map(|target| target.value).collect();
                        add(
                            default.index(),
                            Edge {
                                from: block,
                                arguments: Vec::new(),
                                selects: Some((*scrutinee, Selected::Other(others))),
                                back: false,
                                slot: targets.len(),
                            },
                        )?;
                    }
                }
                IrTerminator::Return { .. } | IrTerminator::Unreachable => {}
            }
        }
        let order = reverse_postorder(form);
        let mut rank = vec![usize::MAX; count];
        for (position, block) in order.iter().enumerate() {
            rank[*block] = position;
        }
        let idom = immediate_dominators(&order, &rank, &incoming);
        let mut graph = Self {
            defs,
            incoming,
            order,
            rank,
            idom,
            bodies: vec![Vec::new(); count],
            content_roots: HashMap::new(),
            binders: HashSet::new(),
            held_states: HashSet::new(),
            previous: HashMap::new(),
            entry: Rc::default(),
            resumed_entry: HashMap::new(),
            resumed: HashMap::new(),
        };
        graph.mark_loops();
        graph.contents(form)?;
        Ok(graph)
    }

    pub(super) fn reachable(&self, block: usize) -> bool {
        self.rank.get(block).is_some_and(|rank| *rank != usize::MAX)
    }

    /// Whether `dominator` dominates `block`, both reachable.
    pub(super) fn dominates(&self, dominator: usize, block: usize) -> bool {
        if !self.reachable(dominator) || !self.reachable(block) {
            return false;
        }
        let mut current = block;
        loop {
            if current == dominator {
                return true;
            }
            match self.idom[current] {
                Some(parent) if parent != current => current = parent,
                _ => return false,
            }
        }
    }

    /// A reachable block's immediate dominator; none for the entry.
    pub(super) fn idom_of(&self, block: usize) -> Option<usize> {
        self.idom
            .get(block)
            .copied()
            .flatten()
            .filter(|parent| *parent != block)
    }

    pub(super) fn is_header(&self, block: usize) -> bool {
        self.incoming[block].iter().any(|edge| edge.back)
    }

    /// A reachable block's position in the reverse postorder.
    pub(super) fn rank(&self, block: usize) -> Option<usize> {
        self.rank
            .get(block)
            .copied()
            .filter(|rank| *rank != usize::MAX)
    }

    /// The block the edge at `slot` of `from`'s terminator enters.
    pub(super) fn edge_target(form: &IrFunction, from: usize, slot: usize) -> Option<usize> {
        successors(&form.blocks.get(from)?.terminator)
            .get(slot)
            .copied()
    }

    /// Whether `block` lies in the natural loop of some header.
    pub(super) fn in_loop(&self, block: usize) -> bool {
        self.bodies.iter().any(|body| body.contains(&block))
    }

    /// The blocks of the innermost loop `block` is in, none where it is in
    /// no loop.
    pub(super) fn innermost_loop(&self, block: usize) -> &[usize] {
        let around = self.bodies.iter().filter(|body| body.contains(&block));
        around
            .min_by_key(|body| body.len())
            .map_or(&[], Vec::as_slice)
    }

    /// The edges into `block` that are not backedges, from reachable blocks,
    /// in the order of `block`'s incoming edges: the arms of a join, or a
    /// loop's entries. An arm's number, in a selection and in a guarded
    /// fact, is its position here.
    pub(super) fn arms(&self, block: usize) -> Vec<Edge> {
        self.incoming[block]
            .iter()
            .filter(|edge| !edge.back && self.reachable(edge.from))
            .cloned()
            .collect()
    }

    fn mark_loops(&mut self) {
        let count = self.incoming.len();
        for header in 0..count {
            for edge in 0..self.incoming[header].len() {
                let from = self.incoming[header][edge].from;
                if self.reachable(from) && self.dominates(header, from) {
                    self.incoming[header][edge].back = true;
                }
            }
        }
        for header in 0..count {
            let sources = self.incoming[header]
                .iter()
                .filter(|edge| edge.back)
                .map(|edge| edge.from)
                .collect::<Vec<_>>();
            if sources.is_empty() {
                continue;
            }
            let mut inside = vec![false; count];
            inside[header] = true;
            let mut pending = sources;
            while let Some(block) = pending.pop() {
                if inside[block] || !self.reachable(block) {
                    continue;
                }
                inside[block] = true;
                pending.extend(self.incoming[block].iter().map(|edge| edge.from));
            }
            self.bodies[header] = (0..count).filter(|block| inside[*block]).collect();
        }
    }

    /// Each block's entry contents, each content's root, and each written
    /// content's previous content, in reverse postorder: a block begins with
    /// what its immediate dominator ends with, and then its parameters.
    fn contents(&mut self, form: &IrFunction) -> Result<(), StateFailure> {
        let roots = form.analysis.roots.len();
        let count = form.blocks.len();
        let mut entries: Vec<Contents> = vec![Vec::new(); count];
        let mut ends: Vec<Contents> = vec![Vec::new(); count];
        for position in 0..self.order.len() {
            let block = self.order[position];
            let mut running = match self.idom[block] {
                Some(parent) if parent != block => ends[parent].clone(),
                _ => vec![None; roots],
            };
            let body = &form.blocks[block];
            for (slot, (value, _)) in body.parameters.iter().enumerate() {
                let role = body.parameter_roles.get(slot).ok_or_else(|| {
                    StateFailure(format!("block {block} has a parameter with no role"))
                })?;
                if let IrParameterOf::Content(root) = role.of {
                    let entry = running.get_mut(root.index()).ok_or_else(|| {
                        StateFailure(format!("root {} is outside the table", root.0))
                    })?;
                    *entry = Some(*value);
                    self.content_roots.insert(*value, root);
                    if form.analysis.counted_binder(block, role) {
                        self.binders.insert(*value);
                    }
                }
            }
            entries[block].clone_from(&running);
            for instruction in &body.instructions {
                let IrInstruction::Analysis(analysis) = instruction else {
                    continue;
                };
                if let IrAnalysisInstruction::Hold { root, .. } = analysis {
                    self.held_states.insert(*root);
                }
                for write in analysis.new_contents() {
                    let entry = running.get_mut(write.root.index()).ok_or_else(|| {
                        StateFailure(format!("root {} is outside the table", write.root.0))
                    })?;
                    if let Some(previous) = *entry {
                        self.previous.insert(write.content, previous);
                    }
                    *entry = Some(write.content);
                    self.content_roots.insert(write.content, write.root);
                }
            }
            ends[block] = running;
        }
        self.entry = Rc::new(entries);
        Ok(())
    }

    /// Gives the overlapped member that begins at `begins`, whose blocks are
    /// `blocks`, the contents at `start`, where the first member begins, in
    /// place of those the members before it leave [PAR-1]. `anew` says which
    /// roots have a content of their own there where they have none at
    /// `start`: such a content has no definition, and nothing is known of it.
    ///
    /// The members before are then in no chain of contents that a later one
    /// ends with, so nothing after the last is to be read.
    pub(super) fn resume(
        &mut self,
        form: &IrFunction,
        (start, begins): (Point, Point),
        blocks: &HashSet<usize>,
        anew: impl Fn(IrRootId) -> bool,
    ) {
        let own = begins.block.index();
        let mut contents = self.contents_at(form, start, true);
        let ended = self.contents_at(form, begins, false);
        let mut instead = HashMap::new();
        for (index, (before, after)) in contents.iter_mut().zip(ended).enumerate() {
            let (Some(after), Some(root)) = (after, IrRootId::from_index(index)) else {
                continue;
            };
            if before.is_none() && anew(root) {
                *before = IrValueId::from_index(self.defs.len());
                self.defs.push(None);
                self.content_roots
                    .extend(before.map(|content| (content, root)));
            }
            let before = *before.get_or_insert(after);
            if before != after {
                instead.insert(after, before);
            }
        }
        if instead.is_empty() {
            return;
        }
        for block in blocks.iter().copied().filter(|block| *block != own) {
            let entry = self
                .resumed_entry
                .entry(block)
                .or_insert_with(|| self.entry[block].clone());
            for content in entry.iter_mut().flatten() {
                *content = instead.get(content).copied().unwrap_or(*content);
            }
            // An edge into the block the member begins in is not its own.
            for edge in self.incoming[block]
                .iter_mut()
                .filter(|edge| blocks.contains(&edge.from))
            {
                for argument in &mut edge.arguments {
                    *argument = instead.get(argument).copied().unwrap_or(*argument);
                }
            }
        }
        for block in blocks {
            let from = if *block == own { begins.index } else { 0 };
            for instruction in form.blocks[*block].instructions.iter().skip(from) {
                let IrInstruction::Analysis(analysis) = instruction else {
                    continue;
                };
                for write in analysis.new_contents() {
                    if let Some(previous) = self.previous.get_mut(&write.content) {
                        *previous = instead.get(previous).copied().unwrap_or(*previous);
                    }
                }
            }
        }
        let resumed = self.resumed.entry(own).or_default();
        let place = resumed
            .iter()
            .take_while(|(index, _)| *index <= begins.index)
            .count();
        resumed.insert(place, (begins.index, contents));
    }

    /// Each root's content at `point`: what the state reads there where
    /// `resumed`, and otherwise what every statement completed in order
    /// leaves there.
    fn contents_at(&self, form: &IrFunction, point: Point, resumed: bool) -> Contents {
        let block = point.block.index();
        let (from, mut contents) = if resumed {
            let (from, contents) = self.begun(block, point.index);
            (from, contents.to_vec())
        } else {
            (0, self.entry[block].clone())
        };
        for instruction in form.blocks[block]
            .instructions
            .iter()
            .take(point.index)
            .skip(from)
        {
            if let IrInstruction::Analysis(analysis) = instruction {
                for write in analysis.new_contents() {
                    if let Some(content) = contents.get_mut(write.root.index()) {
                        *content = Some(write.content);
                    }
                }
            }
        }
        contents
    }

    /// The last place at or before `index` of `block` where contents are
    /// given, and those.
    fn begun(&self, block: usize, index: usize) -> (usize, &[Option<IrValueId>]) {
        let resumed = self
            .resumed
            .get(&block)
            .into_iter()
            .flatten()
            .rev()
            .find(|(from, _)| *from <= index);
        match resumed {
            Some((from, contents)) => (*from, contents.as_slice()),
            None => {
                let entry = self
                    .resumed_entry
                    .get(&block)
                    .or_else(|| self.entry.get(block));
                (0, entry.map_or(&[], Vec::as_slice))
            }
        }
    }

    /// The content `root` holds before instruction `index` of `block`.
    pub(super) fn content_at(
        &self,
        form: &IrFunction,
        root: IrRootId,
        block: usize,
        index: usize,
    ) -> Option<IrValueId> {
        let (from, contents) = self.begun(block, index);
        let mut content = contents.get(root.index()).copied().flatten();
        for instruction in form
            .blocks
            .get(block)?
            .instructions
            .iter()
            .take(index)
            .skip(from)
        {
            if let IrInstruction::Analysis(analysis) = instruction {
                for write in analysis.new_contents() {
                    if write.root == root {
                        content = Some(write.content);
                    }
                }
            }
        }
        content
    }
}

fn reverse_postorder(form: &IrFunction) -> Vec<usize> {
    let count = form.blocks.len();
    let mut order = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
    if count > 0 {
        visited[0] = true;
        stack.push((0, successors(&form.blocks[0].terminator), 0));
    }
    while let Some((block, next, cursor)) = stack.last_mut() {
        if let Some(successor) = next.get(*cursor).copied() {
            *cursor += 1;
            if successor < count && !visited[successor] {
                visited[successor] = true;
                let targets = successors(&form.blocks[successor].terminator);
                stack.push((successor, targets, 0));
            }
        } else {
            order.push(*block);
            stack.pop();
        }
    }
    order.reverse();
    order
}

/// Immediate dominators by the iterative algorithm over reverse postorder
/// (Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm", 2001);
/// `None` for an unreachable block, and the entry its own.
fn immediate_dominators(
    order: &[usize],
    rank: &[usize],
    incoming: &[Vec<Edge>],
) -> Vec<Option<usize>> {
    let count = rank.len();
    let mut idom: Vec<Option<usize>> = vec![None; count];
    let Some(entry) = order.first().copied() else {
        return idom;
    };
    idom[entry] = Some(entry);
    let intersect = |idom: &[Option<usize>], mut left: usize, mut right: usize| {
        while left != right {
            while rank[left] > rank[right] {
                left = idom[left].unwrap_or(entry);
            }
            while rank[right] > rank[left] {
                right = idom[right].unwrap_or(entry);
            }
        }
        left
    };
    let mut changed = true;
    while changed {
        changed = false;
        for block in order.iter().skip(1) {
            let mut new = None;
            for edge in &incoming[*block] {
                if rank[edge.from] != usize::MAX && idom[edge.from].is_some() {
                    new = Some(match new {
                        None => edge.from,
                        Some(current) => intersect(&idom, edge.from, current),
                    });
                }
            }
            if new.is_some() && idom[*block] != new {
                idom[*block] = new;
                changed = true;
            }
        }
    }
    idom
}
