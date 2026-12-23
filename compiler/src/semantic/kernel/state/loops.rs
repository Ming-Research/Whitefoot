//! A counted loop as the overlap permission judges two of its iterations
//! [PAR-2]: its header, its binder's header value, the values its endpoints
//! gave, and the content each other root enters the loop with, read from the
//! analysis phase's loop region.
//!
//! Where no backedge returns to a loop's test, as where its body always
//! leaves or never completes, the analysis phase binds the binder to the
//! value the entry gives, since in order only the first iteration runs; two
//! iterations are judged in a state that frees that binder
//! [`State::free_binder`], where it is one iteration's value as a header's
//! binder is.

use std::collections::HashMap;

use super::values::{Condition, Node, Reading, Step, Taken, Unread, ValueId};
use super::{Point, State, StateFailure};
use crate::IrOperation;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrInstruction, IrIntegerOperation, IrParameterOf, IrRegionId,
    IrRegionKind, IrRootId, IrTerminator, IrValueId,
};

/// One counted loop of a function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CountedLoop {
    pub(crate) region: IrRegionId,
    pub(crate) header: IrBlockId,
    pub(crate) binder: IrRootId,
    /// The binder's content at the header.
    pub(crate) counter_content: IrValueId,
    /// The binder's header value: one iteration's binder.
    pub(crate) counter: ValueId,
    /// The binder in the first and in the second iteration, the values a
    /// separation certificate's `i` and `j` name [PAR-3]: a problem over two
    /// iterations reads each as `counter` in its iteration.
    pub(crate) names: [ValueId; 2],
    /// Each other root's content at the header, with the content the loop's
    /// entry passes it.
    pub(crate) entered: HashMap<IrValueId, IrValueId>,
    /// The values the endpoints gave: the lower one, which the binder starts
    /// at, and the upper one the header compares the binder with.
    pub(crate) lower: ValueId,
    pub(crate) upper: ValueId,
    /// The point after the endpoints are evaluated: the jump into the header.
    pub(crate) entry: Point,
}

/// How the iterations of a counted loop's region stand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Iterations {
    /// Another region, or a loop whose test no path reaches: no iteration of
    /// it runs to be judged.
    Unreached,
    /// A loop whose test no backedge returns to, in a state that has not
    /// freed its binder: the binder is the value the entry gives, with no
    /// value of its own in each of two iterations.
    Once,
    Counted(CountedLoop),
}

/// The test of a counted loop: its block, the upper endpoint it compares
/// the binder's read with, and the binder.
struct Test {
    header: usize,
    upper: IrValueId,
    binder: IrRootId,
}

impl State<'_> {
    /// The iterations of `region`'s counted loop. The header is the block
    /// whose test is the loop's own `<` of its binder and upper endpoint,
    /// whether or not a backedge returns to it. A loop region with no such
    /// test, a header entered by more than one edge, or a header a backedge
    /// returns to that carries no binder, is a failure.
    pub(crate) fn counted_loop(&mut self, region: IrRegionId) -> Result<Iterations, StateFailure> {
        let Some(Test { header, upper, binder }) = self.test(region)? else {
            return Ok(Iterations::Unreached);
        };
        let form = self.form;
        let block = &form.blocks[header];
        let arms = self.graph.arms(header);
        let [entering] = arms.as_slice() else {
            return Err(StateFailure(format!(
                "the counted loop's header {header} has {} entering edges",
                arms.len()
            )));
        };
        let entry = Point::at(entering.from, form.blocks[entering.from].instructions.len())?;
        let header_id = IrBlockId(u32::try_from(header).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        let upper = self.class(upper)?;
        // Without a backedge, the analysis phase passes the entry's contents
        // straight to the body, and the header carries no binder.
        if !self.graph.is_header(header) {
            let content = self.content_at(binder, Point::at(header, 0)?);
            let Some(counter_content) = content.filter(|content| self.freed_binder == Some(*content)) else {
                return Ok(Iterations::Once);
            };
            let lower = self.bound(counter_content)?;
            let counter = self.leaf(counter_content, Vec::new())?;
            let names = self.name_iterations(counter)?;
            return Ok(Iterations::Counted(CountedLoop {
                region,
                header: header_id,
                binder,
                counter_content,
                counter,
                names,
                entered: HashMap::new(),
                lower,
                upper,
                entry,
            }));
        }
        let mut entered = HashMap::new();
        let mut counter = None;
        for (slot, (parameter, _)) in block.parameters.iter().enumerate() {
            let Some(IrParameterOf::Content(root)) = block.parameter_roles.get(slot).map(|role| role.of) else {
                continue;
            };
            let argument = *entering
                .arguments
                .get(slot)
                .ok_or_else(|| StateFailure(format!("the jump into header {header} lacks an argument")))?;
            if root == binder {
                counter = Some((*parameter, argument));
            } else {
                entered.insert(*parameter, argument);
            }
        }
        let (counter_content, start) =
            counter.ok_or_else(|| StateFailure(format!("the counted loop's header {header} carries no binder")))?;
        let lower = self.leaf(start, Vec::new())?;
        let counter = self.leaf(counter_content, Vec::new())?;
        let names = self.name_iterations(counter)?;
        Ok(Iterations::Counted(CountedLoop {
            region,
            header: header_id,
            binder,
            counter_content,
            counter,
            names,
            entered,
            lower,
            upper,
            entry,
        }))
    }

    /// The values `i` and `j` of a separation certificate name [PAR-3]: one
    /// per iteration of the loop whose binder is `counter`, of its type. The
    /// state reads a certificate's `Iteration` roots as the names of the
    /// loop it last gave two iterations.
    fn name_iterations(&mut self, counter: ValueId) -> Result<[ValueId; 2], StateFailure> {
        let ty = self.values.ty(counter);
        let mut names = [counter; 2];
        for (position, name) in names.iter_mut().enumerate() {
            let iteration = u8::try_from(position + 1).map_err(|_| StateFailure("too many iterations".to_owned()))?;
            *name = self.values.intern(Node::Iteration(iteration));
            if let Some(ty) = ty {
                self.values.note_type(*name, ty)?;
            }
        }
        self.iteration_names = Some(names);
        Ok(names)
    }

    /// Frees the binder of `region`'s counted loop, which no backedge
    /// returns to: this state names it, where the loop's test reads it, as
    /// one iteration's value [PAR-2], and [`State::counted_loop`] then gives
    /// the loop's two iterations. A state frees a binder before it forms any
    /// value, so no value it gives names the binder as the entry's value.
    pub(crate) fn free_binder(&mut self, region: IrRegionId) -> Result<(), StateFailure> {
        if !self.leaves.is_empty() || !self.classes.is_empty() || self.freed_binder.is_some() {
            return Err(StateFailure(format!(
                "the binder of region {} is freed in a state that has formed values",
                region.0
            )));
        }
        let Some(Test { header, binder, .. }) = self.test(region)? else {
            return Err(StateFailure(format!("the counted loop of region {} is not reached", region.0)));
        };
        if self.graph.is_header(header) {
            return Err(StateFailure(format!("a backedge returns to the test of region {}", region.0)));
        }
        let content = self
            .content_at(binder, Point::at(header, 0)?)
            .ok_or_else(|| StateFailure(format!("the binder of region {} has no content at its test", region.0)))?;
        self.freed_binder = Some(content);
        Ok(())
    }

    /// The test of `region`'s counted loop: none where the region is no
    /// counted loop or no path reaches the test; a failure where it has no
    /// test of its binder.
    fn test(&self, region: IrRegionId) -> Result<Option<Test>, StateFailure> {
        let form = self.form;
        let ir_region = form
            .analysis
            .regions
            .get(region.index())
            .ok_or_else(|| StateFailure(format!("region {} is outside the table", region.0)))?;
        if !matches!(ir_region.kind, IrRegionKind::CountedLoop(_)) {
            return Ok(None);
        }
        let tested = ir_region.blocks.clone().map(|block| block as usize).find_map(|header| {
            let block = form.blocks.get(header)?;
            let IrTerminator::Match { scrutinee, .. } = &block.terminator else {
                return None;
            };
            block
                .instructions
                .iter()
                .zip(&block.origins)
                .find_map(|(instruction, origin)| match instruction {
                    IrInstruction::Define {
                        result,
                        operation:
                            IrOperation::Integer {
                                operation: IrIntegerOperation::Less,
                                arguments,
                                ..
                            },
                        ..
                    } if result == scrutinee && origin.statement == region => Some((header, arguments.clone())),
                    _ => None,
                })
        });
        let Some((header, compared)) = tested else {
            return Err(StateFailure(format!("the counted loop of region {} tests no binder", region.0)));
        };
        // A loop whose test no path reaches has no access to judge.
        if !self.graph.reachable(header) {
            return Ok(None);
        }
        let &[current, upper] = compared.as_slice() else {
            return Err(StateFailure(format!("the counted loop's header {header} compares no binder")));
        };
        let binder = form.blocks[header]
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place, .. }) if *result == current => {
                    form.analysis.places.get(place.index()).map(|place| place.base)
                }
                _ => None,
            })
            .ok_or_else(|| StateFailure(format!("the counted loop's header {header} reads no binder")))?;
        Ok(Some(Test { header, upper, binder }))
    }

    /// The header of `region`'s counted loop, where a path reaches it.
    pub(crate) fn counted_header(&self, region: IrRegionId) -> Result<Option<IrBlockId>, StateFailure> {
        Ok(self.test(region)?.and_then(|test| u32::try_from(test.header).ok()).map(IrBlockId))
    }

    /// The value the entry binds a freed binder's content to: the value its
    /// declaring write writes.
    fn bound(&mut self, content: IrValueId) -> Result<ValueId, StateFailure> {
        let form = self.form;
        let (block, index) = match self.graph.defs.get(content.index()).copied().flatten() {
            Some(super::graph::Def::Instruction { block, index }) => (block, index),
            _ => return Err(StateFailure(format!("the freed binder's content {} is no write's", content.0))),
        };
        let IrInstruction::Analysis(IrAnalysisInstruction::Write { value, .. }) = &form.blocks[block].instructions[index]
        else {
            return Err(StateFailure(format!("the freed binder's content {} is no write's", content.0)));
        };
        self.class(*value)
    }

    /// Whether `block` lies in `counted`: its header dominates it.
    pub(crate) fn in_counted(&self, counted: &CountedLoop, block: IrBlockId) -> bool {
        self.dominates(counted.header, block)
    }

    /// Whether `value` may differ between two iterations of `counted`: it is
    /// the binder's header value, reads a value the loop's blocks define, or
    /// a join of the loop selects it. `seen` keeps the answers.
    pub(crate) fn varies(&self, counted: &CountedLoop, value: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
        seen.insert(counted.counter, true);
        self.varies_within(&|block| self.in_counted(counted, block), value, seen)
    }

    /// Whether `value` may differ between two iterations of the loop whose
    /// header is `header`, a value read after the loop included: its last
    /// iteration's. `seen` keeps the answers.
    pub(crate) fn varies_in_loop(&self, header: IrBlockId, value: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
        self.varies_within(&|block| self.graph.bodies[header.index()].contains(&block.index()), value, seen)
    }

    /// Whether `value` is one a block `inside` holds defines or selects, or
    /// names such a value.
    fn varies_within(
        &self,
        inside: &dyn Fn(IrBlockId) -> bool,
        value: ValueId,
        seen: &mut HashMap<ValueId, bool>,
    ) -> bool {
        if let Some(varies) = seen.get(&value) {
            return *varies;
        }
        // A value's definition names only values interned before it.
        seen.insert(value, false);
        let defined = |value: IrValueId| self.definition_block(value).is_some_and(inside);
        let varies = match self.node(value) {
            Node::Opaque(value) => defined(*value),
            Node::Operation { operands, .. } => operands.iter().any(|operand| self.varies_within(inside, *operand, seen)),
            Node::Construct { fields, .. } => fields.iter().any(|field| self.varies_within(inside, *field, seen)),
            Node::Entry { path, .. } => self.path_varies_within(inside, path, seen),
            Node::Leaf { content, path } | Node::Header { content, path } | Node::Fresh { content, path } => {
                defined(*content) || self.path_varies_within(inside, path, seen)
            }
            Node::Sub { value, path } | Node::OverCeiling(Unread::Below { value, path }) => {
                self.varies_within(inside, *value, seen) || self.path_varies_within(inside, path, seen)
            }
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                self.varies_within(inside, *then, seen)
                    || self.varies_within(inside, *otherwise, seen)
                    || conditions.iter().any(|condition| match condition {
                        Condition::Taken { join, .. } => inside(*join),
                        _ => condition
                            .operands()
                            .into_iter()
                            .any(|operand| self.varies_within(inside, operand, seen)),
                    })
            }
            Node::Select { join, arms } | Node::OverCeiling(Unread::Joined { join, arms }) => {
                inside(*join) || arms.iter().any(|arm| self.varies_within(inside, *arm, seen))
            }
            Node::Target { content, .. } => defined(*content),
            Node::ReadBack { read, written } => {
                self.varies_within(inside, *written, seen) || self.reading_varies(inside, read, seen)
            }
            Node::OverCeiling(Unread::Place(read)) => self.reading_varies(inside, read, seen),
            Node::OverCeiling(Unread::Element { window, taken, below }) => {
                self.reading_varies(inside, window, seen)
                    || self.path_varies_within(inside, below, seen)
                    || matches!(taken, Taken::At(index) if self.varies_within(inside, *index, seen))
            }
            Node::OverCeiling(Unread::Leaf { content, path }) => {
                defined(*content) || self.path_varies_within(inside, path, seen)
            }
            Node::Sum { terms, .. } => terms.iter().any(|(value, _)| self.varies_within(inside, *value, seen)),
            // The binder of one iteration is another value in the other.
            Node::Iteration(_) => true,
            // One iteration's value is one value in both, and so is an
            // arbitrary integer.
            Node::InIteration { .. }
            | Node::Binder(_)
            | Node::Constant(_)
            | Node::ConstGeneric(_)
            | Node::DerivedConst(_)
            | Node::NamedConst(_)
            | Node::Unspecified => false,
            #[cfg(test)]
            Node::WaitParameter(_) => false,
        };
        seen.insert(value, varies);
        varies
    }

    fn reading_varies(
        &self,
        inside: &dyn Fn(IrBlockId) -> bool,
        read: &Reading,
        seen: &mut HashMap<ValueId, bool>,
    ) -> bool {
        self.varies_within(inside, read.reference, seen)
            || self.path_varies_within(inside, &read.path, seen)
            || read
                .contents
                .iter()
                .any(|(_, content)| self.definition_block(*content).is_some_and(inside))
    }

    /// Whether a value a step of `path` names may differ between two
    /// iterations of `counted`.
    pub(crate) fn path_varies(&self, counted: &CountedLoop, path: &[Step], seen: &mut HashMap<ValueId, bool>) -> bool {
        seen.insert(counted.counter, true);
        self.path_varies_within(&|block| self.in_counted(counted, block), path, seen)
    }

    fn path_varies_within(
        &self,
        inside: &dyn Fn(IrBlockId) -> bool,
        path: &[Step],
        seen: &mut HashMap<ValueId, bool>,
    ) -> bool {
        path.iter()
            .any(|step| step.values().into_iter().any(|value| self.varies_within(inside, value, seen)))
    }

    /// The header of each loop built within `blocks`, a statement's.
    pub(crate) fn loop_headers(&self, blocks: std::ops::Range<u32>) -> Vec<IrBlockId> {
        blocks
            .filter(|block| self.graph.is_header(*block as usize))
            .map(IrBlockId)
            .collect()
    }

    /// The block that defines `value`.
    pub(crate) fn definition_block(&self, value: IrValueId) -> Option<IrBlockId> {
        let block = match self.graph.defs.get(value.index()).copied().flatten()? {
            super::graph::Def::Instruction { block, .. } | super::graph::Def::Parameter { block, .. } => block,
        };
        u32::try_from(block).ok().map(IrBlockId)
    }
}
