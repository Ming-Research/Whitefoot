//! A counted loop as the overlap permission judges two of its iterations
//! [PAR-2]: its header, its binder's header value, the values its endpoints
//! gave, and the content each other root enters the loop with, read from the
//! analysis phase's loop region.

use std::collections::HashMap;

use super::values::{Condition, Node, Step, ValueId};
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
    /// A loop whose test no backedge returns to, as where its body always
    /// leaves: the body runs at most once, and its binder is the value the
    /// entry gives, with no value of its own in each of two iterations.
    Once,
    Counted(CountedLoop),
}

/// The failure of a judgment that names two iterations of a loop whose body
/// runs at most once [`Iterations::Once`].
pub(crate) fn no_two_iterations(region: IrRegionId) -> StateFailure {
    StateFailure(format!(
        "the counted loop of region {} has no backedge, so its binder has no value of its own in each of two iterations",
        region.0
    ))
}

impl State<'_> {
    /// The iterations of `region`'s counted loop. The header is the block
    /// whose test is the loop's own `<` of its binder and upper endpoint,
    /// whether or not a backedge returns to it. A loop region with no such
    /// test, a header entered by more than one edge, or a header a backedge
    /// returns to that carries no binder, is a failure.
    pub(crate) fn counted_loop(&mut self, region: IrRegionId) -> Result<Iterations, StateFailure> {
        let form = self.form;
        let ir_region = form
            .analysis
            .regions
            .get(region.index())
            .ok_or_else(|| StateFailure(format!("region {} is outside the table", region.0)))?;
        if !matches!(ir_region.kind, IrRegionKind::CountedLoop(_)) {
            return Ok(Iterations::Unreached);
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
            return Ok(Iterations::Unreached);
        }
        let block = &form.blocks[header];
        let &[current, upper] = compared.as_slice() else {
            return Err(StateFailure(format!("the counted loop's header {header} compares no binder")));
        };
        let binder = block
            .instructions
            .iter()
            .find_map(|instruction| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Read { result, place }) if *result == current => {
                    form.analysis.places.get(place.index()).map(|place| place.base)
                }
                _ => None,
            })
            .ok_or_else(|| StateFailure(format!("the counted loop's header {header} reads no binder")))?;
        let arms = self.graph.arms(header);
        let [entering] = arms.as_slice() else {
            return Err(StateFailure(format!(
                "the counted loop's header {header} has {} entering edges",
                arms.len()
            )));
        };
        // Without a backedge, the analysis phase passes the entry's contents
        // straight to the body, and the header carries no binder.
        if !self.graph.is_header(header) {
            return Ok(Iterations::Once);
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
        let upper = self.class(upper)?;
        let entry = Point::at(entering.from, form.blocks[entering.from].instructions.len())?;
        Ok(Iterations::Counted(CountedLoop {
            region,
            header: IrBlockId(u32::try_from(header).map_err(|_| StateFailure("too many blocks".to_owned()))?),
            binder,
            counter_content,
            counter,
            entered,
            lower,
            upper,
            entry,
        }))
    }

    /// Whether `block` lies in `counted`: its header dominates it.
    pub(crate) fn in_counted(&self, counted: &CountedLoop, block: IrBlockId) -> bool {
        self.dominates(counted.header, block)
    }

    fn defined_in(&self, counted: &CountedLoop, value: IrValueId) -> bool {
        self.definition_block(value).is_some_and(|block| self.in_counted(counted, block))
    }

    /// Whether `value` may differ between two iterations of `counted`: it
    /// reads a value the loop's blocks define, or a join of the loop selects
    /// it. `seen` keeps the answers.
    pub(crate) fn varies(&self, counted: &CountedLoop, value: ValueId, seen: &mut HashMap<ValueId, bool>) -> bool {
        if let Some(varies) = seen.get(&value) {
            return *varies;
        }
        // A value's definition names only values interned before it.
        seen.insert(value, false);
        let varies = match self.node(value) {
            Node::Opaque(defined) => self.defined_in(counted, *defined),
            Node::Operation { operands, .. } => operands.iter().any(|operand| self.varies(counted, *operand, seen)),
            Node::Construct { fields, .. } => fields.iter().any(|field| self.varies(counted, *field, seen)),
            Node::Entry { path, .. } => self.path_varies(counted, path, seen),
            Node::Leaf { content, path } | Node::Header { content, path } | Node::Fresh { content, path } => {
                self.defined_in(counted, *content) || self.path_varies(counted, path, seen)
            }
            Node::Sub { value, path } => self.varies(counted, *value, seen) || self.path_varies(counted, path, seen),
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => {
                self.varies(counted, *then, seen)
                    || self.varies(counted, *otherwise, seen)
                    || conditions
                        .iter()
                        .flat_map(Condition::operands)
                        .any(|operand| self.varies(counted, operand, seen))
            }
            Node::Select { join, arms } => {
                self.in_counted(counted, *join) || arms.iter().any(|arm| self.varies(counted, *arm, seen))
            }
            Node::Offset { value, .. } => self.varies(counted, *value, seen),
            Node::Constant(_) | Node::Unspecified => false,
        };
        seen.insert(value, varies);
        varies
    }

    /// Whether a value a step of `path` names may differ between two
    /// iterations of `counted`.
    pub(crate) fn path_varies(&self, counted: &CountedLoop, path: &[Step], seen: &mut HashMap<ValueId, bool>) -> bool {
        path.iter()
            .any(|step| step.values().into_iter().any(|value| self.varies(counted, value, seen)))
    }

    /// The block that defines `value`.
    pub(crate) fn definition_block(&self, value: IrValueId) -> Option<IrBlockId> {
        let block = match self.graph.defs.get(value.index()).copied().flatten()? {
            super::graph::Def::Instruction { block, .. } | super::graph::Def::Parameter { block, .. } => block,
        };
        u32::try_from(block).ok().map(IrBlockId)
    }
}
