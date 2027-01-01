//! Joins: block parameters where incoming contents differ, and the removal
//! of every parameter whose incoming arguments other than itself are one
//! definition, a counted loop's binder at its header apart.

use std::collections::HashSet;

use super::super::SemanticCompilerFailure;
use super::super::model::{CheckedStatement, CheckedType};
use super::{Builder, Edge, State};
use crate::ir::{
    IrBlockId, IrFunction, IrInstruction, IrParameterOf, IrParameterRole, IrRootId, IrRootKey,
    IrTerminator, IrValueId,
};

impl Builder<'_> {
    /// Forms the join `edges` reach, in the current region. A root gets a
    /// parameter only where its content differs between edges; a root some
    /// edge does not hold is out of scope after the join. `delivered` is the
    /// type a value initializer's arms deliver. With no edge, nothing after
    /// the join is reachable.
    pub(super) fn join(
        &mut self,
        edges: Vec<Edge>,
        delivered: Option<CheckedType>,
    ) -> Result<Option<IrValueId>, SemanticCompilerFailure> {
        if edges.is_empty() {
            self.current = None;
            return Ok(None);
        }
        let block = self.new_block()?;
        let roots = edges.iter().map(|edge| edge.state.len()).max().unwrap_or(0);
        let mut state: State = vec![None; roots];
        let mut parameters = Vec::new();
        for (root, slot) in state.iter_mut().enumerate() {
            let mut contents = edges
                .iter()
                .map(|edge| edge.state.get(root).copied().flatten());
            let Some(Some(first)) = contents.next() else {
                continue;
            };
            let mut differs = false;
            let mut held = true;
            for content in contents {
                match content {
                    Some(content) => differs |= content != first,
                    None => held = false,
                }
            }
            if !held {
                continue;
            }
            *slot = Some(first);
            if differs {
                let root = IrRootId::from_index(root).ok_or(self.failure)?;
                parameters.push(IrParameterOf::Content(root));
            }
        }
        if delivered.is_some() {
            parameters.push(IrParameterOf::Delivered);
        }
        let mut delivered_value = None;
        for of in &parameters {
            let value = match (of, delivered) {
                (IrParameterOf::Content(root), _) => {
                    let value = self.content_value(*root)?;
                    state[root.index()] = Some(value);
                    value
                }
                (IrParameterOf::Delivered, Some(ty)) => {
                    let value = self.value(ty)?;
                    delivered_value = Some(value);
                    value
                }
                (IrParameterOf::Delivered, None) => return Err(self.failure),
            };
            let ty = self.values[value.index()];
            let pending = &mut self.blocks[block.index()];
            pending.parameters.push((value, ty));
            pending.parameter_roles.push(IrParameterRole {
                region: self.region,
                of: *of,
            });
        }
        // [REF-1] a path joined from several edges names what any of them
        // names.
        for (index, of) in parameters.iter().enumerate() {
            let incoming = edges.iter().map(|edge| match of {
                IrParameterOf::Content(root) => edge.state.get(root.index()).copied().flatten(),
                IrParameterOf::Delivered => edge.delivered,
            });
            if let Some(roots) = self.united_targets(incoming) {
                let value = self.blocks[block.index()].parameters[index].0;
                self.targets.insert(value, roots);
            }
        }
        for edge in edges {
            let arguments = parameters
                .iter()
                .map(|of| match of {
                    IrParameterOf::Content(root) => edge.state.get(root.index()).copied().flatten(),
                    IrParameterOf::Delivered => edge.delivered,
                })
                .collect::<Option<Vec<_>>>()
                .ok_or(self.failure)?;
            self.blocks[edge.from.index()].terminator = Some(IrTerminator::Jump {
                target: block,
                arguments,
                drops: Vec::new(),
            });
        }
        self.current = Some(block);
        self.state = state;
        Ok(delivered_value)
    }

    /// A loop header carrying every root in scope, entered from the current
    /// block. The final pass removes the parameters of roots no backedge
    /// changes, and keeps a counted loop's binder [STATE-5]. A reference variable `body` never gives another path keeps
    /// naming what it named on entry.
    pub(super) fn loop_header(
        &mut self,
        body: &[CheckedStatement],
        id: crate::semantic::model::CheckedLoopId,
        binder: Option<crate::semantic::model::BindingId>,
    ) -> Result<(IrBlockId, Vec<IrRootId>), SemanticCompilerFailure> {
        let header = self.new_block()?;
        self.tables.loops.insert(
            header.0,
            crate::ir::analysis::LoopInputs {
                id,
                binder,
                next: Vec::new(),
            },
        );
        // The variables `body` rebinds, read once, on the first carried
        // reference variable.
        let mut rebound: Option<HashSet<_>> = None;
        let mut carried = Vec::new();
        let mut arguments = Vec::new();
        let mut state: State = vec![None; self.state.len()];
        for (root, content) in self.state.clone().into_iter().enumerate() {
            let Some(content) = content else {
                continue;
            };
            let root = IrRootId::from_index(root).ok_or(self.failure)?;
            let value = self.content_value(root)?;
            let ty = self.values[value.index()];
            let pending = &mut self.blocks[header.index()];
            pending.parameters.push((value, ty));
            pending.parameter_roles.push(IrParameterRole {
                region: self.region,
                of: IrParameterOf::Content(root),
            });
            if let IrRootKey::Holder(binding) = self.tables.roots[root.index()].key {
                let rebound = rebound.get_or_insert_with(|| {
                    let mut rebound = HashSet::new();
                    super::roots::rebound_bindings(body, &mut rebound);
                    rebound
                });
                if !rebound.contains(&binding) {
                    self.pass_targets(content, value);
                }
            }
            carried.push(root);
            arguments.push(content);
            state[root.index()] = Some(value);
        }
        self.terminate(IrTerminator::Jump {
            target: header,
            arguments,
            drops: Vec::new(),
        });
        self.current = Some(header);
        self.state = state;
        Ok((header, carried))
    }

    /// Jumps back to a loop header with the current content of every root it
    /// carries.
    pub(super) fn backedge(
        &mut self,
        header: IrBlockId,
        carried: &[IrRootId],
    ) -> Result<(), SemanticCompilerFailure> {
        if self.current.is_none() {
            return Ok(());
        }
        let arguments = carried
            .iter()
            .map(|root| self.state.get(root.index()).copied().flatten())
            .collect::<Option<Vec<_>>>()
            .ok_or(self.failure)?;
        self.terminate(IrTerminator::Jump {
            target: header,
            arguments,
            drops: Vec::new(),
        });
        Ok(())
    }

    /// The edge leaving the current block with its contents, to be given its
    /// jump when the join it reaches is formed.
    pub(super) fn edge(&mut self, delivered: Option<IrValueId>) -> Option<Edge> {
        let from = self.current.take()?;
        Some(Edge {
            from,
            state: self.state.clone(),
            delivered,
        })
    }
}

/// Removes every block parameter whose incoming arguments other than itself
/// are one definition, and its arguments, until none is left; every use of a
/// removed parameter then reads that definition. A counted loop's binder
/// keeps its parameter at the loop's header: it holds a value of its own
/// there [STATE-5], also where no backedge returns, and the header's entering
/// edge alone passes the lower endpoint's.
pub(crate) fn remove_parameters_of_one_definition(function: &mut IrFunction) {
    let mut replacement: Vec<Option<IrValueId>> = vec![None; function.values.len()];
    // A chain is at most as long as the table; the bound keeps a cycle of
    // parameters only each other reach from looping here, and the validator
    // then refuses what is left.
    let resolve = |replacement: &[Option<IrValueId>], mut value: IrValueId| {
        for _ in 0..replacement.len() {
            match replacement.get(value.index()) {
                Some(Some(next)) => value = *next,
                _ => break,
            }
        }
        value
    };
    loop {
        let mut incoming: Vec<Vec<Vec<IrValueId>>> = function
            .blocks
            .iter()
            .map(|block| vec![Vec::new(); block.parameters.len()])
            .collect();
        for block in &function.blocks {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &block.terminator
            {
                for (slot, argument) in incoming[target.index()].iter_mut().zip(arguments) {
                    slot.push(resolve(&replacement, *argument));
                }
            }
        }
        let mut keep: Vec<Vec<bool>> = Vec::with_capacity(function.blocks.len());
        let mut removed = false;
        for (index, (block, arguments)) in function.blocks.iter().zip(&incoming).enumerate() {
            let mut kept = Vec::with_capacity(block.parameters.len());
            for (((parameter, _), role), arguments) in block
                .parameters
                .iter()
                .zip(&block.parameter_roles)
                .zip(arguments)
            {
                if function.analysis.counted_binder(index, role) {
                    kept.push(true);
                    continue;
                }
                let mut others = arguments.iter().filter(|argument| *argument != parameter);
                let single = others
                    .next()
                    .copied()
                    .filter(|first| others.all(|other| other == first));
                if let Some(single) = single {
                    replacement[parameter.index()] = Some(single);
                    removed = true;
                    kept.push(false);
                } else {
                    kept.push(true);
                }
            }
            keep.push(kept);
        }
        if !removed {
            break;
        }
        for block in &mut function.blocks {
            if let IrTerminator::Jump {
                target, arguments, ..
            } = &mut block.terminator
            {
                let kept = &keep[target.index()];
                let mut position = 0;
                arguments.retain(|_| {
                    position += 1;
                    kept[position - 1]
                });
            }
        }
        for (block, kept) in function.blocks.iter_mut().zip(&keep) {
            let mut position = 0;
            block.parameters.retain(|_| {
                position += 1;
                kept[position - 1]
            });
            let mut position = 0;
            block.parameter_roles.retain(|_| {
                position += 1;
                kept[position - 1]
            });
        }
    }
    let remap = |value: &mut IrValueId| *value = resolve(&replacement, *value);
    for place in &mut function.analysis.places {
        place.operands_mut().for_each(remap);
    }
    for block in &mut function.blocks {
        for instruction in &mut block.instructions {
            match instruction {
                IrInstruction::Analysis(analysis) => {
                    analysis.operands_mut().into_iter().for_each(remap);
                }
                IrInstruction::Define { operation, .. } => {
                    operation.operands_mut().into_iter().for_each(remap);
                }
                IrInstruction::IndexedMark { .. }
                | IrInstruction::StoreSlice { .. }
                | IrInstruction::Store { .. }
                | IrInstruction::Drops(_) => {}
            }
        }
        match &mut block.terminator {
            IrTerminator::Jump { arguments, .. } => arguments.iter_mut().for_each(remap),
            IrTerminator::Match { scrutinee, .. }
            | IrTerminator::IntegerMatch { scrutinee, .. } => {
                remap(scrutinee);
            }
            IrTerminator::Return { value, .. } => remap(value),
            IrTerminator::Unreachable => {}
        }
    }
}
