//! Statements: each checked statement is one region of the statement tree,
//! built into the current block and the blocks it opens.

use super::super::model::{
    BindingId, CheckedDrop, CheckedEnumType, CheckedExpression, CheckedLoopId,
    CheckedLoopInvariant, CheckedMatchArm, CheckedMatchSelection, CheckedMatchType, CheckedMode,
    CheckedSetTarget, CheckedStatement, CheckedTarget, CheckedType,
};
use super::super::places::{PlaceStep, Places};
use super::super::{CheckedPlaceRoot, SemanticCompilerFailure};
use super::roots::Parts;
use super::{Builder, LoopFrame};
use crate::ir::{
    IrAnalysisInstruction, IrEnumType, IrIntegerMatchTarget, IrMatchTarget, IrNewContent, IrNodeId,
    IrPlaceId, IrProof, IrRegionKind, IrRootKey, IrStep, IrTerminator, IrValueId,
};
use crate::{IrConstant, IrIntegerOperation, IrOperation, IrType, NodePath};

type Built<T> = Result<T, SemanticCompilerFailure>;

/// What a `set` or binding commit records beside its place and value.
#[derive(Clone, Copy, Default)]
struct Commit {
    /// The commit reaches its place in the root's own storage.
    in_place: bool,
    declares: bool,
    displaces_live_value: bool,
    releases_displaced_storage: bool,
    atomic_read_out: bool,
}

/// A match statement's parts, shared by `match`, `if` and value initializers.
struct Branch<'s> {
    node_path: &'s NodePath,
    condition: Option<&'s NodePath>,
    scrutinee: &'s CheckedExpression,
    match_type: CheckedMatchType,
    arms: &'s [CheckedMatchArm],
}

/// A result to define at the join chosen for this lexical block [WAIT-3].
struct Delivery<'s> {
    start: IrValueId,
    /// The call the context runs.
    call: &'s NodePath,
    binding: BindingId,
    ty: CheckedType,
    node: IrNodeId,
    region: crate::IrRegionId,
}

impl Builder<'_> {
    pub(super) fn statements(&mut self, statements: &[CheckedStatement]) -> Built<()> {
        let mut due = std::collections::BTreeMap::<usize, Vec<Delivery<'_>>>::new();
        for (index, statement) in statements.iter().enumerate() {
            if self.current.is_none() {
                return Ok(());
            }
            if let Some(deliveries) = due.remove(&index) {
                self.deliver(deliveries)?;
            }
            let waiting = &self.function.waiting;
            let (node_path, value, binding, drops) = match statement {
                CheckedStatement::Let {
                    node_path,
                    value,
                    binding,
                } => (node_path, value, Some(*binding), &[][..]),
                CheckedStatement::Evaluate { node_path, value } => {
                    (node_path, value, None, &[][..])
                }
                CheckedStatement::DropExpression {
                    node_path,
                    value,
                    drops,
                } => (node_path, value, None, drops.as_slice()),
                _ => {
                    self.statement(statement)?;
                    continue;
                }
            };
            if !waiting.context_starts.contains(node_path) {
                self.statement(statement)?;
                continue;
            }
            let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
            let node = self.node(node_path)?;
            let carrier = self.expression_node(value, node)?;
            let CheckedExpression::UserCall { call: site, .. } = value else {
                return Err(self.failure);
            };
            let call = self.call_parts(value, carrier)?;
            let start = self.value(CheckedType::Unit)?;
            self.emit(
                carrier,
                IrAnalysisInstruction::ContextStart {
                    start,
                    call,
                    bound: binding.is_some(),
                    drops: drops.to_vec(),
                },
            );
            self.offer(node_path)?;
            if let Some(binding) = binding {
                let plan = waiting
                    .context_awaits
                    .iter()
                    .find(|plan| plan.statement == *node_path)
                    .ok_or(self.failure)?;
                due.entry(plan.proof_index(index, statements))
                    .or_default()
                    .push(Delivery {
                        start,
                        call: site,
                        binding,
                        ty: value.ty(),
                        node,
                        region: self.region,
                    });
            } else {
                self.separate_after(site)?;
            }
            self.leave(outer)?;
        }
        if self.current.is_some()
            && let Some(deliveries) = due.remove(&statements.len())
        {
            self.deliver(deliveries)?;
        }
        Ok(())
    }

    fn deliver(&mut self, deliveries: Vec<Delivery<'_>>) -> Built<()> {
        for Delivery {
            start,
            call,
            binding,
            ty,
            node,
            region,
        } in deliveries
        {
            let outer = std::mem::replace(&mut self.region, region);
            let result = self.value(ty)?;
            self.emit(
                node,
                IrAnalysisInstruction::ContextAwait {
                    result,
                    start,
                    statement: node,
                },
            );
            self.separate_after(call)?;
            self.bind(binding, result, node)?;
            self.region = outer;
        }
        Ok(())
    }

    fn statement(&mut self, statement: &CheckedStatement) -> Built<()> {
        match statement {
            CheckedStatement::Let {
                node_path,
                binding,
                value,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                let value = self.expression(value, node)?;
                self.offer(node_path)?;
                self.bind(*binding, value, node)?;
                self.leave(outer)
            }
            CheckedStatement::DestructuringLet {
                node_path,
                bindings,
                covered,
                nominal,
                value,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                let value = self.expression(value, node)?;
                self.offer(node_path)?;
                let mut fields = Vec::with_capacity(bindings.len());
                for (_, ty, ordinal) in bindings {
                    fields.push((*ordinal, self.value(*ty)?));
                }
                self.emit(
                    node,
                    IrAnalysisInstruction::Destructure {
                        value,
                        nominal: *nominal,
                        variant: None,
                        fields: fields.clone(),
                        covered: covered.clone(),
                    },
                );
                for ((binding, _, _), (_, field)) in bindings.iter().zip(fields) {
                    self.bind(*binding, field, node)?;
                }
                self.leave(outer)
            }
            CheckedStatement::PropagateLet {
                node_path,
                binding,
                scrutinee,
                result_nominal,
                return_nominal,
                ok_type,
                error_type,
                error_drops,
                ..
            } => self.propagate(
                node_path,
                *binding,
                scrutinee,
                (*result_nominal, *return_nominal),
                (*ok_type, *error_type),
                error_drops,
            ),
            CheckedStatement::Set {
                node_path,
                target,
                value,
                displaces_live_value,
                releases_displaced_storage,
                atomic_read_out,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                // [SET-1] the right-hand side first, then the target, then
                // the commit.
                let value = self.expression(value, node)?;
                // A storage path is written in place, and so is an element of a
                // run a segment selection formed over one; a binding's fields,
                // and a range a reference holds, are not.
                let in_place = match target {
                    CheckedSetTarget::Place(_) => false,
                    CheckedSetTarget::RangeIndex(element) => element.root.selects_in_storage(),
                    CheckedSetTarget::Storage(_) => true,
                };
                let commit = Commit {
                    in_place,
                    declares: matches!(target, CheckedSetTarget::Place(place) if place.declares),
                    displaces_live_value: *displaces_live_value,
                    releases_displaced_storage: *releases_displaced_storage,
                    atomic_read_out: *atomic_read_out,
                };
                // [SET-1] the place the statement writes, as its target names it.
                let written_places = match target {
                    CheckedSetTarget::Place(place) => self.reached(
                        CheckedPlaceRoot::Binding(place.binding),
                        place.fields.iter().copied().map(PlaceStep::Field),
                    ),
                    CheckedSetTarget::RangeIndex(element) => self.reached(
                        CheckedPlaceRoot::Binding(element.root.binding),
                        element.place_path(),
                    ),
                    CheckedSetTarget::Storage(root) => self.reached(root.root, root.place_path()),
                };
                match target {
                    CheckedSetTarget::Place(place)
                        if place.mode.is_reference() && place.fields.is_empty() =>
                    {
                        self.offer(node_path)?;
                        self.rebind(place.binding, value, node, commit.declares)?;
                    }
                    CheckedSetTarget::Place(place) => {
                        let mut parts = self.binding_parts(place.binding, None)?;
                        parts
                            .steps
                            .extend(place.fields.iter().map(|field| IrStep::Field(*field)));
                        self.offer(node_path)?;
                        self.separate_before(node_path)?;
                        let place = self.place(parts)?;
                        self.write(place, value, node, commit, written_places)?;
                    }
                    CheckedSetTarget::RangeIndex(element) => {
                        let parts = self.range_element_parts(element, node)?;
                        self.offer(node_path)?;
                        self.separate_before(node_path)?;
                        let place = self.place(parts)?;
                        self.write(place, value, node, commit, written_places)?;
                    }
                    CheckedSetTarget::Storage(root) => {
                        let parts = self.container_parts(root, node)?;
                        self.offer(node_path)?;
                        self.separate_before(node_path)?;
                        let place = self.place(parts)?;
                        self.write(place, value, node, commit, written_places)?;
                    }
                }
                self.leave(outer)
            }
            CheckedStatement::Evaluate { node_path, value } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                self.expression(value, node)?;
                self.offer(node_path)?;
                self.leave(outer)
            }
            CheckedStatement::DropExpression {
                node_path,
                value,
                drops,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                let value = self.expression(value, node)?;
                self.offer(node_path)?;
                self.emit(
                    node,
                    IrAnalysisInstruction::Discard {
                        value,
                        drops: drops.clone(),
                    },
                );
                self.leave(outer)
            }
            CheckedStatement::Proof(proof) => {
                let outer = self.enter(IrRegionKind::Statement, Some(&proof.node_path))?;
                let node = self.node(&proof.node_path)?;
                self.offer(&proof.node_path)?;
                self.emit(
                    node,
                    IrAnalysisInstruction::Proof(IrProof::SourceProof(Box::new(proof.clone()))),
                );
                self.leave(outer)
            }
            CheckedStatement::Return {
                node_path,
                value,
                drops,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                let value = self.expression(value, node)?;
                self.offer(node_path)?;
                self.release(drops, node)?;
                self.return_value(value, node);
                self.leave(outer)
            }
            CheckedStatement::Match {
                condition,
                node_path,
                scrutinee,
                match_type,
                arms,
                ..
            } => self.branch(
                &Branch {
                    node_path,
                    condition: condition.as_ref(),
                    scrutinee,
                    match_type: *match_type,
                    arms,
                },
                None,
            ),
            CheckedStatement::ValueMatchLet {
                node_path,
                condition,
                binding,
                result_type,
                scrutinee,
                match_type,
                arms,
                ..
            } => self.branch(
                &Branch {
                    node_path,
                    condition: condition.as_ref(),
                    scrutinee,
                    match_type: *match_type,
                    arms,
                },
                Some((*binding, *result_type)),
            ),
            CheckedStatement::Give {
                node_path,
                value,
                drops,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                let value = self.expression(value, node)?;
                self.offer(node_path)?;
                self.release(drops, node)?;
                if let Some(edge) = self.edge(Some(value)) {
                    self.initializers.last_mut().ok_or(self.failure)?.push(edge);
                }
                self.leave(outer)
            }
            CheckedStatement::Loop {
                id,
                node_path,
                invariants,
                body,
                backedge_drops,
                ..
            } => self.ordinary_loop(*id, node_path, invariants, body, backedge_drops),
            CheckedStatement::CountedRange {
                id,
                node_path,
                binder,
                lower,
                upper,
                invariants,
                body,
                backedge_drops,
            } => self.counted_loop(
                (*id, node_path),
                *binder,
                (lower, upper),
                invariants,
                body,
                backedge_drops,
            ),
            CheckedStatement::Break {
                node_path,
                target,
                drops,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                self.offer(node_path)?;
                self.release(drops, node)?;
                let frame = self.loop_frame(*target)?;
                if let Some(edge) = self.edge(None) {
                    self.loops[frame].breaks.push(edge);
                }
                self.leave(outer)
            }
            CheckedStatement::Continue {
                node_path,
                target,
                drops,
            } => {
                let outer = self.enter(IrRegionKind::Statement, Some(node_path))?;
                let node = self.node(node_path)?;
                self.offer(node_path)?;
                self.release(drops, node)?;
                let frame = self.loop_frame(*target)?;
                self.next_input(self.loops[frame].header, Some(node))?;
                // [FN-1] its next-iteration edge: a counted loop's update,
                // or an ordinary loop's header.
                if self.loops[frame].continues.is_some() {
                    if let Some(edge) = self.edge(None) {
                        self.loops[frame]
                            .continues
                            .as_mut()
                            .ok_or(self.failure)?
                            .push(edge);
                    }
                } else {
                    let (header, carried) =
                        (self.loops[frame].header, self.loops[frame].carried.clone());
                    self.backedge(header, &carried)?;
                }
                self.leave(outer)
            }
            CheckedStatement::Atomic {
                node_path,
                targets,
                guard,
                body,
                fallthrough_drops,
                ..
            } => self.atomic(
                node_path,
                targets,
                guard.as_deref(),
                body,
                fallthrough_drops,
            ),
        }
    }

    /// A new binding takes `value`: a reference variable's path, or an owned
    /// binding's whole storage.
    fn bind(&mut self, binding: BindingId, value: IrValueId, node: IrNodeId) -> Built<()> {
        if self.is_holder(binding) {
            self.rebind(binding, value, node, true)
        } else {
            let parts = self.binding_parts(binding, None)?;
            let root = parts.base;
            self.introduce(root, node);
            let place = self.place(parts)?;
            self.write(
                place,
                value,
                node,
                Commit {
                    declares: true,
                    ..Commit::default()
                },
                Places::default(),
            )
        }
    }

    /// A reference variable takes the path `value`.
    pub(super) fn rebind(
        &mut self,
        binding: BindingId,
        value: IrValueId,
        node: IrNodeId,
        declares: bool,
    ) -> Built<()> {
        let root = self.root(IrRootKey::Holder(binding))?;
        if declares {
            self.introduce(root, node);
        }
        let new_content = self.content_value(root)?;
        self.pass_targets(value, new_content);
        self.emit(
            node,
            IrAnalysisInstruction::Rebind {
                root,
                value,
                new_content,
                declares,
            },
        );
        self.set_content(root, new_content);
        Ok(())
    }

    /// A commit into a place, giving every root it may reach a new content.
    /// `written_places` are what a `set` writes; a binding's own
    /// initialization and a counted loop's update name none.
    fn write(
        &mut self,
        place: IrPlaceId,
        value: IrValueId,
        node: IrNodeId,
        commit: Commit,
        written_places: Places,
    ) -> Built<()> {
        let roots = self.tables.places[place.index()].possible_roots.clone();
        let mut new_contents = Vec::with_capacity(roots.len());
        for root in roots {
            let content = self.content_value(root)?;
            new_contents.push(IrNewContent { root, content });
        }
        self.emit(
            node,
            IrAnalysisInstruction::Write {
                place,
                value,
                in_place: commit.in_place,
                new_contents: new_contents.clone(),
                declares: commit.declares,
                displaces_live_value: commit.displaces_live_value,
                releases_displaced_storage: commit.releases_displaced_storage,
                atomic_read_out: commit.atomic_read_out,
                written_places,
            },
        );
        for write in new_contents {
            self.set_content(write.root, write.content);
        }
        Ok(())
    }

    /// The compiler-derived releases of an edge, each of a binding's place.
    fn release(&mut self, drops: &[CheckedDrop], node: IrNodeId) -> Built<()> {
        for drop in drops {
            let mut parts = self.binding_parts(drop.binding, None)?;
            parts
                .steps
                .extend(drop.fields.iter().map(|field| IrStep::Field(*field)));
            let place = self.place(parts)?;
            self.emit(node, IrAnalysisInstruction::Release { place });
        }
        Ok(())
    }

    /// `let x = e?;` [OP-14]: the `Ok` arm binds the payload, the `Err` arm
    /// returns the error in the function's result nominal.
    fn propagate(
        &mut self,
        node_path: &NodePath,
        binding: BindingId,
        scrutinee: &CheckedExpression,
        (result_nominal, return_nominal): (
            super::super::model::NominalId,
            super::super::model::NominalId,
        ),
        (ok_type, error_type): (CheckedType, CheckedType),
        error_drops: &[CheckedDrop],
    ) -> Built<()> {
        let outer = self.enter(IrRegionKind::Branch, Some(node_path))?;
        let node = self.node(node_path)?;
        let value = self.expression(scrutinee, node)?;
        self.offer(node_path)?;
        let ok = self.new_block()?;
        let err = self.new_block()?;
        self.terminate(IrTerminator::Match {
            scrutinee: value,
            enum_type: IrEnumType::Source(result_nominal),
            targets: vec![
                IrMatchTarget { tag: 0, block: ok },
                IrMatchTarget { tag: 1, block: err },
            ],
        });
        let entering = self.state.clone();
        self.current = Some(err);
        let error = self.value(error_type)?;
        self.emit(
            node,
            IrAnalysisInstruction::Destructure {
                value,
                nominal: result_nominal,
                variant: Some(1),
                fields: vec![(0, error)],
                covered: Vec::new(),
            },
        );
        let returned = self.value(CheckedType::Nominal(return_nominal))?;
        self.emit(
            node,
            IrAnalysisInstruction::Construct {
                result: returned,
                nominal: return_nominal,
                variant: Some(1),
                fields: vec![error],
            },
        );
        self.release(error_drops, node)?;
        self.return_value(returned, node);
        self.current = Some(ok);
        self.state = entering;
        let payload = self.value(ok_type)?;
        self.emit(
            node,
            IrAnalysisInstruction::Destructure {
                value,
                nominal: result_nominal,
                variant: Some(0),
                fields: vec![(0, payload)],
                covered: Vec::new(),
            },
        );
        self.bind(binding, payload, node)?;
        self.leave(outer)
    }

    /// A `match`, an `if`, or a value initializer: the scrutinee, one block
    /// per arm, and the join of the arms that reach the end, or of the
    /// values the initializer's arms give.
    fn branch(
        &mut self,
        branch: &Branch<'_>,
        initializer: Option<(BindingId, CheckedType)>,
    ) -> Built<()> {
        let kind = match initializer {
            Some((binding, _)) => IrRegionKind::Initializer(binding),
            None => IrRegionKind::Branch,
        };
        let outer = self.enter(kind, Some(branch.node_path))?;
        let node = self.node(branch.node_path)?;
        let borrowed = branch
            .arms
            .iter()
            .flat_map(|arm| &arm.binders)
            .any(|binder| binder.mode != CheckedMode::Own);
        // A match on a reference reads its referent's tag, and one whose
        // binders borrow its scrutinee starts their paths at the
        // scrutinee's place: each reads the scrutinee in place.
        let place = match self.scrutinee_referent(branch.scrutinee, node)? {
            Some(parts) => Some(parts),
            None if borrowed => self.expression_parts(branch.scrutinee, node)?,
            None => None,
        };
        let scrutinee = match &place {
            Some(parts) => {
                let ty = branch.scrutinee.ty();
                self.read(parts.clone(), ty, node, true)?
            }
            None => self.expression(branch.scrutinee, node)?,
        };
        if let Some(condition) = branch.condition {
            self.offer(condition)?;
        }
        self.offer(branch.node_path)?;
        let mut blocks = Vec::with_capacity(branch.arms.len());
        for _ in branch.arms {
            blocks.push(self.new_block()?);
        }
        let terminator = match branch.match_type {
            CheckedMatchType::Enum(enum_type) => IrTerminator::Match {
                scrutinee,
                enum_type: match enum_type {
                    CheckedEnumType::Bool => IrEnumType::Bool,
                    CheckedEnumType::Nominal(nominal) => IrEnumType::Source(nominal),
                },
                targets: branch
                    .arms
                    .iter()
                    .zip(&blocks)
                    .map(|(arm, block)| match arm.selection {
                        CheckedMatchSelection::Variant(tag) => {
                            Ok(IrMatchTarget { tag, block: *block })
                        }
                        CheckedMatchSelection::Integer(_) | CheckedMatchSelection::Else => {
                            Err(self.failure)
                        }
                    })
                    .collect::<Built<Vec<_>>>()?,
            },
            CheckedMatchType::Integer(_) => {
                let mut targets = Vec::new();
                let mut default = None;
                for (arm, block) in branch.arms.iter().zip(&blocks) {
                    match arm.selection {
                        CheckedMatchSelection::Integer(value) => {
                            targets.push(IrIntegerMatchTarget {
                                value,
                                block: *block,
                            })
                        }
                        CheckedMatchSelection::Else => default = Some(*block),
                        CheckedMatchSelection::Variant(_) => return Err(self.failure),
                    }
                }
                IrTerminator::IntegerMatch {
                    scrutinee,
                    targets,
                    default,
                }
            }
        };
        self.terminate(terminator);
        let entering = self.state.clone();
        if initializer.is_some() {
            self.initializers.push(Vec::new());
        }
        let nominal = match branch.match_type {
            CheckedMatchType::Enum(CheckedEnumType::Nominal(nominal)) => Some(nominal),
            CheckedMatchType::Enum(CheckedEnumType::Bool) | CheckedMatchType::Integer(_) => None,
        };
        let mut edges = Vec::new();
        for (arm, block) in branch.arms.iter().zip(blocks) {
            self.current = Some(block);
            self.state = entering.clone();
            let arm_outer = self.enter(IrRegionKind::Arm, Some(&arm.node_path))?;
            let arm_node = self.node(&arm.node_path)?;
            if !arm.covered.is_empty() {
                self.emit(
                    arm_node,
                    IrAnalysisInstruction::Discard {
                        value: scrutinee,
                        drops: arm.covered.clone(),
                    },
                );
            }
            let tag = match arm.selection {
                CheckedMatchSelection::Variant(tag) => Some(tag),
                CheckedMatchSelection::Integer(_) | CheckedMatchSelection::Else => None,
            };
            for binder in &arm.binders {
                let binder_node = self.node(&binder.node_path)?;
                let (nominal, tag) = nominal.zip(tag).ok_or(self.failure)?;
                match (&place, binder.mode) {
                    (Some(parts), mode) if mode != CheckedMode::Own => {
                        let parts = parts.clone().with(IrStep::Payload {
                            variant: tag,
                            field: binder.field,
                        });
                        // The dispatch read the whole scrutinee.
                        let path = self.borrow(
                            parts,
                            binder.ty,
                            binder_node,
                            true,
                            mode,
                            false,
                            None,
                            Places::default(),
                        )?;
                        self.bind(binder.binding, path, binder_node)?;
                    }
                    _ => {
                        let field = self.value(binder.ty)?;
                        self.emit(
                            binder_node,
                            IrAnalysisInstruction::Destructure {
                                value: scrutinee,
                                nominal,
                                variant: Some(tag),
                                fields: vec![(binder.field, field)],
                                covered: Vec::new(),
                            },
                        );
                        self.bind(binder.binding, field, binder_node)?;
                    }
                }
            }
            self.statements(&arm.body)?;
            if self.current.is_some() {
                self.release(&arm.fallthrough_drops, arm_node)?;
                edges.extend(self.edge(None));
            }
            self.leave(arm_outer)?;
        }
        match initializer {
            Some((binding, result_type)) => {
                let gives = self.initializers.pop().ok_or(self.failure)?;
                edges.extend(gives);
                if let Some(delivered) = self.join(edges, Some(result_type))? {
                    self.bind(binding, delivered, node)?;
                }
            }
            None => {
                self.join(edges, None)?;
            }
        }
        self.leave(outer)
    }

    /// The invariants a loop owes at its header.
    fn loop_invariants(
        &mut self,
        loop_id: CheckedLoopId,
        invariants: &[CheckedLoopInvariant],
    ) -> Built<()> {
        for (ordinal, invariant) in invariants.iter().enumerate() {
            let site = &invariant.node;
            let node = self.node(site)?;
            self.offer(site)?;
            let ordinal = u32::try_from(ordinal).map_err(|_| self.failure)?;
            self.emit(
                node,
                IrAnalysisInstruction::Proof(IrProof::LoopInvariant { loop_id, ordinal }),
            );
        }
        Ok(())
    }

    fn next_input(&mut self, header: crate::IrBlockId, site: Option<IrNodeId>) -> Built<()> {
        let block = self.current.ok_or(self.failure)?;
        let inputs = self.tables.loops.get_mut(&header.0).ok_or(self.failure)?;
        inputs.next.push((block, site));
        Ok(())
    }

    fn ordinary_loop(
        &mut self,
        id: CheckedLoopId,
        node_path: &NodePath,
        invariants: &[CheckedLoopInvariant],
        body: &[CheckedStatement],
        backedge_drops: &[CheckedDrop],
    ) -> Built<()> {
        let outer = self.enter(IrRegionKind::Loop(id), Some(node_path))?;
        let node = self.node(node_path)?;
        self.offer(node_path)?;
        let (header, carried) = self.loop_header(body, id, None)?;
        self.loop_invariants(id, invariants)?;
        self.loops.push(LoopFrame {
            id,
            header,
            carried: carried.clone(),
            breaks: Vec::new(),
            continues: None,
        });
        self.statements(body)?;
        if self.current.is_some() {
            self.release(backedge_drops, node)?;
            self.next_input(header, None)?;
            self.backedge(header, &carried)?;
        }
        let frame = self.loops.pop().ok_or(self.failure)?;
        self.join(frame.breaks, None)?;
        self.leave(outer)
    }

    /// A counted loop: its endpoints once, its binder from the lower one,
    /// the header's test against the upper one, and the step at each
    /// backedge.
    fn counted_loop(
        &mut self,
        (id, node_path): (CheckedLoopId, &NodePath),
        binder: BindingId,
        (lower, upper): (&CheckedExpression, &CheckedExpression),
        invariants: &[CheckedLoopInvariant],
        body: &[CheckedStatement],
        backedge_drops: &[CheckedDrop],
    ) -> Built<()> {
        let outer = self.enter(IrRegionKind::CountedLoop(id), Some(node_path))?;
        let node = self.node(node_path)?;
        let lower = self.expression(lower, node)?;
        let upper = self.expression(upper, node)?;
        self.offer(node_path)?;
        let counter = self.binder_type(binder)?;
        self.bind(binder, lower, node)?;
        let (header, carried) = self.loop_header(body, id, Some(binder))?;
        self.loop_invariants(id, invariants)?;
        let binder_place = self.binding_parts(binder, None)?;
        let current = self.read(binder_place.clone(), counter, node, false)?;
        let operand_type = IrType::Checked(self.checked_type(counter)?);
        let test = self.value(CheckedType::Bool)?;
        self.define(
            node,
            test,
            IrOperation::Integer {
                operation: IrIntegerOperation::Less,
                operand_type,
                arguments: vec![current, upper],
            },
        );
        let body_block = self.new_block()?;
        let exit = self.new_block()?;
        self.terminate(IrTerminator::Match {
            scrutinee: test,
            enum_type: IrEnumType::Bool,
            targets: vec![
                IrMatchTarget {
                    tag: 0,
                    block: exit,
                },
                IrMatchTarget {
                    tag: 1,
                    block: body_block,
                },
            ],
        });
        let at_header = self.state.clone();
        self.current = Some(body_block);
        self.loops.push(LoopFrame {
            id,
            header,
            carried: carried.clone(),
            breaks: Vec::new(),
            continues: Some(Vec::new()),
        });
        self.statements(body)?;
        // [FN-1] the body's fallthrough, after its cleanup, and each
        // `continue` to this loop, after its own, meet at the binder's
        // update, which alone returns to the header.
        let mut updates = Vec::new();
        if self.current.is_some() {
            self.release(backedge_drops, node)?;
            self.next_input(header, None)?;
            updates.extend(self.edge(None));
        }
        let frame = self.loops.pop().ok_or(self.failure)?;
        updates.extend(frame.continues.ok_or(self.failure)?);
        self.join(updates, None)?;
        if self.current.is_some() {
            let current = self.read(binder_place.clone(), counter, node, false)?;
            let one = self.value(counter)?;
            let bits = 1;
            let ty = operand_type;
            self.define(
                node,
                one,
                IrOperation::Constant(IrConstant::Integer { ty, bits }),
            );
            let next = self.value(counter)?;
            self.define(
                node,
                next,
                IrOperation::Integer {
                    operation: IrIntegerOperation::AddWrap,
                    operand_type,
                    arguments: vec![current, one],
                },
            );
            let place = self.place(binder_place)?;
            self.write(place, next, node, Commit::default(), Places::default())?;
            self.backedge(header, &carried)?;
        }
        let mut edges = vec![super::Edge {
            from: exit,
            state: at_header,
            delivered: None,
        }];
        edges.extend(frame.breaks);
        self.join(edges, None)?;
        self.leave(outer)
    }

    fn binder_type(&self, binder: BindingId) -> Built<CheckedType> {
        self.binding_types
            .get(binder.0 as usize)
            .copied()
            .flatten()
            .ok_or(self.failure)
    }

    /// An atomic statement: each target's state held, the guard awaited,
    /// then the body [SHARE-2, SHARE-3]. A target's state is storage of its
    /// own, as a reference parameter's referent is, and its binding a
    /// reference to the whole of it: the hold gives that storage its content,
    /// and the binding takes the path that names it.
    fn atomic(
        &mut self,
        node_path: &NodePath,
        targets: &[CheckedTarget],
        guard: Option<&CheckedExpression>,
        body: &[CheckedStatement],
        fallthrough_drops: &[CheckedDrop],
    ) -> Built<()> {
        let outer = self.enter(IrRegionKind::Atomic, Some(node_path))?;
        let node = self.node(node_path)?;
        for (ordinal, target) in targets.iter().enumerate() {
            let target_node = self.node(&target.node_path)?;
            let handle = self.expression(&target.handle, target_node)?;
            self.offer(&target.node_path)?;
            let root = self.root(IrRootKey::Storage(CheckedPlaceRoot::Binding(
                target.binding,
            )))?;
            self.introduce(root, target_node);
            let new_content = self.content_value(root)?;
            self.emit(
                target_node,
                IrAnalysisInstruction::Hold {
                    root,
                    handle,
                    new_content,
                    target: u32::try_from(ordinal).map_err(|_| self.failure)?,
                    kept_by_place: target.kept_by_place,
                },
            );
            self.set_content(root, new_content);
            let state = self.borrow(
                Parts {
                    base: root,
                    steps: Vec::new(),
                    possible: vec![root],
                },
                target.state,
                target_node,
                false,
                CheckedMode::Reference,
                false,
                None,
                Places::default(),
            )?;
            let reached = self.held_roots(target.binding)?;
            self.targets.insert(state, reached);
            self.rebind(target.binding, state, target_node, true)?;
        }
        if let Some(guard) = guard {
            let guard = self.expression(guard, node)?;
            self.emit(node, IrAnalysisInstruction::Await { guard });
        }
        self.statements(body)?;
        if self.current.is_some() {
            self.offer(node_path)?;
            self.release(fallthrough_drops, node)?;
        }
        self.leave(outer)
    }
}
