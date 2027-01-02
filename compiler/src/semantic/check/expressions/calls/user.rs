use crate::semantic::check::CheckContext;
use crate::semantic::check::FunctionContext;
use crate::semantic::check::{DeclarationInventory, TypeContext};
use std::collections::HashMap;

use crate::syntax::NodeId;
use crate::{
    DeclarationClass, DeclarationId, LexicalUseRole, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticRule,
};

use super::super::super::super::SemanticUnsupported;
use super::super::super::super::goal::{
    EvaluatedValueOccurrence, GoalDatum, GoalExpression, GoalOperation, GoalProjection,
};
use super::super::super::super::model::{
    BindingId, CheckedCallAccess, CheckedCallContract, CheckedEffectStep, CheckedEffects,
    CheckedExpression, CheckedMode, CheckedNominalKind, CheckedReferenceEvent, CheckedStatePath,
    CheckedType,
};
use super::super::super::super::place_graph::Side;
use super::super::super::super::places::compare::{
    Comparison, Known, Meeting, separable_by_position,
};
use super::super::super::super::places::{
    CaptureId, CapturedTerm, CapturedValue, Listing, PlaceRoot, PlaceStep, Places, ResolvedPlace,
    WindowPart, overlaps_at_every_position,
};
use super::super::super::boundary_names::{BoundaryNames, Naming};
use super::super::super::contract_reads::{ContractReadStep, position_goal, row_call_steps};
use super::super::super::generics::{
    GenericArgument, GenericParameterKey, HEAP_ALLOCATING_PRELUDE_FUNCTIONS,
};
use super::super::super::references::InvalidationEvent;
use super::super::super::separations::{
    ComparedEntry, EventSite, OpenPairs, OpenRule, call_comparison,
};
use super::super::super::write_admission::WriteAdmission;
use super::super::super::{
    AccessRole, CheckStop, Checker, EffectSet, FunctionSignature, LocalBinding, ParameterSignature,
    TypedExpression,
};

/// What one entry of a call's substituted row does at its place.
#[derive(Clone)]
enum EntryAccess {
    Read,
    /// A declared write of a reference parameter, with the admission of the
    /// argument it goes through.
    Write(WriteAdmission),
    /// The consuming contribution of a by-value argument. Unlike a declared
    /// content write, a move also invalidates a reference naming the
    /// argument's exact path [REF-2].
    Consume,
}

impl EntryAccess {
    /// Whether this entry writes, replaces, moves out of, or frees the
    /// storage at its path and everything below it [EFF-1].
    fn writes(&self) -> bool {
        !matches!(self, Self::Read)
    }
}

/// One entry of a call's substituted effect row [EFF-5].
///
/// Each declared `effect_path` rooted at reference parameter i takes actual
/// argument i's path, and each IDENT index or range endpoint takes the value
/// its own argument supplies. A by-value argument contributes a consumption
/// (`move`) or a read (copy) of its own place to the same comparison, which
/// is why an entry carries a resolved place and a category and nothing about
/// how it was spelled.
#[derive(Clone)]
struct SubstitutedEntry {
    /// The entry in the call's own terms, for the judgments a proof answers.
    stated: CheckedCallAccess,
    /// A proof-only contract observation; compared only across arguments.
    contract_read: bool,
    /// Key bytes named by a reference that [REF-2] judges after an update's
    /// take of its target [OP-12]: not compared with that take again.
    after_take: bool,
    /// The stop of a contract read whose place ends above a position the
    /// footprint cannot state.
    stop: Option<SemanticUnsupported>,
    /// A key set the argument's reference depends on [SHARE-2], compared
    /// with every effect of the call, the argument's own included [EFF-5].
    key_set: bool,
    contract_indices: Vec<(CapturedValue, GoalExpression)>,
    /// Every place the entry may name: each path of the actual, whose steps
    /// the caller formed, with the declared row's own steps supplied below
    /// it. Those take the values other arguments supply and are bounded by
    /// no obligation at the call [EFF-5, WIN-2].
    place: Places,
    access: EntryAccess,
    /// The argument ordinal this entry came from, so the pairwise comparison
    /// can attribute an entry to the parameter that supplied it.
    argument: usize,
    /// The declared effect (or by-value contribution) that produced this
    /// entry. Distinct effects still compare when they came through the same
    /// actual argument, and the places one entry may name are alternatives
    /// that never conflict with each other [EFF-5].
    origin: usize,
}

impl SubstitutedEntry {
    /// Whether this is compared only with what other arguments supply [EFF-5]:
    /// a contract read, a borrow's offset reads or a by-value argument's key bytes.
    fn across_arguments(&self) -> bool {
        self.contract_read
            || matches!(
                self.stated,
                CheckedCallAccess::Offsets { .. } | CheckedCallAccess::KeyBytes { .. }
            )
    }

    /// Whether this is the first argument's move out of its own place, which
    /// takes the target of an in-place update [OP-12].
    fn takes_the_target(&self) -> bool {
        self.argument == 0 && matches!(self.access, EntryAccess::Consume)
    }
}

/// An argument's position in its call.
fn parameter_position(argument: usize) -> Result<u32, CheckStop> {
    u32::try_from(argument).map_err(|_| SemanticCompilerFailure::CounterOverflow.into())
}

/// A bound call's row and contract come from the same instantiated formal.
/// Direct calls carry neither override.
struct FormalCallBoundary {
    effects: CheckedEffects,
    contract: CheckedCallContract,
}

/// [WAIT-1, DIAG-1] the repair for a waiting call in a function that does
/// not wait. Declaring the enclosing function `waits` admits the call; every
/// caller of that function then meets the same rule, up to a waiting entry.
pub(in crate::semantic::check) const WAIT1_DECLARE_THE_CALLER_WAITING: &str = "write `waits` after the enclosing function's effect row, so the call stands in a waiting function; each caller of that function then waits in turn, up to an entry that waits";

impl<'unit> Checker<'_, 'unit> {
    /// [TYPE-5, REF-4] an array reference and a range reference are distinct
    /// kinds. Suggest re-slicing only when the array's element type is the
    /// requested range element type; another mismatch keeps its own payload.
    fn array_range_argument_repair(
        &self,
        atom: NodeId,
        parameter: &ParameterSignature,
        argument: &TypedExpression,
    ) -> Result<Option<String>, CheckStop> {
        if parameter.mode != CheckedMode::Range || argument.mode.is_range() {
            return Ok(None);
        }
        let element = match argument.expression.ty() {
            CheckedType::Array { element, .. } | CheckedType::Buffer { element } => element,
            _ => return Ok(None),
        };
        if self.types.element_type(element)? != parameter.ty {
            return Ok(None);
        }
        let tree = &self.types.declarations.tree;
        if tree.has_fixed(atom, crate::syntax::terminal::FixedTerminal::Move)? {
            return Ok(None);
        }
        let (place, borrowed) = match tree.first_child_with(atom, Production::BorrowExpr)? {
            Some(borrow) => (tree.first_child_with(borrow, Production::Place)?, true),
            None => (tree.first_child_with(atom, Production::Place)?, false),
        };
        let Some(place) = place else {
            return Ok(None);
        };
        let written = tree.source_spelling(place)?;
        let place = if !borrowed && argument.mode == CheckedMode::Reference {
            format!("{written}^")
        } else {
            written
        };
        Ok(Some(
            super::super::super::repairs::writer_references::array_range_argument(&place),
        ))
    }

    pub(super) fn check_user_call(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        declaration: DeclarationId,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        // [OP-10, OP-11, OP-14] a window operation, `swap` and `free_empty`
        // write no type arguments at a call: the operand supplies every type
        // parameter, so the instance is selected from the operand's own type
        // here instead of from a written argument list [FN-2].
        let target = match self.operand_directed_function_for_call(
            check_context,
            node,
            declaration,
            bindings,
        )? {
            Some(target) => target,
            None => self.concrete_function_for_call(
                check_context,
                node,
                declaration,
                &function.substitution,
            )?,
        };
        let signature = self
            .types
            .signatures
            .get(target.0 as usize)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        self.check_selected_user_call(context, node, &signature, None, bindings, loop_depth)
    }

    pub(in crate::semantic::check) fn check_behavior_call(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        key: crate::semantic::check::generics::GenericParameterKey,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let argument = function
            .substitution
            .function_argument(key)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let target = self.types.function_argument_instance(argument)?;
        let actual = self
            .types
            .signatures
            .get(target.0 as usize)
            .cloned()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let formal = self.formal_signature(check_context, key, &function.substitution, target)?;
        let binding_site = self
            .types
            .behavior_binding_site(node, key, &function.substitution)?;
        let (effective, formal_effects, formal_contract) =
            self.behavior_call_signature(check_context, binding_site, &formal, &actual)?;
        self.check_selected_user_call(
            context,
            node,
            &effective,
            Some(FormalCallBoundary {
                effects: formal_effects,
                contract: formal_contract,
            }),
            bindings,
            loop_depth,
        )
    }

    fn check_selected_user_call(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        signature: &FunctionSignature,
        formal: Option<FormalCallBoundary>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
        loop_depth: usize,
    ) -> Result<TypedExpression, CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        // [WAIT-1] a waiting call stands only in the body of a waiting
        // function, so every function that does not wait is wait-free and
        // compute overlap never contains a wait [PAR-1, PAR-2].
        if signature.waits && !function.waits {
            return self.types.declarations.issue_node(
                SemanticRule::Wait1,
                node,
                SemanticIssueKind::WaitingCallOutsideWaitingFunction {
                    callee: self.types.render_called_function(signature, node)?,
                    context: "a function that does not wait",
                    mechanical_fix: WAIT1_DECLARE_THE_CALLER_WAITING,
                },
            );
        }
        // [SHARE-2] an atomic statement's guard and block contain no waiting
        // call, so the object is never held while its context waits.
        if signature.waits && self.body.atomic_depth > 0 {
            return self.types.declarations.issue_node(
                SemanticRule::Share2,
                node,
                SemanticIssueKind::WaitInsideAtomic {
                    construct: "a waiting call",
                    mechanical_fix: super::super::super::control::SHARE2_WAIT_OUTSIDE_THE_BLOCK,
                },
            );
        }
        if signature.waits {
            let call = self.types.declarations.tree.path(node)?.clone();
            self.body.waiting.calls.push(call);
            if self.types.declarations.is_spawn(node)? {
                self.check_spawn(check_context, node, signature)?;
            }
        }
        if !signature.repeatable {
            self.check_unrepeatable_call(node, signature, function)?;
        }
        let target = signature.id;
        let fields = if let Some(list) = self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::FieldinitList)?
        {
            self.types
                .declarations
                .tree
                .children_with(list, Production::Fieldinit)?
        } else {
            Vec::new()
        };
        if self
            .types
            .declarations
            .tree
            .first_child_with(node, Production::AtomList)?
            .is_some()
            || fields.len() != signature.parameters.len()
        {
            return self.types.declarations.issue_node(
                SemanticRule::Gram8,
                node,
                self.invalid_named_arguments(signature, node)?,
            );
        }
        let mut arguments = Vec::with_capacity(fields.len());
        let mut argument_nodes = Vec::with_capacity(fields.len());
        let mut argument_atoms = Vec::with_capacity(fields.len());
        let mut goal_arguments = Vec::with_capacity(fields.len());
        // [EFF-5] each actual's resolved path set, in parameter order. The set
        // has more than one member only where the actual is a reference a
        // control-flow join gave more than one path [REF-1]; every check must
        // then hold for every member.
        let mut actual_paths: Vec<Places> = Vec::with_capacity(fields.len());
        // [SHARE-2] the key sets each actual reference depends on, in
        // parameter order.
        let mut actual_anchors: Vec<Places> = Vec::with_capacity(fields.len());
        // [TYPE-2] the admission of the paths a written reference argument may
        // name, in parameter order; none for an argument the callee only reads
        // or takes by value.
        let mut actual_admissions: Vec<Option<WriteAdmission>> = Vec::with_capacity(fields.len());
        let mut actual_captures = Vec::with_capacity(fields.len());
        let mut actual_keys = Vec::with_capacity(fields.len());
        let mut borrow_offsets = Vec::new();
        let mut actual_modes = Vec::with_capacity(fields.len());
        let call = self.types.declarations.tree.path(node)?.clone();
        self.prepare_atomic_update_call(&call, signature)?;
        let mut effects = EffectSet::NONE;
        for (ordinal, (field, parameter)) in
            fields.into_iter().zip(&signature.parameters).enumerate()
        {
            if self.types.declarations.identifier(field)? != parameter.name {
                return self.types.declarations.issue_node(
                    SemanticRule::Gram8,
                    node,
                    self.invalid_named_arguments(signature, node)?,
                );
            }
            let atom = self
                .types
                .declarations
                .tree
                .first_child_with(field, Production::Atom)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            self.body.enter_atomic_update_argument(&call, ordinal);
            let mut argument =
                self.check_call_argument_atom(context, atom, bindings, loop_depth)?;
            self.reject_failed_atomic_update_argument(atom)?;
            // [CONST-2, OWN-11, TYPE-2] every possible origin of a written
            // reference argument must be writable. The checked argument
            // retains those paths through aliases and control-flow joins.
            let admission = if parameter.mode.is_reference()
                && signature
                    .declared_effects
                    .writes
                    .iter()
                    .any(|entry| entry.root == parameter.declaration)
            {
                self.types.check_written_reference_argument(
                    check_context,
                    atom,
                    &argument,
                    bindings,
                )?
            } else {
                // A reference formed for a callee that writes nothing
                // through it only reads: a map's entry it names is looked up
                // and never made, so the call may run beside other readers
                // of the map [SHARE-2, PAR-1].
                if let CheckedExpression::BorrowAddressed { writable, .. }
                | CheckedExpression::BorrowRangeIndex { writable, .. } = &mut argument.expression
                {
                    *writable = false;
                }
                None
            };
            // [TYPE-8] `&[T]` is a kind, so a checked range value carries the
            // element type T beside its `Range` mode. Comparing that element
            // against a parameter's type before the kind would report `u8`
            // where the source wrote `&[u8]`, and it would let a `&[T]` at an
            // `own T` parameter fall into the [TYPE-7] implicit read below,
            // whose `p^` fix is wrong here: `^` of a range names
            // the whole run [TYPE-7, REF-4], never one element. Disagreement
            // about the range kind itself is therefore judged first, and it
            // is [TYPE-5]'s ordinary argument mismatch.
            {
                if (argument.mode.is_range() || parameter.mode.is_range())
                    && argument.mode != parameter.mode
                {
                    return self.types.declarations.issue_node(
                        SemanticRule::Type5,
                        atom,
                        SemanticIssueKind::TypeMismatch {
                            expected: self
                                .types
                                .checked_value_name(parameter.mode, parameter.ty)?,
                            found: self
                                .types
                                .checked_value_name(argument.mode, argument.expression.ty())?,
                            mechanical_fix: self
                                .array_range_argument_repair(atom, parameter, &argument)?,
                        },
                    );
                }
            }
            if argument.expression.ty() != parameter.ty {
                return self.types.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        self.types.checked_type_name(parameter.ty)?,
                        self.types.checked_type_name(argument.expression.ty())?,
                    ),
                );
            }
            if argument.mode != parameter.mode {
                // [TYPE-7] a reference binding used where a value of its
                // referent type is expected is a hard error with a repair.
                // The operand mode is
                // what says which of the two refusals this is: a reference
                // standing in an `own` position is the implicit read the rule
                // refuses, and every other disagreement is [TYPE-5]'s.
                if argument.mode.is_reference()
                    && !self.types.declarations.is_no_implicit_read(&argument)
                    && parameter.mode == super::super::super::super::model::CheckedMode::Own
                {
                    return self.types.declarations.issue_node(
                        SemanticRule::Type7,
                        atom,
                        SemanticIssueKind::MissingDereference {
                            mechanical_fix: match &argument.expression {
                                CheckedExpression::Binding { binding, .. } => {
                                    match bindings.values().find(|local| local.binding == *binding)
                                    {
                                        Some(local) => self.reference_payload_repair(
                                            check_context,
                                            local,
                                            &self.types.declarations.tree.source_spelling(atom)?,
                                        )?,
                                        None => "write `p^`".to_owned(),
                                    }
                                }
                                _ => "write `p^`".to_owned(),
                            },
                        },
                    );
                }
                return self.types.declarations.issue_node(
                    SemanticRule::Type5,
                    atom,
                    SemanticIssueKind::type_mismatch(
                        self.types
                            .checked_value_name(parameter.mode, parameter.ty)?,
                        self.types
                            .checked_value_name(argument.mode, argument.expression.ty())?,
                    ),
                );
            }
            // [REF-2] a reference handed to a call must be valid at the call.
            if let Some(reference) = &argument.reference
                && !reference.is_valid()
            {
                return self.types.declarations.issue_node(
                    SemanticRule::Ref2,
                    atom,
                    SemanticIssueKind::InvalidReferenceUse {
                        binder: parameter.name.clone(),
                        event: match &reference.validity {
                            super::super::super::references::ReferenceValidity::Invalid(event) => {
                                event.phrase()
                            }
                            super::super::super::references::ReferenceValidity::Valid => "",
                        },
                        mechanical_fix: super::super::super::references::REF2_FORM_AGAIN.to_owned(),
                    },
                );
            }
            let paths = argument
                .reference
                .as_ref()
                .map(|reference| reference.paths.clone())
                .unwrap_or_else(|| {
                    Places::join(
                        argument
                            .accesses
                            .iter()
                            .filter(|access| access.role != AccessRole::KeyBytes)
                            .map(|access| access.place.clone()),
                    )
                });
            // [EFF-5] clause 2: a by-value argument also reads every place
            // its offsets read, and a map's subscript reads its key's bytes
            // [OP-4, SHARE-2].
            actual_keys.push(Places::join(
                argument
                    .accesses
                    .iter()
                    .filter(|access| {
                        parameter.mode == CheckedMode::Own && access.role == AccessRole::KeyBytes
                    })
                    .map(|access| access.place.clone()),
            ));
            if parameter.mode.is_reference()
                && self
                    .types
                    .declarations
                    .tree
                    .first_child_with(atom, Production::BorrowExpr)?
                    .is_some()
            {
                let offsets = argument
                    .accesses
                    .iter()
                    .filter(|access| access.role == AccessRole::Operand && !access.place.is_empty())
                    .map(|access| access.place.clone())
                    .collect::<Vec<_>>();
                if !offsets.is_empty() {
                    borrow_offsets.push((ordinal, offsets));
                }
            }
            if ordinal == 0 {
                self.note_update_take(&call, &argument.accesses, bindings)?;
            } else {
                self.note_update_formed_references(parameter_position(ordinal)?, atom, &argument)?;
            }
            let ordinal_index =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            goal_arguments.push(self.types.call_goal_argument(
                check_context,
                function.id,
                &call,
                ordinal_index,
                atom,
                parameter.mode,
                parameter.ty,
                &argument,
                paths.single().as_ref(),
                bindings,
                self.body.exactness(),
            )?);
            argument_nodes.push(self.types.declarations.tree.path(atom)?.clone());
            argument_atoms.push(atom);

            actual_paths.push(paths);
            actual_anchors.push(
                argument
                    .reference
                    .as_ref()
                    .map(|reference| reference.anchors.clone())
                    .unwrap_or_default(),
            );
            actual_admissions.push(admission);
            if let Ok(spelling) = self.types.declarations.tree.source_spelling(atom) {
                self.types.source_spellings.insert(atom, spelling);
            }
            actual_captures.push(
                self.body.note_capture(
                    self.captured_of(atom, &argument.expression)
                        .with_source(atom),
                    bindings,
                ),
            );
            actual_modes.push(parameter.mode);
            effects = effects.union(argument.effects);
            arguments.push(argument.expression);
        }
        // [TYPE-9, FN-2] judge operand-supplied arguments at the complete
        // call, before OP-11's copy refusal. Use the executable actual's
        // type parameter identities, never the bound formal's node.
        let actual_substitution = self.types.signatures[target.0 as usize]
            .substitution
            .clone();
        for (key, argument) in actual_substitution.entries() {
            if let (GenericParameterKey::Source(parameter), GenericArgument::Type(ty)) =
                (key, argument)
            {
                self.check_type_parameter_placement(node, *parameter, *ty, &function.substitution)?;
            }
        }
        // [STOR-8] a unit carrying the no-heap declaration cannot call an
        // allocating prelude row; [OP-11] refuses a `swap` over a copy place.
        self.types
            .reject_allocating_call_under_no_heap(node, signature)?;
        self.types
            .reject_swap_over_copy(check_context, node, signature)?;
        // Both forms share the same activation-replacement conditions. A
        // source marker requires them; an ordinary call merely opts out when
        // they fail. Bound calls are not direct self calls even when their
        // concrete target happens to be this function. The return checker
        // completes this selection after deriving the remaining releases.
        let tail_transfer = formal.is_none()
            && target == function.id
            && self.types.declarations.is_sole_return_call(node)?
            && self.check_self_tail_arguments(
                node,
                function,
                bindings,
                &actual_paths,
                &actual_anchors,
                &actual_modes,
            )?;
        // [EFF-5, EFF-2] Substitute the row for both call comparison and
        // projection onto the caller's row.
        // [EFF-3] a call inherits its callee's allocation fact.
        if signature.declared_effects.allocates {
            effects.add_allocation();
        }
        let substituted = self.types.substitute_call_row(
            check_context,
            signature,
            &actual_paths,
            &actual_admissions,
            &actual_captures,
            &actual_modes,
        )?;
        // [OP-12] precedes [EFF-5] here: an atomic update's own refusal is
        // about the callee's row reaching the updated place, and the target
        // argument's own by-value contribution is exactly the overlap
        // [EFF-5] would otherwise report against that row.
        if let Some(first) = argument_atoms.first() {
            self.check_atomic_update_row(node, *first, &substituted, bindings)?;
        }
        let after_take = self.judge_update_reference_uses(&call, bindings)?;
        // [OP-11] an exchange's two arguments may name one place and it has no
        // body that relies on what its contract reads, so it compares none.
        let contract_reads = if Checker::is_swap_row(signature) {
            Vec::new()
        } else {
            self.contract_read_footprint(check_context, signature)?
        };
        let mut compared = Vec::new();
        let origin_start = substituted
            .iter()
            .map(|entry| entry.origin)
            .max()
            .map_or(Some(0), |origin| origin.checked_add(1))
            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        // Compare a borrow's evaluated offsets as reads. Put them before the
        // row so the exchange exception can apply only to its two targets.
        for (argument, offsets) in borrow_offsets {
            let offsets_checked_after_take = offsets.iter().all(|read| {
                after_take.iter().any(|checked| {
                    checked == read || (read.single().is_some() && checked.contains(read))
                })
            });
            compared.push(SubstitutedEntry {
                stated: CheckedCallAccess::Offsets {
                    argument: parameter_position(argument)?,
                },
                after_take: offsets_checked_after_take,
                contract_read: false,
                stop: None,
                key_set: false,
                contract_indices: Vec::new(),
                place: Places::join(offsets),
                access: EntryAccess::Read,
                argument,
                origin: origin_start,
            });
        }
        compared.extend(substituted.iter().cloned());
        let mut contract_position = 0_u32;
        for (ordinal, read) in contract_reads.iter().enumerate() {
            let argument = signature
                .parameters
                .iter()
                .position(|parameter| parameter.declaration == read.root)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let mut suffix = Vec::new();
            let mut contract_indices = Vec::new();
            for step in &read.steps {
                match step {
                    ContractReadStep::Row(step) => {
                        suffix.extend(Checker::substitute_effect_steps(
                            signature,
                            &CheckedStatePath {
                                root: read.root,
                                steps: vec![*step],
                            },
                            &actual_captures,
                        )?);
                    }
                    ContractReadStep::Captured(step) => suffix.push(*step),
                    ContractReadStep::Projected(projection) => {
                        let (ordinal, place, ty, page) = match projection {
                            GoalProjection::FormalPlaceSubscript { ordinal, place, ty } => {
                                (*ordinal, *place, *ty, false)
                            }
                            GoalProjection::FormalPlacePage { ordinal, place, ty } => {
                                (*ordinal, *place, *ty, true)
                            }
                            _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
                        };
                        let mut projections = crate::semantic::goal::formal_offset_projections(
                            place,
                            &self.types.captured_places,
                        )
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                        if signature.parameters[ordinal as usize].mode.is_reference() {
                            projections.insert(0, GoalProjection::Deref);
                        }
                        let template = GoalExpression::Datum(GoalDatum::Parameter {
                            ordinal,
                            projections,
                            ty,
                        });
                        let goal = self.instantiate_goal_expression(
                            check_context,
                            &template,
                            signature,
                            &signature.region_parameters,
                            &goal_arguments,
                        )?;
                        let captured = CapturedValue::new(
                            CaptureId::ContractRead {
                                call: node,
                                position: contract_position,
                            },
                            CapturedTerm::Opaque,
                        );
                        contract_position = contract_position
                            .checked_add(1)
                            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
                        suffix.push(if page {
                            PlaceStep::Page(captured)
                        } else {
                            PlaceStep::Index(captured)
                        });
                        contract_indices.push((captured, goal));
                    }
                    ContractReadStep::Computed(at) => {
                        let mut pending = Vec::new();
                        let goal = position_goal(
                            at,
                            signature,
                            node,
                            &mut contract_position,
                            &mut pending,
                        )
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                        for (capture, template) in pending {
                            let image = self.instantiate_goal_expression(
                                check_context,
                                &template,
                                signature,
                                &signature.region_parameters,
                                &goal_arguments,
                            )?;
                            contract_indices.push((capture, image));
                        }
                        let goal = self.instantiate_goal_expression(
                            check_context,
                            &goal,
                            signature,
                            &signature.region_parameters,
                            &goal_arguments,
                        )?;
                        let captured = CapturedValue::new(
                            CaptureId::ContractRead {
                                call: node,
                                position: contract_position,
                            },
                            CapturedTerm::Opaque,
                        );
                        contract_position = contract_position
                            .checked_add(1)
                            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
                        suffix.push(PlaceStep::Index(captured));
                        contract_indices.push((captured, goal));
                    }
                }
            }
            if let Some(actual) = actual_paths
                .get(argument)
                .filter(|actual| !actual.is_empty())
            {
                compared.push(SubstitutedEntry {
                    stated: CheckedCallAccess::Below {
                        argument: parameter_position(argument)?,
                        steps: self.types.contract_call_steps(read, signature, node),
                    },
                    contract_read: true,
                    after_take: false,
                    stop: read.stop.clone(),
                    key_set: false,
                    contract_indices,
                    place: actual.supplied(suffix),
                    access: EntryAccess::Read,
                    argument,
                    origin: origin_start
                        .checked_add(ordinal)
                        .ok_or(SemanticCompilerFailure::CounterOverflow)?,
                });
            }
        }
        let proof_origin = origin_start
            .checked_add(contract_reads.len())
            .ok_or(SemanticCompilerFailure::CounterOverflow)?;
        for (argument, keys) in actual_keys.into_iter().enumerate() {
            if keys.is_empty() {
                continue;
            }
            compared.push(SubstitutedEntry {
                stated: CheckedCallAccess::KeyBytes {
                    argument: parameter_position(argument)?,
                },
                after_take: after_take.contains(&keys),
                contract_read: false,
                stop: None,
                key_set: false,
                contract_indices: Vec::new(),
                place: keys,
                access: EntryAccess::Read,
                argument,
                origin: proof_origin,
            });
        }
        // [EFF-5, SHARE-2] each key set a reference argument depends on is a
        // read the argument supplies.
        for (argument, anchors) in actual_anchors.iter().enumerate() {
            if anchors.is_empty() {
                continue;
            }
            compared.push(SubstitutedEntry {
                stated: CheckedCallAccess::KeySets {
                    argument: parameter_position(argument)?,
                },
                contract_read: false,
                after_take: false,
                stop: None,
                key_set: true,
                contract_indices: Vec::new(),
                place: anchors.above_last_index(),
                access: EntryAccess::Read,
                argument,
                origin: proof_origin,
            });
        }
        self.project_call_effects(
            FunctionContext {
                check_context,
                function,
            },
            node,
            &substituted,
            bindings,
            &mut effects,
            (signature, formal.is_none()),
        )?;
        let comparison =
            self.check_call_pairwise_disjointness(node, signature, &compared, bindings);
        if let Err(CheckStop::Issue(issue)) = &comparison
            && issue.rule == SemanticRule::Eff5
            && self.types.effect_repairs.checks_row(function.declaration)
        {
            // [EFF-2, EFF-5] A call with an uncovered access fails EFF-2
            // first. Effects rooted at atomic binders belong to the atomic
            // statement's state, outside the enclosing row [SHARE-2].
            let mut effects = effects.clone();
            effects
                .reads
                .retain(|(root, _)| !self.is_atomic_binder(*root));
            effects
                .writes
                .retain(|(root, _)| !self.is_atomic_binder(*root));
            let graph = &self.types.effect_graph;
            let declared = &function.declared_effects;
            if !graph.covers_exhibited(declared, &effects) {
                let suggested = graph.suggestion(&effects, Some(declared)).row;
                let (missing, _) = self
                    .types
                    .effect_row_difference(&effects, &suggested, declared, function)?;
                return self.types.declarations.issue_node(
                    SemanticRule::Eff2,
                    node,
                    SemanticIssueKind::EffectMismatch {
                        mechanical_fix: None,
                        expected_row: None,
                        found_row: self.types.render_effect_row(declared, function)?,
                        missing,
                        extra: Vec::new(),
                    },
                );
            }
        }
        comparison?;
        self.count_unnamed(check_context, node, function, signature, &compared, bindings)?;
        self.check_contract_reads_passed_on(
            FunctionContext {
                check_context,
                function,
            },
            node,
            &compared,
            bindings,
        )?;
        for entry in substituted.iter().filter(|entry| entry.access.writes()) {
            self.body.note_atomic_write(node, &entry.place);
            self.check_repeatable_write(function, node, &entry.place, bindings)?;
        }
        let taken_from = self
            .body
            .taken_update_base(self.types.declarations.tree.path(node)?);
        self.types
            .invalidate_call_references(node, &substituted, taken_from, bindings)?;
        self.types.invalidate_window_operation_references(
            node,
            signature,
            &substituted,
            bindings,
        )?;
        if formal.is_none() && self.body.repair_calls.is_some() {
            let call = self.effect_repair_call(
                function,
                signature,
                &actual_paths,
                &actual_captures,
                bindings,
            )?;
            if let Some(calls) = &mut self.body.repair_calls {
                calls.push(call);
            }
        }
        if self
            .types
            .declarations
            .tree
            .is_prelude_node(signature.node)?
        {
            for parameter in &signature.parameters {
                self.types.reject_placement(
                    node,
                    parameter.ty,
                    if parameter.mode == CheckedMode::Own {
                        super::super::super::types::Placement::Value
                    } else {
                        super::super::super::types::Placement::Reference
                    },
                    &signature.substitution,
                )?;
            }
            self.types.reject_placement(
                node,
                signature.result,
                super::super::super::types::Placement::Value,
                &signature.substitution,
            )?;
        }
        let result = signature.result;
        let result_mode = signature.result_mode;
        let (formal_effects, formal_contract) = match formal {
            Some(boundary) => (
                Some(Box::new(boundary.effects)),
                Some(Box::new(boundary.contract)),
            ),
            None => (None, None),
        };
        Ok(TypedExpression {
            expression: CheckedExpression::UserCall {
                function: target,
                tail_transfer,
                formal_effects,
                formal_contract,
                call,
                argument_nodes,
                arguments,
                actual_captures,
                requirements: Vec::new(),
                routed_requirements: Vec::new(),
                result,
                result_borrow: None,
            },
            mode: result_mode,
            // [REF-3] no call delivers a reference: FN-1 returns owned values
            // and the declaration boundary already refused any other result
            // mode, so the result names no path.
            reference: None,
            reference_value: false,
            effects,
            accesses: Vec::new(),
        })
    }

    /// [EFF-5] the declared row's entries in the callee's own frame, in the
    /// order [`Checker::substitute_call_row`] numbers their origins: every
    /// `reads` entry, then every `writes` entry.
    ///
    /// Each reference parameter is its own root and each index or range
    /// position holds the value parameter it names, so two positions are one
    /// value exactly when they name one parameter [EFF-1]. No actual enters:
    /// whether two entries overlap at every position is a property of the
    /// row, the same at every call.
    fn formal_row_places(signature: &FunctionSignature) -> Result<Vec<ResolvedPlace>, CheckStop> {
        let captures = (0..signature.parameters.len())
            .map(|ordinal| {
                let ordinal = u32::try_from(ordinal)
                    .map_err(|_| CheckStop::from(SemanticCompilerFailure::CounterOverflow))?;
                Ok(CapturedValue::new(
                    CaptureId::source(ordinal),
                    CapturedTerm::Binding(BindingId(ordinal)),
                ))
            })
            .collect::<Result<Vec<_>, CheckStop>>()?;
        let declared = &signature.declared_effects;
        let mut places = Vec::with_capacity(declared.reads.len() + declared.writes.len());
        for formal in declared.reads.iter().chain(&declared.writes) {
            let ordinal = signature
                .parameters
                .iter()
                .position(|parameter| parameter.declaration == formal.root)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let ordinal =
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
            places.push(ResolvedPlace {
                root: PlaceRoot::Binding(BindingId(ordinal)),
                path: Checker::substitute_effect_steps(signature, formal, &captures)?,
            });
        }
        Ok(places)
    }

    /// One declared `epsuffix*`, with its index and range positions replaced
    /// by the values their own arguments supply [EFF-5].
    fn substitute_effect_steps(
        signature: &FunctionSignature,
        formal: &CheckedStatePath,
        actual_captures: &[CapturedValue],
    ) -> Result<Vec<PlaceStep>, CheckStop> {
        let captured = |parameter: DeclarationId| -> CapturedValue {
            // The index position names a value parameter and therefore takes
            // the checked value its argument supplied. Its storage access is
            // unrelated: `indices[1]` supplies the value loaded there, not
            // the literal one used to address that load [EFF-5].
            signature
                .parameters
                .iter()
                .position(|candidate| candidate.declaration == parameter)
                .and_then(|index| actual_captures.get(index).copied())
                .unwrap_or_else(CapturedValue::unknown)
        };
        Ok(formal
            .steps
            .iter()
            .map(|step| match step {
                CheckedEffectStep::Field(field) => PlaceStep::Field(*field),
                CheckedEffectStep::Deref => PlaceStep::Deref,
                CheckedEffectStep::Payload { variant, field } => PlaceStep::Payload {
                    variant: *variant,
                    field: *field,
                },
                CheckedEffectStep::Index(parameter) => PlaceStep::Index(captured(*parameter)),
                CheckedEffectStep::Page(parameter) => PlaceStep::Page(captured(*parameter)),
                CheckedEffectStep::Range { start, end } => {
                    PlaceStep::Range(super::super::super::super::places::CapturedRange {
                        start: captured(*start),
                        end: captured(*end),
                        all: false,
                    })
                }
                CheckedEffectStep::Part(part) => PlaceStep::Part(*part),
                CheckedEffectStep::Measure(measure) => PlaceStep::Measure(*measure),
            })
            .collect())
    }

    /// [OP-12] "`f`'s declared row must not write, move out of, or free any
    /// prefix of `p`, while reading anything and writing disjoint storage is
    /// admitted [EFF-5]; a row that does is a hard error citing OP-12 at the
    /// complete `call`, carrying that substituted path."
    ///
    /// The enclosing `set` knows its target place, has already checked the
    /// callee's result condition and knows whether the first argument is that
    /// very place [`atomic_update_target`]. The row's reach
    /// is the substituted row itself, so no formal path is read twice and
    /// nothing here inspects the callee's body.
    fn check_atomic_update_row(
        &self,
        node: NodeId,
        first: NodeId,
        entries: &[SubstitutedEntry],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let call = self.types.declarations.tree.path(node)?;
        let Some(target) = self.body.atomic_update_target(call, first) else {
            return Ok(());
        };
        let updated = &target.members;
        let reaches = |meeting: Meeting| meeting.may_be_prefix(true);
        for entry in entries {
            // The target argument's own by-value contribution is the update's
            // own transfer, not a reach of the row; every other argument's
            // write, consume, or free is the row reaching the caller's
            // storage, and a prefix of the target is what [OP-12] refuses.
            if !entry.access.writes() || entry.argument == 0 {
                continue;
            }
            let reached = entry.place.pairs(
                updated,
                &Comparison::prefix(Known::OneState),
                Side::Left,
                reaches,
                true,
                Listing::Rejection,
            );
            let Some((reached, target)) = reached.first() else {
                continue;
            };
            return self.types.declarations.issue_node(
                SemanticRule::Op12,
                node,
                SemanticIssueKind::AtomicUpdateReachesTargetPrefix {
                    target: self.types.render_resolved_place(&target.path.place, bindings)?,
                    effect: self.types.render_resolved_place(&reached.path.place, bindings)?,
                    mechanical_fix: "declare a row that reaches no prefix of the updated place: reading anything and writing storage disjoint from it is admitted, and an update whose callee must reach the place is written as ordinary statements instead",
                },
            );
        }
        Ok(())
    }

    /// [EFF-5] clause 1: two compared effects on overlapping paths where at
    /// least one is a write must be proved disjoint.
    ///
    /// The checker holds the actual spellings and the live reference state, so it owns this
    /// comparison; what it cannot do is discharge the index or range goal, so a pair the syntax
    /// leaves open is recorded for the derivation and refused there if it stays undischarged.
    /// `swap` is the one operation whose two arguments may name the same place [OP-11].
    ///
    /// Two effects one argument supplies are compared only when their
    /// declared paths may be separated by the values of their positions: a
    /// pair that overlaps at every position is reached through that one
    /// parameter, which the callee's own body is checked against, so the
    /// call has nothing to prove about it. A key set an argument depends on
    /// is compared with every effect, its own argument's included: an entry
    /// it reaches may hold the set that selects it. The caller's kills and reference
    /// invalidations still take every substituted write [REF-2, STATE-3].
    ///
    /// A contract read that ends above a position the footprint cannot state
    /// is separated by its root and the fields above that position alone:
    /// where they do not separate it, whether it overlaps is not known, so
    /// the call has the clause's own stop, unless another pair is refused.
    fn check_call_pairwise_disjointness(
        &mut self,
        node: NodeId,
        signature: &FunctionSignature,
        entries: &[SubstitutedEntry],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let exchange = Checker::is_swap_row(signature);
        let formal = Checker::formal_row_places(signature)?;
        let mut unstated = None;
        for (index, left) in entries.iter().enumerate() {
            let target_exchange =
                exchange && !matches!(left.stated, CheckedCallAccess::Offsets { .. });
            let (comparison, met) = call_comparison(target_exchange);
            let mut open = Vec::new();
            let mut refused = Vec::new();
            for right in entries.iter().skip(index + 1) {
                let key_set = left.key_set || right.key_set;
                if key_set && exchange {
                    // [EFF-5] an exchange has no body that could use the
                    // entries after its writes, so it compares no key set.
                    continue;
                }
                if (left.across_arguments() || right.across_arguments())
                    && left.argument == right.argument
                {
                    continue;
                }
                if (left.after_take && right.takes_the_target())
                    || (right.after_take && left.takes_the_target())
                {
                    continue;
                }
                if !(left.access.writes() || right.access.writes()) {
                    continue;
                }
                if left.argument == right.argument
                    && let (Some(left_formal), Some(right_formal)) =
                        (formal.get(left.origin), formal.get(right.origin))
                    && overlaps_at_every_position(left_formal, right_formal)
                {
                    continue;
                }
                if let Some(stop) = left.stop.as_ref().or(right.stop.as_ref()) {
                    if left
                        .place
                        .ends(&right.place, &comparison)
                        .into_iter()
                        .any(met)
                    {
                        unstated.get_or_insert(stop);
                    }
                    continue;
                }
                // A pair whose only unseparated steps are index or range
                // positions, or an index beside a window part, is the fixed
                // families' question; every other overlap is refused here and
                // now. A position whose value no fact names is no question
                // the families can answer, so a pair separable only there is
                // one no position separates.
                let mut asked = false;
                for meeting in left.place.ends(&right.place, &comparison) {
                    if !met(meeting) {
                        continue;
                    }
                    if meeting.admitted() {
                        asked = true;
                    } else {
                        refused.push(right);
                        break;
                    }
                }
                if asked {
                    open.push(right);
                }
            }
            if !refused.is_empty() {
                return self.refuse_call_pair(
                    node,
                    target_exchange,
                    left,
                    &refused,
                    &formal,
                    bindings,
                );
            }
            if open.is_empty() {
                continue;
            }
            let compared = |entry: &SubstitutedEntry| ComparedEntry {
                stated: entry.stated.clone(),
                place: entry.place.clone(),
                contract_indices: entry.contract_indices.clone(),
                argument: entry.argument,
                key_set: entry.key_set,
            };
            let pairs = OpenPairs {
                site: self.types.declarations.tree.path(node)?.clone(),
                names: self.types.event_names(
                    std::iter::once(left)
                        .chain(open.iter().copied())
                        .map(|entry| &entry.place),
                    bindings,
                ),
                rule: OpenRule::Call {
                    exchange: target_exchange,
                    left: compared(left),
                    rights: open.into_iter().map(compared).collect(),
                },
            };
            self.body.open_pairs.push(pairs);
        }
        match unstated {
            Some(stop) => Err(CheckStop::Unsupported(stop.clone())),
            None => Ok(()),
        }
    }

    /// Temporary (#2486): lists each contract read of a call, below a reference
    /// parameter of the enclosing function, that this function does not name.
    fn count_unnamed(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        function: &FunctionSignature,
        signature: &FunctionSignature,
        compared: &[SubstitutedEntry],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        if std::env::var_os("WF_UNNAMED").is_none() {
            return Ok(());
        }
        let call = self.types.declarations.tree.source_spelling(node).unwrap_or_default();
        let call = call.split_whitespace().collect::<Vec<_>>().join(" ");
        eprintln!("WFU call fn={} callee={} call={call}", function.name, signature.name);
        let reads = self.contract_read_footprint(check_context, function)?;
        let row = &function.declared_effects;
        let names = self.boundary_names(node, function, &[&row.reads, &row.writes], &reads)?;
        for read in compared.iter().filter(|entry| entry.contract_read) {
            for place in read.place.list(Listing::Rejection) {
                let Some(parameter) = self.reference_parameter(function, place.root, bindings)
                else {
                    continue;
                };
                eprintln!("WFU below fn={} callee={} call={call}", function.name, signature.name);
                let naming = self.naming_of_places(
                    function,
                    &names,
                    &self.types.places.one(&place),
                    &read.contract_indices,
                    bindings,
                );
                let open = naming.iter().any(|(_, naming)| matches!(naming, Naming::Unsettled(_)))
                    || read.stop.is_some();
                if naming.iter().all(|(_, naming)| *naming == Naming::Named) {
                    continue;
                }
                let root = function.parameters[parameter].declaration;
                let written = row.writes.iter().any(|path| path.root != root);
                let mut owned = false;
                for one in &function.parameters {
                    if !one.mode.is_reference() && !one.mode.is_range() {
                        owned |= !self.types.is_copy_type(check_context, one.ty)?;
                    }
                }
                eprintln!(
                    "WFU unnamed{} otherwrite={written} moved={owned} fn={} callee={} place={} call={call}",
                    if open { "-open" } else { "" },
                    function.name,
                    signature.name,
                    self.types.render_resolved_place(&place, bindings)?,
                );
            }
        }
        Ok(())
    }

    /// [EFF-5] a compared pair with a write, below two reference parameters of
    /// the enclosing function, is admitted only where that function names a
    /// path at or above each: its own callers compare nothing else, so the two
    /// places may be one.
    ///
    /// Only a contract read is asked here. Every other entry is an effect of
    /// the body, which [EFF-2], defined first, refuses where the row does not
    /// name it; so a pair whose written place the row does not name is left to
    /// that rule too.
    fn check_contract_reads_passed_on(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        entries: &[SubstitutedEntry],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let FunctionContext {
            check_context,
            function,
        } = context;
        let parameters = |checker: &Self, entry: &SubstitutedEntry| {
            entry
                .place
                .roots()
                .into_iter()
                .filter_map(|root| checker.reference_parameter(function, root, bindings))
                .collect::<Vec<_>>()
        };
        let mut names = None;
        let mut unsettled = None;
        for read in entries.iter().filter(|entry| entry.contract_read) {
            let read_below = parameters(self, read);
            if read_below.is_empty() {
                continue;
            }
            for write in entries {
                if write.argument == read.argument || !write.access.writes() {
                    continue;
                }
                let written_below = parameters(self, write);
                if !written_below
                    .iter()
                    .any(|written| read_below.iter().any(|read| read != written))
                {
                    continue;
                }
                if names.is_none() {
                    let reads = self.contract_read_footprint(check_context, function)?;
                    let row = &function.declared_effects;
                    names = Some((
                        self.boundary_names(node, function, &[&row.reads, &row.writes], &reads)?,
                        self.boundary_names(node, function, &[&row.writes], &[])?,
                    ));
                }
                let Some((boundary, writes)) = &names else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                if self
                    .naming_of_places(function, writes, &write.place, &[], bindings)
                    .iter()
                    .any(|(_, naming)| *naming != Naming::Named)
                {
                    continue;
                }
                let read_naming = self.naming_of_places(
                    function,
                    boundary,
                    &read.place,
                    &read.contract_indices,
                    bindings,
                );
                for (parameter, naming) in read_naming {
                    let Some(written) = written_below.iter().find(|one| **one != parameter) else {
                        continue;
                    };
                    match (naming, &read.stop) {
                        (Naming::Named, _) => {}
                        (Naming::Unsettled(stop), _) => {
                            unsettled.get_or_insert(stop);
                        }
                        (Naming::Unnamed, Some(stop)) => {
                            unsettled.get_or_insert(Some(stop.clone()));
                        }
                        (Naming::Unnamed, None) => {
                            return self.refuse_unpassed_read(
                                context,
                                node,
                                boundary,
                                (read, parameter),
                                (write, *written),
                                bindings,
                            );
                        }
                    }
                }
            }
        }
        match unsettled {
            Some(stop) => self.unsettled_naming(node, stop),
            None => Ok(()),
        }
    }

    /// Refuses the first place of `read` that `names` does not name, beside
    /// the first of `write`, each below its parameter.
    fn refuse_unpassed_read(
        &self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        names: &BoundaryNames,
        (read, read_below): (&SubstitutedEntry, usize),
        (write, written_below): (&SubstitutedEntry, usize),
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let function = context.function;
        let below = |place: &ResolvedPlace, parameter: usize| {
            self.reference_parameter(function, place.root, bindings) == Some(parameter)
        };
        let unnamed = read
            .place
            .list(Listing::Rejection)
            .into_iter()
            .find(|place| {
                below(place, read_below)
                    && self
                        .naming_of_places(
                            function,
                            names,
                            &self.types.places.one(place),
                            &read.contract_indices,
                            bindings,
                        )
                        .iter()
                        .all(|(_, naming)| *naming == Naming::Unnamed)
            });
        let written = write
            .place
            .list(Listing::Rejection)
            .into_iter()
            .find(|place| below(place, written_below));
        let (Some(unnamed), Some(written)) = (unnamed, written) else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        self.types.declarations.issue_node(
            SemanticRule::Eff5,
            node,
            SemanticIssueKind::UnpassedContractRead {
                unnamed: self.types.render_resolved_place(&unnamed, bindings)?,
                written: self.types.render_resolved_place(&written, bindings)?,
                mechanical_fix: super::super::super::repairs::UNPASSED_CONTRACT_READ,
            },
        )
    }

    /// Refuses the first pair of paths of `left` and one of `rights` that no
    /// position a proof can name separates.
    fn refuse_call_pair(
        &self,
        node: NodeId,
        exchange: bool,
        left: &SubstitutedEntry,
        rights: &[&SubstitutedEntry],
        formal: &[ResolvedPlace],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        let (comparison, met) = call_comparison(exchange);
        let refused = |meeting: Meeting| met(meeting) && !meeting.admitted();
        let first = rights
            .iter()
            .enumerate()
            .flat_map(|(at, right)| {
                left.place
                    .pairs(
                        &right.place,
                        &comparison,
                        Side::Left,
                        refused,
                        true,
                        Listing::Rejection,
                    )
                    .into_iter()
                    .map(move |pair| (at, pair))
            })
            .min_by(|(at, (one, _)), (after, (other, _))| {
                (&one.order, at).cmp(&(&other.order, after))
            });
        let Some((at, (one, other))) = first else {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        };
        let right = rights[at];
        let (one, other) = (one.path, other.path);
        let unnamed_positions = separable_by_position(&one.place, &other.place).is_some();
        self.types.declarations.issue_node(
            if exchange {
                SemanticRule::Op11
            } else {
                SemanticRule::Eff5
            },
            node,
            SemanticIssueKind::OverlappingCallEffects {
                first: self.types.render_resolved_place(&one.place, bindings)?,
                second: self.types.render_resolved_place(&other.place, bindings)?,
                // No position separates this pair, so proving one distinct
                // is no repair here [DIAG-1]. One argument's pair got here
                // because this call gives the declared positions that tell
                // its entries apart the same values over one place the
                // argument names, or because no family this checker poses at
                // a call separates the steps at which the two paths differ,
                // as for two places a joined argument may name, or whose
                // positions there no fact names. Only the first is repaired
                // at the call's positions.
                mechanical_fix: if exchange {
                    "exchange equal or disjoint places without an ancestor relation"
                } else if matches!(left.stated, CheckedCallAccess::Offsets { .. })
                    || matches!(right.stated, CheckedCallAccess::Offsets { .. })
                {
                    super::super::super::repairs::BIND_CALL_OFFSET
                } else if left.key_set || right.key_set {
                    super::super::super::repairs::KEY_SET_OVERLAP
                } else if left.argument == right.argument
                    && !unnamed_positions
                    && one.place.root == other.place.root
                    && one.place.path.get(..one.formed) == other.place.path.get(..other.formed)
                    && let (Some(left_formal), Some(right_formal)) =
                        (formal.get(left.origin), formal.get(right.origin))
                    && separable_by_position(left_formal, right_formal).is_some()
                {
                    "this call gives these two entries of the callee's row the same positions: pass positions this call proves do not overlap, or replace the callee's row entries at or below their common path with one `writes` entry of that path"
                } else if left.argument == right.argument && unnamed_positions {
                    super::super::super::repairs::joined_argument_overlap(true)
                } else if left.argument == right.argument {
                    super::super::super::repairs::joined_argument_overlap(false)
                } else {
                    "pass places that do not overlap, or pass the shared place through one argument only"
                },
            },
        )
    }

    /// [OP-11] the one operation whose two reference arguments may name the
    /// same place.
    fn is_swap_row(signature: &FunctionSignature) -> bool {
        signature.name == "swap"
    }

    /// [EFF-2] the caller's own row: each projected entry rooted in a current
    /// formal contributes that formal's corresponding path, and an entry
    /// rooted only in local storage contributes none. An entry rooted at an
    /// atomic statement's binder contributes its path for that statement,
    /// which removes it [SHARE-3].
    fn project_call_effects(
        &mut self,
        context: FunctionContext<'_, '_>,
        node: NodeId,
        entries: &[SubstitutedEntry],
        bindings: &HashMap<DeclarationId, LocalBinding>,
        effects: &mut EffectSet,
        (signature, retain_reference_parameters): (&FunctionSignature, bool),
    ) -> Result<(), CheckStop> {
        let caller = context.function;
        for entry in entries {
            let mut noted = !entry.access.writes();
            for path in self.effect_paths_for_place(&entry.place, bindings) {
                if !caller
                    .parameters
                    .iter()
                    .any(|parameter| parameter.declaration == path.root)
                    && !self.is_atomic_binder(path.root)
                {
                    continue;
                }
                if !noted {
                    noted = true;
                    self.note_rewritten_index_call(caller, node, &entry.place, bindings, signature);
                }
                let through_reference = retain_reference_parameters
                    && signature.parameters[entry.argument].mode != CheckedMode::Own;
                if through_reference && self.types.effect_repairs.is_capture() {
                    continue;
                }
                match &entry.access {
                    EntryAccess::Read => effects.add_read(path),
                    EntryAccess::Write(admission) if through_reference => {
                        effects.add_projected_write(path, admission);
                    }
                    EntryAccess::Write(admission) => effects.add_write(path, admission),
                    EntryAccess::Consume => effects.add_consumption(path),
                }
            }
        }
        Ok(())
    }
}

impl<'unit> TypeContext<'unit> {
    /// [EFF-5] the substituted row of one call.
    ///
    /// Each `effect_path` rooted at reference parameter i takes actual
    /// argument i's path and appends its own `epsuffix*`; a by-value argument
    /// contributes a consumption or a read of its place to the same list. An
    /// index or range position names a value parameter of the same callable,
    /// and the value that parameter's argument supplies is what replaces it.
    fn substitute_call_row(
        &self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
        actual_paths: &[Places],
        actual_admissions: &[Option<WriteAdmission>],
        actual_captures: &[CapturedValue],
        actual_modes: &[CheckedMode],
    ) -> Result<Vec<SubstitutedEntry>, CheckStop> {
        let mut entries = Vec::new();
        let mut next_origin = 0usize;
        for (write, declared) in [
            (false, &signature.declared_effects.reads),
            (true, &signature.declared_effects.writes),
        ] {
            for formal in declared {
                let origin = next_origin;
                next_origin = next_origin
                    .checked_add(1)
                    .ok_or(SemanticCompilerFailure::CounterOverflow)?;
                let Some(index) = signature
                    .parameters
                    .iter()
                    .position(|parameter| parameter.declaration == formal.root)
                else {
                    // [EFF-1] a row is rooted at a parameter of the same
                    // callable; the declaration boundary already refused
                    // anything else.
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                let steps = Checker::substitute_effect_steps(signature, formal, actual_captures)?;
                let Some(actual) = actual_paths.get(index).filter(|actual| !actual.is_empty())
                else {
                    continue;
                };
                let access = if write {
                    // A written argument whose paths the judgment did not
                    // admit is a missing judgment, whatever its root.
                    let admission = actual_admissions
                        .get(index)
                        .and_then(Option::as_ref)
                        .filter(|admission| admission.admits(actual))
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    EntryAccess::Write(admission.clone())
                } else {
                    EntryAccess::Read
                };
                entries.push(SubstitutedEntry {
                    stated: CheckedCallAccess::Below {
                        argument: parameter_position(index)?,
                        steps: row_call_steps(signature, &formal.steps),
                    },
                    contract_read: false,
                    after_take: false,
                    stop: None,
                    key_set: false,
                    contract_indices: Vec::new(),
                    place: actual.supplied(steps),
                    access,
                    argument: index,
                    origin,
                });
            }
        }
        // [EFF-5] clause 2: a by-value argument contributes a consumption
        // (`move`) or a read (copy) of its place to this same comparison.
        for (index, mode) in actual_modes.iter().enumerate() {
            if *mode != CheckedMode::Own {
                continue;
            }
            let origin = next_origin;
            next_origin = next_origin
                .checked_add(1)
                .ok_or(SemanticCompilerFailure::CounterOverflow)?;
            if let Some(place) = actual_paths.get(index).filter(|place| !place.is_empty()) {
                let consuming = self
                    .is_copy_place_type(check_context, signature, index)
                    .is_none_or(|copy| !copy);
                entries.push(SubstitutedEntry {
                    stated: CheckedCallAccess::Value {
                        argument: parameter_position(index)?,
                    },
                    contract_read: false,
                    after_take: false,
                    stop: None,
                    key_set: false,
                    contract_indices: Vec::new(),
                    place: place.clone(),
                    // A `move` empties the place, which [EFF-1] classes with
                    // the writes; a copy argument observes it.
                    access: if consuming {
                        EntryAccess::Consume
                    } else {
                        EntryAccess::Read
                    },
                    argument: index,
                    origin,
                });
            }
        }
        Ok(entries)
    }
    /// Whether the by-value parameter at `index` has a copy type, so its
    /// argument contributes a read rather than a consumption [EFF-5].
    fn is_copy_place_type(
        &self,
        check_context: &CheckContext<'_>,
        signature: &FunctionSignature,
        index: usize,
    ) -> Option<bool> {
        let parameter = signature.parameters.get(index)?;
        self.is_copy_type(check_context, parameter.ty).ok()
    }
    /// [OP-11] a `swap` over a copy place is a hard error at the first
    /// `borrow_expr`, with the restructuring `read the two values and assign
    /// them back`.
    ///
    /// The rule judges the refusal once at the written bound, exactly as
    /// [OWN-1]'s spelling judgment is judged, and does not re-make it at a
    /// concrete instance [FN-2]; `judges_class_spelling` is that same gate.
    /// The rule locates it at the first `borrow_expr`; this locates it at the
    /// complete `call`, whose written arguments are exactly those two
    /// `borrow_expr` nodes, because the refusal is about the operation and
    /// not about one of its two symmetric operands.
    fn reject_swap_over_copy(
        &self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        if !Checker::is_swap_row(signature) || !Checker::judges_class_spelling(check_context) {
            return Ok(());
        }
        let Some(first) = signature.parameters.first() else {
            return Ok(());
        };
        if !self.is_copy_type(check_context, first.ty)? {
            return Ok(());
        }
        self.declarations.issue_node(
            SemanticRule::Op11,
            node,
            SemanticIssueKind::SwapOverCopyPlace {
                place_type: self.checked_type_name(first.ty)?,
                mechanical_fix: "read the two values and assign them back",
            },
        )
    }
    /// [EFF-5] clause 3: every live reference, including an actual argument,
    /// receives each substituted effect's ordinary invalidation [REF-2].
    /// Only an access at or below its captured target preserves that target;
    /// being an argument does not exempt it from another actual's write.
    fn invalidate_call_references(
        &self,
        node: NodeId,
        entries: &[SubstitutedEntry],
        taken_from: Option<DeclarationId>,
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        for entry in entries.iter().filter(|entry| entry.access.writes()) {
            let updated = taken_from.filter(|_| entry.takes_the_target());
            let event = if matches!(entry.access, EntryAccess::Consume) {
                // [OP-12] the recognized first argument is not an ordinary
                // move out of `p`: its old value enters the call and its
                // result replaces `p` at one atomic commit, whose effect is
                // `writes(p)`. Equal-path references therefore remain valid
                // while references below `p` still die under [REF-2]'s
                // proper-prefix write rule. Every other consuming argument
                // retains the ordinary move invalidation, including equality.
                if updated.is_some() {
                    InvalidationEvent::CallWrite
                } else {
                    InvalidationEvent::PrefixMoved
                }
            } else {
                InvalidationEvent::CallWrite
            };
            // [OP-12] the target is located once, at the first argument, and
            // the update writes at or below the path of the reference it is
            // written from. So that write does not end the reference before
            // the commit, also where it may name a place and one inside it;
            // the commit then writes each place it may name [REF-1].
            let kept = updated.and_then(|declaration| {
                let reference = bindings.get(&declaration)?.reference.as_ref()?;
                let state = (reference.validity.clone(), reference.preservations.clone());
                Some((declaration, state))
            });
            self.invalidate_references_with_separation(
                bindings,
                &entry.place,
                &event,
                Some(EventSite {
                    path: self.declarations.tree.path(node)?,
                    event: CheckedReferenceEvent::Call(entry.stated.clone()),
                }),
            )?;
            if let Some((declaration, (validity, preservations))) = kept
                && let Some(local) = bindings.get_mut(&declaration)
                && let Some(reference) = &mut local.reference
            {
                reference.validity = validity;
                reference.preservations = preservations;
            }
        }
        Ok(())
    }
    /// Captures one already-checked actual's pre-transfer goal image.
    ///
    /// This runs after the actual expression has acquired all of its checked
    /// obligations and after borrow feasibility succeeds. It never rechecks or
    /// reevaluates the source expression. A borrow destination is represented
    /// by the resolved ultimate referent captured in `passed_borrow` before
    /// that transient checker metadata disappears.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::semantic::check) fn call_goal_argument(
        &self,
        check_context: &CheckContext<'_>,
        caller: super::super::super::super::model::FunctionId,
        call: &crate::NodePath,
        ordinal: u32,
        atom: NodeId,
        expected_mode: CheckedMode,
        expected_type: CheckedType,
        argument: &super::super::super::TypedExpression,
        passed_place: Option<&ResolvedPlace>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        exactness: super::super::super::references::Exactness<'_>,
    ) -> Result<GoalExpression, CheckStop> {
        // [STATE-1] the actual is identified by the proof path of the place it
        // names: the resolved path where that path is exact and the place is
        // not written through a reference variable that is not exact, and
        // otherwise the place as written through that variable, or through
        // its source where it is a range alias.
        let spelled =
            crate::semantic::places::named_place(&argument.expression).and_then(|named| {
                let PlaceRoot::Binding(root) = named.root else {
                    return None;
                };
                let local = bindings.values().find(|local| local.binding == root)?;
                (local.reference.is_some() && exactness.exact_path(local).is_none()).then(|| {
                    let mut place = ResolvedPlace {
                        root: PlaceRoot::Binding(exactness.proof_binding(root)),
                        path: named.steps,
                    };
                    place.path.extend(named.suffix);
                    place
                })
            });
        let passed_place = match &spelled {
            Some(place) => Some(place),
            None => passed_place.filter(|place| exactness.is_exact_path(place)),
        };
        if expected_mode.is_range() {
            // [REF-4, MSR-1] a range reference's one measure is `len`, equal
            // to `hi - lo`, and that is no measure of the storage the range
            // was formed over: `&a[2..4]` names two elements whatever `a.len`
            // is. [MSR-1] admits `view^` as a measure place — a root
            // with `^` suffixes, field selections and subscripts — and
            // admits no place formed with a range step, so
            // the term this instantiation names is the reference the actual
            // names and never that reference's base. Resolving through the
            // reference here would drop the range step and read
            // `part^.len` as the owner's `len`, which admits an index
            // outside the range and outside the storage.
            //
            // An actual that forms its range at the call names no binding, so
            // it has no such measure place; its image is the resolved path
            // the formation names, ending in that formation's own range step,
            // whose captured endpoints are what [REF-4] makes the range's
            // `len`.
            return Ok(match &argument.expression {
                // A range alias names its source's term [STATE-1].
                CheckedExpression::Binding { binding, .. } => {
                    GoalExpression::Datum(GoalDatum::Place {
                        root: exactness.proof_binding(*binding),
                        projections: Vec::new(),
                        ty: expected_type,
                    })
                }
                _ => match passed_place {
                    Some(place) => self.goal_referent_image(place, expected_type, atom)?,
                    None => GoalExpression::Datum(GoalDatum::EvaluatedValue {
                        function: caller,
                        occurrence: EvaluatedValueOccurrence::CallArgument {
                            call: call.clone(),
                            argument: ordinal,
                        },
                        captured_type: expected_type,
                        projections: Vec::new(),
                        ty: expected_type,
                    }),
                },
            });
        }
        if expected_mode != CheckedMode::Own {
            if let Some(place) = passed_place {
                return self.goal_referent_image(place, expected_type, atom);
            }
            // FN-1's candidate protects every mutable origin a returned
            // borrow may reach, including when the delivered value is a
            // different immutable constant. STATE-1's value identity is the
            // actual holder, never that conservative loan ceiling.
            let place_parent = self
                .declarations
                .tree
                .first_child_with(atom, Production::BorrowExpr)?
                .unwrap_or(atom);
            let place = self
                .declarations
                .tree
                .first_child_with(place_parent, Production::Place)?
                .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
            if self
                .declarations
                .call_goal_place_contains_subscript(place)?
            {
                return Ok(GoalExpression::Datum(GoalDatum::EvaluatedValue {
                    function: caller,
                    occurrence: EvaluatedValueOccurrence::CallArgument {
                        call: call.clone(),
                        argument: ordinal,
                    },
                    captured_type: expected_type,
                    projections: Vec::new(),
                    ty: expected_type,
                }));
            }
            let (image, _) =
                self.call_goal_place_inner(check_context, place, bindings, exactness)?;
            if image.ty() != expected_type {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            }
            return Ok(image);
        }

        // [MSR-6, STATE-1] a const generic read is already the canonical
        // symbolic constant, or its supplied concrete integer. Preserve that
        // checked value just as for a written literal; re-reading the source
        // place would lose both its value class and its substitution.
        // Named constants retain their separate declaration image below.
        if let CheckedExpression::Constant(value) = &argument.expression {
            return Ok(GoalExpression::Datum(GoalDatum::Literal(value.clone())));
        }

        let place = self
            .declarations
            .tree
            .first_child_with(atom, Production::Place)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        if self
            .declarations
            .call_goal_place_contains_subscript(place)?
        {
            return Ok(GoalExpression::Datum(GoalDatum::EvaluatedValue {
                function: caller,
                occurrence: EvaluatedValueOccurrence::CallArgument {
                    call: call.clone(),
                    argument: ordinal,
                },
                captured_type: expected_type,
                projections: Vec::new(),
                ty: expected_type,
            }));
        }
        // [MSR-1, REL-3] a measure actual has already been checked as a
        // scalar read. Its suffix is a measure operation, not a struct field;
        // retain that checked operation and its exact storage projection.
        let measure = match &argument.expression {
            CheckedExpression::ContainerMeasure { measure, root } => Some((
                GoalOperation::ContainerMeasure {
                    measure: *measure,
                    measured: root
                        .measured()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                    element: root.element(),
                    constant: root.type_constant(),
                },
                self.goal_referent_image(&root.proof_place(), root.ty, atom)?,
            )),
            CheckedExpression::RangeMeasure { measure, root } => Some((
                GoalOperation::ContainerMeasure {
                    measure: *measure,
                    measured: super::super::super::super::model::MeasuredKind::Range,
                    element: Some(root.element),
                    constant: None,
                },
                self.goal_referent_image(&root.proof_place(), root.element_type, atom)?,
            )),
            CheckedExpression::RangeElementMeasure { measure, place, .. } => Some((
                GoalOperation::ContainerMeasure {
                    measure: *measure,
                    measured: place
                        .measured()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                    element: place.element(),
                    constant: place.type_constant(),
                },
                self.goal_referent_image(&place.proof_place(), place.ty, atom)?,
            )),
            _ => None,
        };
        if let Some((row, measured)) = measure {
            return Ok(GoalExpression::Operation {
                row,
                type_arguments: Vec::new(),
                const_arguments: Vec::new(),
                result: expected_type,
                arguments: vec![measured],
            });
        }
        let (image, holder_pending) =
            self.call_goal_place_inner(check_context, place, bindings, exactness)?;
        if holder_pending || image.ty() != expected_type {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        Ok(image)
    }
    /// Forms a caller-visible referent datum. A root that is itself one of the
    /// caller's borrow parameters remains opaque and therefore retains one
    /// `Deref`; a local borrow/reborrow has already resolved through its holder
    /// to an own root and adds no such projection. Owning indirection remains
    /// in the typed storage path: overlap may identify a Box with its content,
    /// but a measure must still select the content's value. This applies to
    /// direct borrows and forwarded holders alike.
    fn goal_referent_image(
        &self,
        place: &ResolvedPlace,
        ty: CheckedType,
        node: NodeId,
    ) -> Result<GoalExpression, CheckStop> {
        let mut projections = Vec::new();
        for step in place.proof_steps() {
            match step {
                PlaceStep::Field(field) => projections.push(GoalProjection::Field(field)),
                PlaceStep::Payload { variant, field } => {
                    projections.push(GoalProjection::Payload { variant, field });
                }
                PlaceStep::Deref => projections.push(GoalProjection::Deref),
                PlaceStep::Measure(measure) => projections.push(GoalProjection::Measure(measure)),
                PlaceStep::Index(index) => {
                    projections.push(GoalProjection::Subscript(index.goal_identity()));
                }
                // [REF-4] the range a `&[T]` actual names. Dropping this step
                // would read the actual's `len` as the `len` of the storage
                // the range was formed over, which are two different
                // quantities [MSR-1], so it is kept and never collapsed onto
                // its base.
                PlaceStep::Range(range) => {
                    projections.push(GoalProjection::Range(range));
                }
                // [STATE-1, REF-4] proof_steps preserves a terminal page
                // borrow's capture and canonicalizes a selector above a
                // borrowed descendant, such as `&p.pages[k][i].inner`.
                PlaceStep::Page(page) => {
                    projections.push(GoalProjection::Page(page));
                }
                PlaceStep::Entries(selection) => {
                    projections.push(GoalProjection::Entries(selection));
                }
                // A window-part effect is not a value projection. Failing
                // to represent a value must not substitute its parent.
                PlaceStep::Part(_) | PlaceStep::Descendant(_) => {
                    return self.declarations.unsupported(
                        super::super::super::super::UnsupportedSemanticFeature::CompositeValues,
                        node,
                    );
                }
            }
        }
        let datum = match place.root {
            PlaceRoot::Constant(constant) => GoalDatum::NamedConst {
                declaration: self
                    .constants
                    .iter()
                    .find_map(|(declaration, id)| (*id == constant).then_some(*declaration))
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?,
                projections,
                ty,
            },
            PlaceRoot::Binding(binding) => GoalDatum::Place {
                root: binding,
                projections,
                ty,
            },
        };
        Ok(GoalExpression::Datum(datum))
    }
    /// Resolves one non-indexed own actual to its concrete caller datum while
    /// preserving own-box dereference and field order. Dereferencing a borrow
    /// holder consumes the holder boundary exactly once and leaves the
    /// ultimate referent image produced above.
    fn call_goal_place_inner(
        &self,
        check_context: &CheckContext<'_>,
        place: NodeId,
        bindings: &HashMap<DeclarationId, LocalBinding>,
        exactness: super::super::super::references::Exactness<'_>,
    ) -> Result<(GoalExpression, bool), CheckStop> {
        let pbase = self
            .declarations
            .tree
            .first_child_with(place, Production::Pbase)?
            .ok_or(SemanticCompilerFailure::InvalidCanonicalTree)?;
        let (mut expression, mut holder_pending) = {
            let usage =
                self.declarations
                    .use_at(check_context, pbase, LexicalUseRole::PlaceBase)?;
            let ResolvedTarget::Source { declaration, class } = usage.target() else {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            };
            match class {
                DeclarationClass::Value => {
                    let local = bindings
                        .get(&declaration)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    if local.reference.is_some() {
                        (
                            match exactness.exact_path(local) {
                                Some(path) => self.goal_referent_image(&path, local.ty, place)?,
                                // [REF-1, STATE-1] a joined reference still
                                // denotes one selected referent, but no member
                                // of its possible-target set is its
                                // unconditional value, and a description that
                                // is not exact identifies no one place. Keep
                                // the reference's identity so proof kills can
                                // resolve every candidate.
                                None => GoalExpression::Datum(GoalDatum::Place {
                                    root: exactness.proof_binding(local.binding),
                                    projections: Vec::new(),
                                    ty: local.ty,
                                }),
                            },
                            true,
                        )
                    } else {
                        (
                            GoalExpression::Datum(GoalDatum::Place {
                                root: local.binding,
                                projections: Vec::new(),
                                ty: local.ty,
                            }),
                            false,
                        )
                    }
                }
                DeclarationClass::NamedConst => {
                    let constant = self
                        .constants
                        .get(&declaration)
                        .copied()
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    (
                        GoalExpression::Datum(GoalDatum::NamedConst {
                            declaration,
                            projections: Vec::new(),
                            ty: self.constant(constant)?.ty,
                        }),
                        false,
                    )
                }
                _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
            }
        };

        let suffixes = self
            .declarations
            .tree
            .children_with(place, Production::Psuffix)?;
        let suffixes = if let Some(&first) = suffixes.first()
            && matches!(
                self.declarations.tree.place_suffix(first)?,
                crate::syntax::views::PlaceSuffix::Dereference
            ) {
            if !holder_pending {
                return Err(SemanticCompilerFailure::InvalidResolution.into());
            }
            holder_pending = false;
            &suffixes[1..]
        } else {
            suffixes.as_slice()
        };
        if holder_pending && !suffixes.is_empty() {
            return Err(SemanticCompilerFailure::InvalidResolution.into());
        }
        for &suffix in suffixes {
            let ty = expression.ty();
            // [TYPE-9] a `Box`'s content is its field `inner`, and the storage
            // below that field is the cell's referent, so the image takes the
            // dereference step the content already is rather than a field
            // selection. The field walk below has no step for it.
            if let CheckedType::Nominal(nominal) = ty
                && let CheckedNominalKind::Box { content, .. } = self.nominal(nominal)?.kind
            {
                let referent = content.read();
                let name = self
                    .declarations
                    .deferred_use_at(suffix, crate::DeferredUseRole::ProjectedField)?
                    .spelling()
                    .to_owned();
                if name != "inner" {
                    return self.declarations.issue_node(
                        SemanticRule::Type9,
                        suffix,
                        SemanticIssueKind::type_mismatch(
                            "the Box content field `inner`",
                            format!("the field name `{name}`, which a Box does not declare"),
                        ),
                    );
                }
                expression = expression
                    .with_projection(GoalProjection::Deref, referent)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                continue;
            }
            // [REF-1, STATE-1] a payload is a step of its own, which names both
            // the variant and the field.
            if let crate::syntax::views::PlaceSuffix::Member(member) =
                self.declarations.tree.place_suffix(suffix)?
                && member.variant.is_some()
            {
                let super::super::places::PlaceMember::Payload {
                    variant, field, ty, ..
                } = self.elaborate_place_member(check_context, suffix, ty)?
                else {
                    return Err(SemanticCompilerFailure::InvalidResolution.into());
                };
                expression = expression
                    .with_projection(GoalProjection::Payload { variant, field }, ty)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                continue;
            }
            let (fields, selected) =
                self.resolve_struct_path(check_context, std::slice::from_ref(&suffix), ty)?;
            for field in fields {
                expression = expression
                    .with_projection(GoalProjection::Field(field), selected)
                    .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            }
        }
        Ok((expression, holder_pending))
    }
}

impl<'unit> TypeContext<'unit> {
    /// [OP-10] retain each potentially affected selection's formation bound
    /// as a post-call preservation query where OP-10 permits survival.
    /// Canonical take_back/remove_at, `clear`, Ring origin shifts and
    /// ordinary prefix writes retain their unconditional invalidations
    /// [REF-2]; `clear` ends every element's lifetime, so every reference
    /// into its window dies, an empty range included [OP-10].
    /// Only written entries identify an operated window: a by-value
    /// argument contributes a read, which ends no reference's bound [EFF-5].
    fn invalidate_window_operation_references(
        &self,
        node: NodeId,
        signature: &FunctionSignature,
        entries: &[SubstitutedEntry],
        bindings: &mut HashMap<DeclarationId, LocalBinding>,
    ) -> Result<(), CheckStop> {
        const BOUND_CHANGING_ROWS: [&str; 9] = [
            "take_back",
            "remove_at",
            "append",
            "split_off",
            "place_front",
            "take_front",
            "grow",
            "grow_paged",
            "clear",
        ];
        let prelude = self.declarations.tree.is_prelude_node(signature.node)?;
        let site = self.declarations.tree.path(node)?;
        let window_operation = prelude && BOUND_CHANGING_ROWS.contains(&signature.name.as_str());
        for entry in entries {
            if !entry.access.writes() {
                continue;
            }
            // A row entry names a part or a measure word of the window --
            // `writes(window.filled)`, `writes(window.len)` -- and the window
            // whose bound the call may change is the place below that step.
            let named_part =
                |step: PlaceStep| matches!(step, PlaceStep::Part(_) | PlaceStep::Measure(_));
            let takes_back = !prelude
                && entry.place.steps().into_iter().any(|step| {
                    matches!(step, PlaceStep::Part(WindowPart::Last | WindowPart::Filled))
                });
            if !window_operation && !takes_back {
                continue;
            }
            let window = entry.place.above(named_part);
            let shifts_origin =
                prelude && matches!(signature.name.as_str(), "place_front" | "take_front");
            // OP-10 explicitly invalidates selections at these removal
            // operations, even if other facts prove their old bound. A source
            // helper is judged by its own row and published postconditions.
            let removes_selection =
                prelude && matches!(signature.name.as_str(), "take_back" | "remove_at" | "clear");
            if shifts_origin || removes_selection {
                Checker::invalidate_window_references(bindings, &window, shifts_origin);
            } else {
                let asked = EventSite {
                    path: site,
                    event: CheckedReferenceEvent::Call(entry.stated.clone()),
                };
                self.preserve_window_references(&asked, bindings, &window)?;
            }
        }
        Ok(())
    }

    /// [STOR-8] a compilation unit carrying the no-heap declaration cannot
    /// call an allocating prelude row.
    ///
    /// The six rows the rule names are exactly the allocating [OP-13] and
    /// [OP-10] records that take a cell from the heap; `slots_new`,
    /// `ring_new` and `array_filled` build frame-resident shapes and are not
    /// among them.
    fn reject_allocating_call_under_no_heap(
        &self,
        node: NodeId,
        signature: &FunctionSignature,
    ) -> Result<(), CheckStop> {
        if !self.declarations.no_heap
            || !HEAP_ALLOCATING_PRELUDE_FUNCTIONS.contains(&signature.name.as_str())
        {
            return Ok(());
        }
        self.declarations.issue_node(
            SemanticRule::Prog5,
            node,
            SemanticIssueKind::HeapTypeUnderNoHeap {
                spelling: self.render_called_function(signature, node)?,
                mechanical_fix: super::super::super::types::STOR8_NO_HEAP,
            },
        )
    }
}

impl<'unit> DeclarationInventory<'unit> {
    /// An indexed actual has an ephemeral image rather than a rereadable
    /// place image. All path steps are in the one suffix list [GRAM-5].
    fn call_goal_place_contains_subscript(&self, place: NodeId) -> Result<bool, CheckStop> {
        let suffixes = self.tree.children_with(place, Production::Psuffix)?;
        Ok(self.tree.last_subscript(&suffixes)?.is_some())
    }
}
